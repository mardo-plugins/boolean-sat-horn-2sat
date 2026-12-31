// Postorder instructions keep parsing, interpretation and CNF generation stack-safe.
const operators = new Map([
  ['!', 6], ['&', 5], ['nand', 5], ['^', 4], ['|', 3], ['nor', 3], ['->', 2], ['<->', 1]
])
const aliases = new Map([
  ['~','!'], ['¬','!'], ['not','!'], ['&&','&'], ['∧','&'], ['and','&'],
  ['↑','nand'], ['↓','nor'], ['xor','^'], ['⊕','^'], ['or','|'], ['||','|'],
  ['∨','|'], ['=>','->'], ['→','->'], ['<=>','<->'], ['↔','<->'], ['iff','<->'],
  ['true','1'], ['false','0']
])
function nameOK(name) {
  return /^[a-zA-Z_]\w*$/.test(name) && !operators.has(name.toLowerCase()) && !aliases.has(name.toLowerCase())
}

export function parseFormula(source, order = []) {
  const names = order.slice()
  const indices = new Map(names.map((name, i) => [name, i]))
  if (indices.size !== names.length || !names.every(nameOK)) throw Error('Invalid variable order')
  const nodes = [], values = [], pending = []
  function emit(node) {
    values.push(nodes.length)
    nodes.push(node)
  }
  function reduce() {
    const op = pending.pop()
    if (op === '(') throw Error('Unclosed parenthesis')
    const b = values.pop()
    if (op === '!') emit({op, a: b})
    else emit({op, a: values.pop(), b})
  }
  const lex = /\s+|[a-zA-Z_]\w*|[01]|<->|<=>|->|=>|&&|\|\||[()!~&|^¬∧∨⊕→↔↑↓]/y
  let pos = 0, needValue = true
  while (pos < source.length) {
    lex.lastIndex = pos
    const match = lex.exec(source)
    if (!match) throw Error('Unexpected character at ' + (pos + 1))
    const raw = match[0]
    pos = lex.lastIndex
    if (!raw.trim()) continue
    const key = raw.toLowerCase()
    // ASCII v means OR between operands. It is still a legal variable name.
    const op = !needValue && key === 'v' ? '|' : aliases.get(key) || key
    if (needValue) {
      if (op === '!' || op === '(') { pending.push(op); continue }
      if (op === ')' && pending[pending.length-1] === '(') {
        pending.pop()
        emit({op:'0'}) // Empty disjunction.
      } else if (op === '0' || op === '1') emit({op})
      else {
        if (!nameOK(raw)) throw Error('Expected a value near ' + raw)
        if (!indices.has(raw)) {
          if (order.length) throw Error('Undeclared variable ' + raw)
          indices.set(raw, names.length)
          names.push(raw)
        }
        emit({op: 'var', index: indices.get(raw)})
      }
      needValue = false
    } else if (op === ')') {
      while (pending.length && pending[pending.length - 1] !== '(') reduce()
      if (pending.pop() !== '(') throw Error('Unmatched closing parenthesis')
    } else {
      if (!operators.has(op) || op === '!') throw Error('Expected an operator near ' + raw)
      while (pending.length) {
        const last = pending[pending.length - 1]
        if (last === '(' || operators.get(last) < operators.get(op) ||
            (op === '->' && last === op)) break
        reduce()
      }
      pending.push(op)
      needValue = true
    }
  }
  if (!nodes.length && !pending.length) emit({op:'1'}) // Empty conjunction.
  else if (needValue) throw Error('Expected a value at the end of the formula')
  while (pending.length) reduce()
  return {nodes, names, root: values[0]}
}

export function evaluate(formula, model) {
  if (model.length !== formula.names.length) throw Error('Wrong assignment size')
  const stack = []
  for (const node of formula.nodes) {
    const a = stack[node.a], b = stack[node.b]
    switch (node.op) {
      case 'var': stack.push(Boolean(model[node.index])); break
      case '0': stack.push(false); break
      case '1': stack.push(true); break
      case '!': stack.push(!a); break
      case '&': stack.push(a && b); break
      case '|': stack.push(a || b); break
      case '^': stack.push(a !== b); break
      case 'nand': stack.push(!(a && b)); break
      case 'nor': stack.push(!(a || b)); break
      case '->': stack.push(!a || b); break
      case '<->': stack.push(a === b); break
      default: throw Error('Unknown operation')
    }
  }
  return stack[formula.root]
}

// Negation flips a signed wire. Every other gate has a uniquely determined output.
export function tseitin(formula) {
  let n = formula.names.length
  const clauses = [], wires = []
  for (const node of formula.nodes) {
    const a = wires[node.a], b = wires[node.b]
    if (node.op === 'var') { wires.push(node.index + 1); continue }
    if (node.op === '!') { wires.push(-a); continue }
    const v = ++n
    wires.push(v)
    const z = ['nand', 'nor', '<->'].includes(node.op) ? -v : v
    switch (node.op) {
      case '0': clauses.push([-z]); break
      case '1': clauses.push([z]); break
      case '&': case 'nand':
        clauses.push([-z,a], [-z,b], [z,-a,-b]); break
      case '|': case 'nor': case '->': {
        const x = node.op === '->' ? -a : a
        clauses.push([z,-x], [z,-b], [-z,x,b]); break
      }
      case '^': case '<->':
        clauses.push([a,b,-z], [-a,-b,-z], [a,-b,z], [-a,b,z]); break
      default: throw Error('Unknown gate')
    }
  }
  clauses.push([wires[formula.root]])
  return {n, clauses}
}

// Preserve existing CNF structure so the linear solvers see binary and Horn inputs.
function directCNF(formula) {
  const {nodes, root, names} = formula
  const clauses = [], terms = [root]
  clause: while (terms.length) {
    const index = terms.pop(), term = nodes[index]
    if (term.op === '&') { terms.push(term.b, term.a); continue }
    const row = [], parts = [[index, 1]]
    while (parts.length) {
      const [j, sign] = parts.pop(), part = nodes[j]
      if (part.op === 'var') row.push(sign * (1 + part.index))
      else if (part.op === '0' || part.op === '1') {
        // True discharges the clause. False contributes no literal, even in ().
        if ((part.op === '1') === (sign > 0)) continue clause
      } else if (part.op === '!') parts.push([part.a, -sign])
      else if ((part.op === '|' && sign > 0) || (part.op === '&' && sign < 0)) {
        parts.push([part.b, sign], [part.a, sign])
      } else if (part.op === '->' && sign > 0) parts.push([part.b, 1], [part.a, -1])
      else return null
    }
    clauses.push(row)
  }
  return {n:names.length, clauses}
}

export function parseDIMACS(source, maxVariables = 100000) {
  let n, count, row = []
  const clauses = []
  for (const raw of source.split(/\r\n?|\n/)) {
    const line = raw.trim()
    if (!line || /^c(?:\s|$)/.test(line)) continue
    const fields = line.split(/\s+/)
    if (n === undefined) {
      if (fields.length !== 4 || fields[0] !== 'p' || fields[1] !== 'cnf' ||
          !fields.slice(2).every(x => /^\d+$/.test(x))) throw Error('Expected p cnf V C')
      n = Number(fields[2])
      count = Number(fields[3])
      if (n > maxVariables || !Number.isSafeInteger(count)) throw Error('DIMACS header exceeds limits')
      continue
    }
    for (const field of fields) {
      if (!/^-?\d+$/.test(field)) throw Error('Invalid literal ' + field)
      const x = Number(field)
      if (Math.abs(x) > n) throw Error('Literal outside declared range')
      if (x) row.push(x)
      else { clauses.push(row); row = [] }
    }
  }
  if (n === undefined) throw Error('Missing DIMACS header')
  if (row.length) throw Error('Clause needs a terminating 0')
  if (clauses.length !== count) throw Error('DIMACS clause count mismatch')
  return {n, clauses, names:Array.from({length:n}, (_, i) => 'x' + (i + 1)), dc:[], kind:'DIMACS'}
}

export function assignment(n, m) {
  return Array.from({length:n}, (_, i) => Boolean(m & (1 << (n - 1 - i))))
}

export function toDIMACS({n,clauses,names=[]}) {
  const lines = names.map((name,i) => 'c '+(i+1)+' '+name)
  lines.push('p cnf '+n+' '+clauses.length)
  for (const row of clauses) lines.push(row.concat(0).join(' '))
  return lines.join('\n')
}

export function parseProblem(source, maxVariables = 100000) {
  if (/^[ \t]*p[ \t]+cnf\b/m.test(source)) return parseDIMACS(source, maxVariables)
  const body = [], fields = new Map()
  for (const raw of source.split(/\r\n?|\n/)) {
    const line = raw.split('#', 1)[0].trim()
    if (!line) continue
    const spec = /^(vars|ones|dc)\s*:/i.exec(line)
    if (!spec) { body.push(line); continue }
    const key = spec[1].toLowerCase()
    if (fields.has(key)) throw Error('Duplicate ' + key)
    const text = line.slice(spec[0].length).trim()
    fields.set(key, text ? text.split(/[,\s]+/) : [])
  }
  const names = fields.get('vars') || []
  if (fields.has('vars') && (!names.length || !names.every(nameOK) || new Set(names).size !== names.length)) {
    throw Error('Supply distinct variable names')
  }
  const table = fields.has('ones')
  if (table && body.length) throw Error('Choose a formula or a minterm list')
  const formula = table ? null : parseFormula(body.join('\n'), names)
  const order = table ? names : formula.names
  const n = order.length
  if (n > maxVariables) throw Error('Variable limit exceeded')
  if ((table || fields.has('dc')) && (n < 2 || n > 6)) throw Error('Use 2–6 variables for minterms')
  function indices(key) {
    const items = fields.get(key) || []
    if (!items.every(x => /^\d+$/.test(x) && Number(x) < 2 ** n)) throw Error('Minterm out of range')
    return [...new Set(items.map(Number))]
  }
  const dc = indices('dc')
  if (table) {
    const ones = indices('ones'), clauses = []
    if (dc.some(i => ones.includes(i))) throw Error('Overlapping ones and dc lists')
    for (let i = 0; i < 2 ** n; i++) {
      if (!ones.includes(i)) clauses.push(assignment(n,i).map((x,j) => x ? -j-1 : j+1))
    }
    return {n, names, dc, clauses, ones, kind:'Minterms'}
  }
  const direct = directCNF(formula)
  return {...(direct || tseitin(formula)), names:order, formula, dc, kind:direct ? 'CNF' : 'Tseitin'}
}
