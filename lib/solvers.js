import {components} from './scc.js'

function validate(n, clauses) {
  if (!Number.isInteger(n) || n < 0 || n > 1000000) throw Error('Invalid variable count')
  for (const row of clauses) {
    if (!Array.isArray(row)) throw Error('Expected a clause')
    for (const x of row) {
      if (!Number.isInteger(x) || x === 0 || Math.abs(x) > n) throw Error('Invalid literal')
    }
  }
}

// The checker does not consult any solver state or simplifications.
export function satisfies(clauses, model) {
  return clauses.every(row => row.some(x => model[Math.abs(x)-1] === (x > 0)))
}

function checked(n, clauses, model) {
  if (model.length !== n || !satisfies(clauses, model)) throw Error('Model verification failed')
  return {status:'SAT', model, verified:true}
}

export function vertex(x) { return 2 * (Math.abs(x) - 1) + Number(x < 0) }
export function literal(v) { return (1 + (v >> 1)) * (v % 2 ? -1 : 1) }

function path(graph, group, start, goal) {
  const queue = [start], prior = new Int32Array(graph.length).fill(-1)
  prior[start] = start
  for (let i = 0; i < queue.length; i++) {
    const v = queue[i]
    if (v === goal) {
      const chain = []
      for (let w = v; w !== start; w = prior[w]) chain.push(literal(w))
      chain.push(literal(start))
      return chain.reverse()
    }
    for (const w of graph[v]) {
      if (group[w] === group[start] && prior[w] < 0) {
        prior[w] = v
        queue.push(w)
      }
    }
  }
  throw Error('Missing SCC witness')
}

export function solve2SAT(n, clauses) {
  validate(n, clauses)
  const graph = Array.from({length:2*n}, () => [])
  let empty = -1
  for (let i = 0; i < clauses.length; i++) {
    const row = clauses[i]
    if (row.length > 2) throw Error('Expected clauses of width at most two')
    if (!row.length) { empty = i; continue }
    const a = vertex(row[0]), b = row.length === 1 ? a : vertex(row[1])
    graph[a ^ 1].push(b)
    if (a !== b) graph[b ^ 1].push(a)
  }
  const {group, count} = components(graph)
  const result = {graph, group, count, algorithm:'2-SAT'}
  if (empty >= 0) return {...result, status:'UNSAT', emptyClause:empty+1}
  const model = []
  for (let v = 0; v < graph.length; v += 2) {
    if (group[v] === group[v+1]) {
      const witness = [path(graph,group,v,v+1), path(graph,group,v+1,v)]
      return {...result, status:'UNSAT', witness}
    }
    model.push(group[v] < group[v+1])
  }
  return {...result, ...checked(n, clauses, model)}
}

export function isHorn(clauses) {
  for (const row of clauses) {
    let head = 0
    for (const x of row) {
      if (x <= 0) continue
      if (head && head !== x) return false
      head = x
    }
  }
  return true
}

// One counter per rule. Each negative occurrence is visited just once.
export function solveHorn(n, clauses) {
  validate(n, clauses)
  if (!isHorn(clauses)) throw Error('Expected Horn clauses')
  const uses = Array.from({length:n}, () => []), model = Array(n).fill(false)
  const remaining = new Int32Array(clauses.length), head = new Int32Array(clauses.length)
  const ready = [], derived = []
  clauses.forEach((row, i) => {
    for (const x of row) {
      if (x > 0) head[i] = x
      else { uses[-x-1].push(i); remaining[i]++ }
    }
    if (!remaining[i]) ready.push(i)
  })
  for (let p = 0; p < ready.length; p++) {
    const rule = ready[p], x = head[rule]
    if (!x) return {algorithm:'Horn', status:'UNSAT', conflict:rule+1, derived}
    if (model[x-1]) continue
    model[x-1] = true
    derived.push(x)
    for (const i of uses[x-1]) if (--remaining[i] === 0) ready.push(i)
  }
  return {algorithm:'Horn', ...checked(n,clauses,model), derived}
}

// Iterative DPLL. Watched positions survive backtracking because undo only
// changes assigned literals to open ones. Counting must branch on pure literals.
export function solveDPLL(n, clauses, {limit = 100000, count = false, deadline = Infinity} = {}) {
  validate(n, clauses)
  if (!Number.isSafeInteger(limit) || limit < 0) throw Error('Invalid node limit')
  if (count && n > 4096) throw Error('Counting is limited to 4096 wires')
  const values = new Int8Array(n + 1), trail = [], choices = [], rows = []
  const watch = Array.from({length:n*2}, () => [])
  let q = 0, nodes = 0, pure = 0, total = 0n, first = null
  function result(status) {
    const out = {algorithm:'DPLL', status, nodes, pure}
    if (status === 'SAT') Object.assign(out, checked(n, clauses, first))
    if (count && status !== 'UNKNOWN') out.models = total
    return out
  }
  function value(lit) { return lit > 0 ? values[lit] : -values[-lit] }
  function set(lit) {
    if (value(lit)) return value(lit) > 0
    values[Math.abs(lit)] = lit > 0 ? 1 : -1
    trail.push(lit)
    return true
  }
  for (const input of clauses) {
    const setOf = new Set(input)
    if (input.some(x => setOf.has(-x))) continue
    const row = Array.from(setOf)
    if (!row.length || (row.length === 1 && !set(row[0]))) return result('UNSAT')
    if (row.length === 1) continue
    rows.push(row)
    watch[vertex(row[0])].push(row)
    watch[vertex(row[1])].push(row)
  }
  function propagate() {
    while (q < trail.length) {
      const bad = -trail[q++], list = watch[vertex(bad)]
      let i = 0
      while (i < list.length) {
        const row = list[i]
        if (row[0] === bad) { row[0] = row[1]; row[1] = bad }
        if (value(row[0]) === 1) { i++; continue }
        let k = 2
        while (k < row.length && value(row[k]) < 0) k++
        if (k === row.length) {
          if (!set(row[0])) return false
          i++
        } else {
          row[1] = row[k]
          row[k] = bad
          watch[vertex(row[1])].push(row)
          list[i] = list[list.length-1]
          list.pop()
        }
      }
    }
    return true
  }
  const score = new Float64Array(2*n)
  function choose() {
    score.fill(0)
    for (const row of rows) {
      let length = 0
      for (const x of row) {
        if (value(x) > 0) { length = -1; break }
        if (!value(x)) length++
      }
      if (length < 0) continue
      if (!length) return null
      const weight = 2 ** -Math.min(1022, length)
      for (const x of row) if (!value(x)) score[vertex(x)] += weight
    }
    let best = -1, changed = false
    for (let i = 0; i < score.length; i++) {
      if (!score[i]) continue
      if (!count && !score[i ^ 1]) {
        set(literal(i))
        pure++
        changed = true
      }
      if (best < 0 || score[i] > score[best]) best = i
    }
    if (changed) return 'propagate'
    return best < 0 ? 0 : literal(best)
  }
  function flip() {
    while (choices.length) {
      const choice = choices.pop()
      while (trail.length > choice.mark) values[Math.abs(trail.pop())] = 0
      q = trail.length
      // Only the second branch remains. It needs no additional choice point.
      return set(-choice.lit)
    }
    return false
  }
  do {
    if (nodes >= limit || Date.now() >= deadline) return result('UNKNOWN')
    nodes++
    let branch
    do {
      branch = propagate() ? choose() : null
      if (Date.now() >= deadline) return result('UNKNOWN')
    } while (branch === 'propagate')
    if (branch === 0) {
      if (!first) first = Array.from({length:n}, (_,i) => values[i+1] > 0)
      if (!count) return result('SAT')
      total += 1n << BigInt(n - trail.length)
    } else if (branch !== null) {
      choices.push({mark:trail.length, lit:branch})
      set(branch)
      continue
    }
    if (!flip()) break
  } while (true)
  return result(first ? 'SAT' : 'UNSAT')
}
