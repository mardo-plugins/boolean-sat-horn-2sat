import {assignment, evaluate, parseFormula} from './parse.js'

// A cube fixes the bits in mask to the pattern in bits, MSB first.
export function covers(cube, row) { return (row & cube.mask) === cube.bits }
function bit(i) { return 1n << BigInt(i) }

function primeCubes(n, ones, dc) {
  const all = (1 << n) - 1
  const key = (mask,bits) => (mask << n) | bits
  let level = new Map()
  for (const bits of ones.concat(dc)) level.set(key(all,bits), {mask:all,bits})
  const primes = []
  while (level.size) {
    const next = new Map()
    for (const cube of level.values()) {
      let combined = false
      for (let b = 1; b <= all; b <<= 1) {
        if (!(cube.mask & b) || !level.has(key(cube.mask,cube.bits ^ b))) continue
        combined = true
        const mask = cube.mask ^ b, bits = cube.bits & mask
        next.set(key(mask,bits), {mask,bits})
      }
      if (!combined && ones.some(m => covers(cube,m))) primes.push(cube)
    }
    level = next
  }
  return primes.sort((a,b) => a.mask - b.mask || a.bits - b.bits)
}

// Petrick product of sums, factored by the tightest outstanding minterm.
// A chosen prime absorbs all its covered factors. Subproducts are memoized
// by the remaining columns. Minimize terms first and literal count second.
function petrick(primes, ones, deadline) {
  const masks = primes.map(c => ones.reduce((m,x) => covers(c,x) ? m | bit(x) : m, 0n))
  const factors = ones.map(x => ({
    column:bit(x), choices:masks.map((m,i) => m & bit(x) ? i : -1).filter(i => i >= 0)
  })).sort((a,b) => a.choices.length - b.choices.length)
  const memo = new Map([[0n, {indices:[], cost:0}]])
  function product(open) {
    if (memo.has(open)) return memo.get(open)
    if (Date.now() >= deadline) throw Object.assign(Error('Minimization time limit reached'), {code:'sop_timeout'})
    let best = null
    const factor = factors.find(f => f.column & open)
    for (const i of factor.choices) {
      const rest = product(open & ~masks[i])
      const cost = rest.cost + primes[i].literals
      if (!best || rest.indices.length + 1 < best.indices.length ||
          (rest.indices.length + 1 === best.indices.length && cost < best.cost)) {
        best = {indices:[i, ...rest.indices], cost}
      }
    }
    memo.set(open, best)
    return best
  }
  return product(ones.reduce((m,x) => m | bit(x), 0n))
}

export function minimize(names, ones, dc = [], deadline = Infinity) {
  const n = names.length
  if (n < 2 || n > 6) throw Error('Minimization requires 2–6 variables')
  const required = new Set(ones), ignored = new Set(dc)
  if (ones.concat(dc).some(x => !Number.isInteger(x) || x < 0 || x >= 2 ** n) ||
      dc.some(x => required.has(x))) throw Error('Invalid or overlapping minterms')
  const primes = primeCubes(n, [...required], [...ignored])
  for (const prime of primes) {
    const tokens = []
    names.forEach((name,i) => {
      const b = 1 << (n-1-i)
      if (prime.mask & b) tokens.push((prime.bits & b ? '' : '!') + name)
    })
    prime.term = tokens.join(' & ') || '1'
    prime.literals = tokens.length
  }
  const best = petrick(primes, [...required], deadline)
  const cover = best.indices.map(i => primes[i])
  const sop = cover.map(p => p.term).join(' | ') || '0'
  const printed = parseFormula(sop, names)
  const values = []
  for (let row = 0; row < 2 ** n; row++) {
    const value = evaluate(printed, assignment(n,row))
    if (value !== cover.some(c => covers(c,row)) || (!ignored.has(row) && value !== required.has(row))) {
      throw Error('SOP verification failed at row ' + row)
    }
    values.push(value)
  }
  return {names, ones:[...required], dc:[...ignored], sop, values, primes, cover, literals:best.cost}
}
