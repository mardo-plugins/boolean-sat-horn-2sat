import {parseProblem, evaluate, assignment} from './parse.js'
import {solveDPLL, solve2SAT, solveHorn, satisfies, isHorn} from './solvers.js'
import {minimize} from './minimize.js'

export function original(problem, model) {
  if (!Array.isArray(model) || model.length !== problem.names.length) return false
  for (const x of model) if (typeof x !== 'boolean') return false
  if (problem.formula) return evaluate(problem.formula, model)
  if (problem.ones) return problem.ones.includes(model.reduce((m,x) => m * 2 + Number(x), 0))
  return satisfies(problem.clauses, model)
}

export function analyze(source, options = {}) {
  const problem = parseProblem(source, options.maxVariables)
  const {n, clauses, names, dc} = problem
  const size = names.length
  const binary = clauses.every(row => row.length <= 2)
  const horn = isHorn(clauses)
  const runs = []
  if (binary) runs.push(solve2SAT(n, clauses))
  if (horn) runs.push(solveHorn(n, clauses))
  if (!runs.length || options.count) runs.push(solveDPLL(n, clauses, options))
  for (const run of runs) {
    if (run.status === 'SAT' && !original(problem, run.model.slice(0,size))) throw Error('Original model check failed')
  }
  const completed = runs.filter(run => run.status !== 'UNKNOWN')
  const result = completed.find(run => run.algorithm === 'Horn') || completed[0] || runs[0]
  if (completed.some(run => run.status !== result.status)) throw Error('Solver disagreement')
  const model = result.model ? result.model.slice(0,size) : null
  const dpll = runs.find(r => r.algorithm === 'DPLL')
  const report = {problem, runs, result, model, binary, horn, models:dpll?.models}
  if (size <= 6) {
    const ones = [], rows = []
    for (let i = 0; i < 2 ** size; i++) {
      const input = assignment(size,i), value = original(problem,input)
      rows.push({input,value})
      if (value) ones.push(i)
    }
    if ((completed.length && Boolean(ones.length) !== (result.status === 'SAT')) ||
        (report.models !== undefined && report.models !== BigInt(ones.length))) throw Error('Truth table disagreement')
    report.rows = rows
    if (size >= 2) {
      try {
        report.exact = minimize(names, ones, [], options.deadline)
        report.map = dc.length ? minimize(names, ones.filter(i => !dc.includes(i)), dc, options.deadline) : report.exact
        report.changed = dc.filter(i => report.map.values[i] !== rows[i].value)
      } catch (error) {
        if (error.code !== 'sop_timeout') throw error
        // The solver and truth table may already have completed successfully.
        report.minimizationLimited = true
        if (report.exact) report.map = report.exact
      }
    }
  }
  return report
}
