import {analyze} from './lib/analyze.js'
import {toDIMACS} from './lib/parse.js'
import {esc} from './lib/art.js'
import {readBlock, panel, section, modal, drawing} from './lib/studio.js'
import {implicationSVG, kmapSVG, literalName} from './lib/svg.js'

function format(report, graph) {
  const {problem, result, runs, model, map, exact, rows} = report
  const {names, clauses, n} = problem
  const binary = runs.find(run => run.algorithm === '2-SAT')
  const stats = names.length+' variables  ·  '+clauses.length+' clauses  ·  '+(n-names.length)+' auxiliary wires'
  let body = section('Solver checks',runs.map(r => {
    const extra = r.nodes === undefined ? '' : '  ·  '+r.nodes+' nodes  ·  '+r.pure+' pure'
    return r.algorithm+'   '+r.status+extra+(r.status === 'UNKNOWN' ? '  ·  search limit reached' : '')
  }).join('\n'))
  if (report.models !== undefined) body += section('Exact model count',report.models)
  if (model) {
    const label = result.algorithm === 'Horn' ? 'Verified least model' : 'Verified model'
    body += section(label, names.map((key,i) => key+'='+Number(model[i])).join('   ') || 'Empty assignment')
  }
  if (binary?.witness) {
    body += section('Contradictory paths in one SCC',binary.witness.map(chain =>
      chain.map(lit => literalName(names,lit)).join(' → ')).join('\n'))
  } else if (binary?.emptyClause) body += section('Empty clause',binary.emptyClause)
  else if (result.conflict) body += section('Horn contradiction','Clause '+result.conflict+' rejects the least closure.')
  if (graph || !map || names.length > 4) {
    if (binary && n && n <= 12 && clauses.length <= 96) body += drawing(implicationSVG(names,binary))
    else if (graph) body += section('Implication graph','Requires binary CNF with 1–12 variables and at most 96 clauses.')
  } else body += drawing(kmapSVG(map))
  if (report.minimizationLimited) body += section('Minimization',
    exact ? 'Time limit reached for the don’t-care cover. Showing the exact SOP.' : 'Time limit reached. No SOP available.')
  if (exact) {
    body += section('Minimum SOP · all '+rows.length+' rows verified',exact.sop)
    if (map !== exact) {
      body += section('Minimum SOP with don’t-cares',map.sop+'\nChanged rows  '+(report.changed.join(', ') || 'none'))
    }
    body += section('Prime implicants · '+map.cover.length+' selected / '+map.primes.length+' total',
      map.primes.map(p => (map.cover.includes(p) ? '✓ ' : '  ')+p.term).join('\n') || 'None')
  }
  if (rows) {
    const relaxed = map !== exact
    const header = names.join('  ')+'   │  F'+(exact ? '  SOP' : '')+(relaxed ? '  DC cover' : '')
    const table = rows.map(({input,value},i) => {
      const bits = input.map((b,j) => String(+b).padStart(names[j].length)).join('  ')
      return bits+'   │  '+Number(value)+(exact ? '   '+Number(exact.values[i]) : '')+
        (relaxed ? '     '+Number(map.values[i])+(problem.dc.includes(i) ? '  ×' : '') : '')
    })
    body += section('Truth table · input order', [header,...table].join('\n'))
  }
  body += '<details><summary>DIMACS CNF source</summary><pre class="source">'+esc(toDIMACS(problem))+'</pre></details>'
  return panel('Boolean logic  /  '+problem.kind,result.status,stats,body,
    result.status === 'SAT' ? 'success' : result.status === 'UNSAT' ? 'error' : 'warning')
}

export function onLoad({mardo, doc}) {
  let scene = [], serial = 0
  return {
    on:{
      command({command, editor}) {
        if (editor && editor !== doc.id) return
        if (!['logic.solve','logic.graph','logic.count'].includes(command)) return
        scene = []
        if (mardo.editorInfo({editor: doc.id})?.capped !== false) return
        const window = mardo.editorInfo({editor: doc.id})?.window
        if (!window) return
        const id = 'logic-'+(++serial)
        try {
          const block = readBlock(doc,['sat','cnf','kmap'],4096)
          const report = analyze(block.source, {maxVariables:512, count:command === 'logic.count',
            deadline:Date.now()+22, limit:4096})
          scene = modal(id,window,format(report,command === 'logic.graph'))
        } catch (e) {
          scene = modal(id,window,panel('Boolean logic','Check the block',e.message,'','warning'))
        }
      },
      dismiss({id}) { if (scene[0]?.id === id) scene = [] }
    },
    onRender() { return scene }
  }
}
