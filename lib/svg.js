import {ink, muted, sea, red, palette, short, text, rect, arrow, sheet} from './art.js'
import {literal, vertex} from './solvers.js'
import {covers} from './minimize.js'

function gray(n) {
  return Array.from({length:1 << n}, (_,i) => i ^ (i >> 1))
}
function spans(list) {
  const pieces = []
  for (const x of list) {
    const last = pieces[pieces.length-1]
    if (last && last[1] + 1 === x) last[1]++
    else pieces.push([x,x])
  }
  return pieces
}
export function kmapSVG(map) {
  const {names, ones, dc, cover} = map, n = names.length
  if (n < 2 || n > 4) throw Error('Karnaugh maps require 2–4 variables')
  const r = n >> 1, c = n-r, ys = gray(r), xs = gray(c)
  const x0 = 122, y0 = 153, w = 560 / xs.length, h = 90, bottom = y0 + h * ys.length
  let content = text(x0+280,108,short(names.slice(r).join('  ·  '),40),15,sea,700)
  content += text(16,138,short(names.slice(0,r).join(' · '),11),14,sea,700,'start')
  xs.forEach((x,j) => { content += text(x0+(j+0.5)*w,137,x.toString(2).padStart(c,'0'),17,ink,600) })
  ys.forEach((y,i) => {
    const top = y0+i*h
    content += text(78,top+51,y.toString(2).padStart(r,'0'),17,ink,600)
    xs.forEach((x,j) => {
      const m = (y << c) | x, left = x0+j*w
      const out = dc.includes(m) ? '×' : ones.includes(m) ? '1' : '0'
      content += rect(left,top,w,h,0,out === '1' ? '#e0f4ef' : out === '0' ? '#ffffff' : '#fff0d5','#ccd9e6')
      content += text(left+25,top+31,m,12,muted)
      content += text(left+w/2,top+56,out,30,out === '1' ? sea : out === '0' ? muted : '#a26110',700)
    })
  })
  cover.forEach((p,i) => {
    const color = palette[i%palette.length], margin = 4 + 3 * (i % 5)
    const points = [], rows = new Set(), cols = new Set()
    ys.forEach((y,a) => xs.forEach((x,b) => {
      const m = (y << c) | x
      if (covers(p,m)) { rows.add(a); cols.add(b); points.push(m) }
    }))
    const stripes = spans([...rows]), bars = spans([...cols])
    for (const [a,b] of stripes) for (const [j,k] of bars) {
      const left = x0+j*w+margin, top = y0+a*h+margin
      const width = (k-j+1)*w-2*margin, height = (b-a+1)*h-2*margin
      content += rect(left,top,width,height,17,'none',color,2.8)
      // Matching edge tabs show the continuation of a wrap-around loop.
      if (bars.length > 1) content += rect(j === 0 ? x0-6 : x0+562,top+height/2-6,5,12,2,color)
      if (stripes.length > 1) content += rect(left+width/2-6,a === 0 ? y0-6 : bottom+2,12,5,2,color)
    }
    const x = 27+335*(i%2), y = bottom+46+Math.floor(i/2)*43
    content += rect(x,y-15,9,24,4,color)
    content += text(x+19,y,short(p.term,32),15,ink,600,'start')
    content += text(x+19,y+16,short('m  '+points.join(' · '),46),11,muted,500,'start')
  })
  if (!cover.length) content += text(360,bottom+41,'No required ones  ·  SOP = 0',16,muted)
  return sheet('Karnaugh map  /  '+n+' variables',
    'Gray order   ·   ×  don’t-care   ·   Matching tabs connect opposite edges',
    bottom+47+43*Math.max(1, Math.ceil(cover.length/2)),content)
}

export function literalName(names, lit) {
  return (lit < 0 ? '¬' : '') + (names[Math.abs(lit)-1] || 'g'+Math.abs(lit))
}
export function implicationSVG(names, run) {
  const {graph, group, count, witness} = run
  const n = graph.length / 2
  if (!n || n > 12) throw Error('Implication drawings require 1–12 variables')
  const edges = new Set(), highlighted = new Set()
  for (const chain of witness || []) {
    for (let i=1; i<chain.length; i++) highlighted.add(vertex(chain[i-1])+','+vertex(chain[i]))
  }
  const size = Array(count).fill(0)
  group.forEach(g => size[g]++)
  const x = i => i%2 ? 515 : 205, y = i => 146 + (i>>1)*82
  let lines = '', focus = '', nodes = text(205,105,'POSITIVE',12,muted,700)+text(515,105,'NEGATED',12,muted,700)
  graph.forEach((out,i) => {
    for (const j of out) {
      const key = i+','+j
      if (edges.has(key)) continue
      edges.add(key)
      const hot = highlighted.has(key), side = i%2 ? 1 : -1
      let d, endX, endY, angle
      if (i === j) {
        const a = x(i)+side*85, b = a+side*60
        endX = a; endY = y(i)+9; angle = side > 0 ? 205 : -25
        d = 'M'+a+' '+(y(i)-9)+' C'+b+' '+(y(i)-38)+' '+b+' '+(y(i)+38)+' '+a+' '+(y(i)+9)
      } else if (i%2 === j%2) {
        const a = x(i)+side*85, b = a+side*(35+Math.abs(i-j)*3+(i<j ? 22 : 0))
        endX = a; endY = y(j)+Math.sign(i-j)*9; angle = side > 0 ? 180 : 0
        d = 'M'+a+' '+y(i)+' C'+b+' '+y(i)+' '+b+' '+endY+' '+a+' '+endY
      } else {
        const a = x(i)-side*85, b = x(j)+side*85
        endX = b; endY = y(j)+Math.sign(i-j)*10; angle = side > 0 ? 180 : 0
        d = 'M'+a+' '+(y(i)+side*8)+' C'+(a-side*58)+' '+(y(i)+side*8)+' '+
          (b+side*58)+' '+endY+' '+b+' '+endY
      }
      if (hot) focus += arrow(d,endX,endY,angle,red,2.8)
      else lines += arrow(d,endX,endY,angle,group[i] === group[j] ? sea : muted,1.6)
    }
    const g = group[i], conflict = g === group[i^1]
    const color = conflict ? red : size[g] > 1 ? palette[g%palette.length] : muted
    nodes += rect(x(i)-84,y(i)-23,168,46,18,conflict ? '#ffe9eb' : '#fff',color,2)
    nodes += text(x(i)-16,y(i)+6,short(literalName(names,literal(i)),11),16,ink,600)
    nodes += rect(x(i)+38,y(i)-13,36,26,10,color)
    nodes += text(x(i)+56,y(i)+5,'S'+(g+1),12,'white',700)
  })
  const legend = run.emptyClause ? 'Empty clause '+run.emptyClause+' forces UNSAT' :
    witness ? 'Red paths certify a contradiction' : 'Arrows show implications'
  return sheet('Implication graph  /  '+run.status,
    count+' strong component'+(count === 1 ? '' : 's')+'   ·   S = component ID   ·   '+legend,
    130+82*n, lines+focus+nodes)
}
