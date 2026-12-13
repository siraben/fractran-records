'use strict';
// Split N = C·V. The control factor C contains *all* copies of the named
// primes. Once the current C is fixed, each fraction acts as an ordinary
// data fraction on V and chooses a new C, just as in Conway's multiline form.
const controls={
  gcd:[7n,13n], rootgame:[173n,7n],
  interpreter:[2n,3n,7n,5n], hamming:[3n,7n], fibonacci:[5n,7n],
  primegame:[7n,3n], pigame:[5n,13n,17n,19n,89n]
};
function controlPart(n,ps) {
  let c=1n;
  for (const p of ps) while (n%p===0n) { n/=p; c*=p; }
  return c;
}
function outgoing(pairs,c,ps) {
  const out=[];
  pairs.forEach(([a,b],i)=>{
    const u=controlPart(a,ps),v=controlPart(b,ps);
    if (c%v) return;
    const den=b/v;
    // Earlier denominator dividing this one would always win instead.
    if (out.some(row=>den%row.den===0n)) return;
    out.push({i,num:a/u,den,dest:c/v*u});
  });
  return out;
}
function drawChoices(host,slug,pairs,state,next) {
  const ps=controls[slug];
  const c=slug==='interpreter'?ps.reduce((p,q,i)=>p*q**state.x[i],1n):controlPart(state.n,ps);
  if (host.chart?.control===c && host.chart.pairs===pairs) {
    host.chart.select(next); return;
  }
  const rows=outgoing(pairs,c,ps).map(({i,num,den,dest})=>({
    i,num:factorText(num),den:factorText(den),dest:factorText(dest)
  }));
  const src=factorText(c);
  const left=Math.max(72,src.length*11+20);
  const gap=70, mid=44+(rows.length-1)*gap/2;
  const digits=Math.max(...rows.map(r=>Math.max(String(r.num).length,String(r.den).length)));
  const right=left+176+Math.max(0,digits-5)*11;
  const width=right+36+Math.max(...rows.map(r=>r.dest.length))*11;
  // Only integer coordinates, rule numbers and BigInts go into this SVG.
  const parts=[`<svg role="img" aria-label="Control factor ${c}. Available lines, in order: ${rows.map(r=>r.i+1).join(', ')}" width="${width}" height="${mid*2}" viewBox="0 0 ${width} ${mid*2}">`];
  parts.push(`<text x="${left-6}" y="${mid-15}" text-anchor="end">${src}</text><path d="M${left-60} ${mid}h60 m-32 -6 l10 6 -10 6"/>`);
  rows.forEach(({num,den,dest,i},j)=>{
    const y=44+j*gap, x=(right+left+82)/2;
    const selected=i===next;
    parts.push(`<g class="choice${selected?' taking':''}" data-rule="${i+1}"><path d="M${left} ${mid} C${left+38} ${mid} ${left+20} ${y} ${left+60} ${y} H${right}"/>`);
    const mark=['M-5 -6 L5 0 -5 6','M-12 -6 L-2 0 -12 6 M-3 -6 L7 0 -3 6',
      'M-5 -6 L5 0 -5 6 Z','M-12 -6 L-2 0 -12 6 Z M-3 -6 L7 0 -3 6'][j];
    if (mark) parts.push(`<path transform="translate(${left+67} ${y})" d="${mark}"/>`);
    else parts.push(`<text class="rank" x="${left+67}" y="${y-11}">${j+1}</text><path d="M${left+63} ${y-5}l9 5 -9 5"/>`);
    if (num!=='1' || den!=='1') {
      const pad=7+Math.max(num.length,den.length)*5.5;
      parts.push(`<rect x="${x-pad}" y="${y-29}" width="${2*pad}" height="58" rx="5"/>`);
      if (den==='1') parts.push(`<text x="${x}" y="${y+6}">${num}</text>`);
      else parts.push(`<text x="${x}" y="${y-8}">${num}</text><path d="M${x-pad+4} ${y}h${2*pad-8}"/><text x="${x}" y="${y+22}">${den}</text>`);
    }
    parts.push(`<circle cx="${right}" cy="${y}" r="4"/><text x="${right+12}" y="${y+5}" text-anchor="start">${dest}</text><text class="rank" x="${right}" y="${y-19}">#${i+1}</text></g>`);
  });
  parts.push(`<circle cx="${left}" cy="${mid}" r="4"/></svg>`);
  host.innerHTML=`<div class="viewport">${parts.join('')}</div>`;
  const viewport=host.firstChild;
  const view=canvas(host,viewport,viewport.firstChild,width,mid*2,false,true);
  host.chart={control:c,pairs,resize:view.resize,select(i){
    for (const el of viewport.querySelectorAll('.choice'))
      el.classList.toggle('taking',Number(el.dataset.rule)===i+1);
  }};
}
if (typeof module!=='undefined') module.exports={controls,controlPart,outgoing};
