'use strict';
// Split N = C·V. The control factor C contains *all* copies of the named
// primes. Once the current C is fixed, each fraction acts as an ordinary
// data fraction on V and chooses a new C, just as in Conway's multiline form.
const controls={
  interpreter:[2n,3n,7n,5n], hamming:[3n,7n], fibonacci:[5n,7n],
  primegame:[7n,3n], pigame:[5n,19n,23n,29n,89n]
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
  const rows=outgoing(pairs,c,ps);
  const gap=61, mid=36+(rows.length-1)*gap/2;
  const digits=Math.max(...rows.map(r=>Math.max(String(r.num).length,String(r.den).length)));
  const right=232+Math.max(0,digits-5)*10;
  const width=right+36+Math.max(...rows.map(r=>String(r.dest).length))*10;
  // Only integer coordinates, rule numbers and BigInts go into this SVG.
  const parts=[`<svg role="img" aria-label="Control factor ${c}. Available lines, in order: ${rows.map(r=>r.i+1).join(', ')}" width="${width}" height="${mid*2}" viewBox="0 0 ${width} ${mid*2}">`];
  parts.push(`<text x="58" y="${mid-15}">${c}</text><path d="M10 ${mid}h60 m-32 -6 l10 6 -10 6"/>`);
  rows.forEach(({num,den,dest,i},j)=>{
    const y=36+j*gap, x=(right+152)/2;
    const selected=i===next;
    parts.push(`<g class="choice${selected?' taking':''}" data-rule="${i+1}"><path d="M70 ${mid} C108 ${mid} 90 ${y} 130 ${y} H${right}"/>`);
    const mark=['M-5 -6 L5 0 -5 6','M-12 -6 L-2 0 -12 6 M-3 -6 L7 0 -3 6',
      'M-5 -6 L5 0 -5 6 Z','M-12 -6 L-2 0 -12 6 Z M-3 -6 L7 0 -3 6'][j];
    if (mark) parts.push(`<path transform="translate(137 ${y})" d="${mark}"/>`);
    else parts.push(`<text class="rank" x="137" y="${y-7}">${j+1}</text><path d="M133 ${y-5}l9 5 -9 5"/>`);
    if (num!==1n || den!==1n) {
      const pad=6+Math.max(String(num).length,String(den).length)*5;
      parts.push(`<rect x="${x-pad}" y="${y-24}" width="${2*pad}" height="48" rx="5"/>`);
      if (den===1n) parts.push(`<text x="${x}" y="${y+6}">${num}</text>`);
      else parts.push(`<text x="${x}" y="${y-5}">${num}</text><path d="M${x-pad+4} ${y}h${2*pad-8}"/><text x="${x}" y="${y+18}">${den}</text>`);
    }
    parts.push(`<circle cx="${right}" cy="${y}" r="4"/><text x="${right+12}" y="${y+5}" text-anchor="start">${dest}</text><text class="rank" x="${right}" y="${y-12}">#${i+1}</text></g>`);
  });
  parts.push(`<circle cx="70" cy="${mid}" r="4"/></svg>`);
  host.innerHTML=parts.join('');
}
if (typeof module!=='undefined') module.exports={controls,controlPart,outgoing};
