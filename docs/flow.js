'use strict';
const powerText=(p,e)=>String(p)+(e===1n?'':String(e).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]));
function factorText(n) {
  if (n<1n) throw RangeError('Expected a positive integer');
  const factors=[];
  // A guest typed in the evaluator can include arbitrary 30-digit numbers.
  // Bound trial division and mark unresolved cofactors; all records are smooth.
  for (let p=2n;p*p<=n;p=p===2n?3n:p+2n) {
    if (p>10000n) { factors.push(`[${n}]`); n=1n; break; }
    if (n%p) continue;
    // Divide in powers of two so very large exponents stay inexpensive.
    let e=0n, power=p, k=1n;
    const powers=[];
    while (n%power===0n) {
      powers.push([power,k]); power*=power; k*=2n;
    }
    for (const [v,count] of powers.reverse()) {
      if (n%v===0n) {n/=v; e+=count;}
    }
    factors.push(powerText(p,e));
  }
  if (n!==1n) factors.push(String(n));
  return factors.join('·') || '1';
}
function fractionText(pair) {
  const [a,b]=pair.map(factorText);
  const wrap=s=>s.includes('·')?`(${s})`:s;
  return b==='1'?a:`${wrap(a)}/${wrap(b)}`;
}

// One continuous directed graph. The bottom path tests the next fraction;
// the top path carries a successful product back to the initial dot.
function drawFlow(host,fractions,next) {
  const key=fractions.join(' ');
  if (!host.chart || host.chart.key!==key) {
    host.replaceChildren();
    if (!fractions.length) {
      host.chart=null; host.textContent='Empty list: halt.'; return;
    }
    host.chart=makeChart(host,fractions,key);
  }
  host.chart.select(next);
}
function makeChart(host,fs,key) {
  const preview=host.classList.contains('prime-preview') || host.id==='adder';
  const viewport=document.createElement('div');
  viewport.className='viewport'; host.append(viewport);
  const y=135, height=174;
  const items=fs.map(f=>{
    const [n,d]=f.split('/').map(BigInt);
    const a=factorText(n), b=factorText(d);
    const w=16+10*Math.max(a.length,b.length);
    return {a,b,w,always:n%d===0n};
  });
  let width=35;
  for (const item of items) {
    item.x=width+item.w/2;
    width+=item.w+28;
  }
  width+=28;
  const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox',`0 0 ${width} ${height}`);
  svg.setAttribute('role','img');
  svg.setAttribute('aria-label',`Test in order: ${fs.join(', ')}. Take the first integral product back to A.`);
  viewport.append(svg);
  // SVG text is generated only from validated positive integers.
  const parts=[];
  const head=(x,z,angle,two=false)=>`<g transform="translate(${x} ${z}) rotate(${angle})"><path d="M-5 -5 L4 0 -5 5${two?' M-12 -5 L-3 0 -12 5':''}"/></g>`;
  const first=items[0].x;
  parts.push(`<path d="M${first} ${y+30}v-30"/>${head(first,y+17,-90)}<text class="start" x="${first-16}" y="${y+23}">A</text>`);
  items.forEach(({x,w,a,b,always},i)=>{
    const prior=i?items[i-1].x:0;
    const rail=i?`M${x} 14 H${prior}`:`M${x} 14 H32 Q12 14 12 34 V115 Q12 ${y} 32 ${y} H${x}`;
    parts.push(`<g data-return="${i}"><path d="${rail}"/>${i?head((x+prior)/2,14,180):head(12,74,90)}</g>`);
    parts.push(`<g class="arc" data-group="${i}"><path d="M${x} ${y} V14"/>${head(x,108,-90)}<g class="ratio" data-index="${i}"><rect x="${x-w/2}" y="36" width="${w}" height="54" rx="5"/>`);
    if (b==='1') parts.push(`<text x="${x}" y="69">${a}</text>`);
    else parts.push(`<text x="${x}" y="55">${a}</text><path d="M${x-w/2+5} 63h${w-10}"/><text x="${x}" y="82">${b}</text>`);
    parts.push(`</g></g>`);
    if (!always) {
      const end=items[i+1]?.x ?? width-8;
      parts.push(`<g data-miss="${i}"><path d="M${x} ${y} H${end}"/>${head((x+end)/2+4,y,0,true)}</g>`);
    }
    parts.push(`<circle cx="${x}" cy="${y}" r="4"/><text class="rank" x="${x+(i?0:18)}" y="${y+22}">${i+1}</text>`);
  });
  svg.innerHTML=parts.join('');
  let selected=-2;
  const view=canvas(host,viewport,svg,width,height,preview,preview,scale=>{
    const x=(items[selected]?.x ?? width)*scale;
    const margin=(items[selected]?.w/2 || 15)*scale+10;
    if (x-margin<viewport.scrollLeft || x+margin>viewport.scrollLeft+viewport.clientWidth)
      viewport.scrollLeft=x-viewport.clientWidth/2;
  });
  return {key,resize:view.resize,select(i){
    if (i===selected) return;
    selected=i;
    for (const el of svg.querySelectorAll('[data-index],[data-group],[data-return],[data-miss]')) {
      const d=el.dataset;
      el.classList.toggle('taking',Number(d.index)===i || Number(d.group)===i || Number(d.return)<=i);
      el.classList.toggle('missed',Number(d.miss)<(i<0?Infinity:i));
    }
    view.focus();
  }};
}

function canvas(host,viewport,svg,width,height,preview,fit,focus) {
  let scale=1;
  function size() {
    if (!viewport.clientWidth) return;
    const maxHeight=parseFloat(getComputedStyle(viewport).maxHeight) || Infinity;
    scale=fit?Math.min(1,viewport.clientWidth/width,maxHeight/height):scale;
    svg.setAttribute('width',width*scale);
    svg.setAttribute('height',height*scale);
    focus(scale);
  }
  if (!preview) {
    viewport.tabIndex=0;
    viewport.setAttribute('aria-label','Program canvas. Scroll or drag to pan.');
    const tools=document.createElement('div'); tools.className='canvas-tools';
    for (const [name,label,factor] of [['−','Zoom out',0.8],['Fit','Fit whole program',0],['+','Zoom in',1.25],['1:1','Actual size',1]]) {
      const button=document.createElement('button'); button.type='button';
      button.textContent=name; button.setAttribute('aria-label',label);
      button.onclick=()=>{
        fit=!factor;
        scale=factor===1?1:Math.min(3,Math.max(0.15,scale*factor));
        size();
      };
      tools.append(button);
    }
    host.append(tools);
    viewport.onpointerdown=e=>{
      if (e.button!==0 || e.pointerType==='touch') return;
      viewport.setPointerCapture(e.pointerId);
      const start=viewport.scrollLeft+e.clientX, top=viewport.scrollTop+e.clientY;
      viewport.onpointermove=ev=>{viewport.scrollLeft=start-ev.clientX;viewport.scrollTop=top-ev.clientY;};
    };
    viewport.onlostpointercapture=()=>{viewport.onpointermove=null;};
  }
  let lastWidth=host.clientWidth;
  size();
  return {resize(){if (lastWidth!==host.clientWidth) {lastWidth=host.clientWidth;size();}},focus(){focus(scale);}};
}
if (typeof window!=='undefined') {
  const observer=new ResizeObserver(entries=>entries.forEach(({target})=>target.chart?.resize()));
  document.querySelectorAll('.flow').forEach(el=>observer.observe(el));
}
if (typeof module!=='undefined') module.exports={factorText,fractionText};
