'use strict';
const powerText=(p,e)=>String(p)+(e===1n?'':String(e).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]));
// Strip a prime in logarithmically many divisions, even for large counters.
function extractPower(n,p) {
  let e=0n;
  const powers=[];
  for (let k=1n,v=p;n%v===0n;k*=2n,v*=v) powers.push([v,k]);
  for (const [v,count] of powers.reverse()) {
    if (n%v===0n) {n/=v; e+=count;}
  }
  return [n,e];
}
function factorText(n) {
  if (n<1n) throw RangeError('Expected a positive integer');
  const factors=[];
  // A guest typed in the evaluator can include arbitrary 30-digit numbers.
  // Bound trial division and mark unresolved cofactors; all records are smooth.
  for (let p=2n;p*p<=n;p=p===2n?3n:p+2n) {
    if (p>10000n) { factors.push(`[${n}]`); n=1n; break; }
    if (n%p) continue;
    let e;
    [n,e]=extractPower(n,p);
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

// End of each contiguous rule block, in one-based priority order.
const ruleBlocks={
  gcd:[[4,'Reload'],[7,'Compare'],[8,'Trigger']],
  fibonacci:[[2,'Transfer'],[4,'Return'],[6,'Save and start']],
  hamming:[[1,'Clear marker'],[4,'Halve and restore'],[5,'Count one']],
  primegame:[[5,'Pair and reload'],[6,'Change divisor'],[8,'Restart']],
  rootgame:[[1,'Restore'],[3,'Scale up'],[5,'Refill'],[8,'Scale or enter'],[10,'Subtract'],[12,'Clean up']],
  interpreter:[[2,'Restore mode'],[5,'Borrow or rewind'],[7,'Install or discard'],[9,'Divide'],[13,'Read and transfer'],[14,'Advance']],
  pigame:[[2,'Restore mode'],[9,'Transfer and multiply'],[15,'Change mode'],[17,'Expand precision'],[21,'Divide and clear'],[22,'Start']]
};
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
  const preview=host.id==='adder';
  const viewport=document.createElement('div');
  viewport.className='viewport'; host.append(viewport);
  const y=143, height=188;
  const items=fs.map(f=>{
    const [n,d]=f.split('/').map(BigInt);
    const a=factorText(n), b=factorText(d);
    const w=18+11*Math.max(a.length,b.length);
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
  const slug=host.closest('.entry')?.dataset.slug || host.dataset.slug;
  const blocks=ruleBlocks[slug] || [];
  const keyBox=document.createElement('div');keyBox.className='phase-key';
  let start=0;
  for (const [end,label] of blocks) {
    const a=items[start],b=items[end-1];
    const left=a.x-a.w/2-8,right=b.x+b.w/2+8;
    parts.push(`<rect class="block" x="${left}" width="${right-left}" y="25" height="78" rx="8"/>`);
    const tag=document.createElement('span');
    tag.textContent=`${start+1===end?end:`${start+1}–${end}`} · ${label}`;
    keyBox.append(tag);start=end;
  }
  const head=(x,z,angle,two=false)=>`<g transform="translate(${x} ${z}) rotate(${angle})"><path d="M-5 -5 L4 0 -5 5${two?' M-12 -5 L-3 0 -12 5':''}"/></g>`;
  const first=items[0].x;
  parts.push(`<path d="M${first} ${y+30}v-30"/>${head(first,y+17,-90)}<text class="start" x="${first-16}" y="${y+23}">A</text>`);
  items.forEach(({x,w,a,b,always},i)=>{
    const prior=i?items[i-1].x:0;
    const rail=i?`M${x} 14 H${prior}`:`M${x} 14 H32 Q12 14 12 34 V${y-20} Q12 ${y} 32 ${y} H${x}`;
    parts.push(`<g data-return="${i}"><path d="${rail}"/>${i?head((x+prior)/2,14,180):head(12,74,90)}</g>`);
    parts.push(`<g class="arc" data-group="${i}"><path d="M${x} ${y} V14"/>${head(x,116,-90)}<g class="ratio" data-index="${i}"><rect x="${x-w/2}" y="33" width="${w}" height="62" rx="5"/>`);
    if (b==='1') parts.push(`<text x="${x}" y="69">${a}</text>`);
    else parts.push(`<text x="${x}" y="55">${a}</text><path d="M${x-w/2+5} 63h${w-10}"/><text x="${x}" y="85">${b}</text>`);
    parts.push(`</g></g>`);
    if (!always) {
      const end=items[i+1]?.x ?? width-8;
      parts.push(`<g data-miss="${i}"><path d="M${x} ${y} H${end}"/>${head((x+end)/2+4,y,0,true)}</g>`);
    }
    parts.push(`<circle cx="${x}" cy="${y}" r="4"/><text class="rank" x="${x+(i?0:18)}" y="${y+22}">${i+1}</text>`);
  });
  svg.innerHTML=parts.join('');
  let selected=-2;
  const view=canvas(host,viewport,svg,width,height,preview,preview,()=>({
    x:items[selected]?.x ?? width,y:height/2,margin:items[selected]?.w/2 || 15
  }));
  if (blocks.length) host.append(keyBox);
  return {key,resize:view.resize,select(i){
    if (i===selected) return;
    selected=i;
    const block=i<0?-1:blocks.findIndex(([end])=>i<end);
    svg.querySelectorAll('.block').forEach((box,j)=>{
      box.classList.toggle('current',block===j);
      keyBox.children[j].classList.toggle('current',block===j);
    });
    for (const el of svg.querySelectorAll('[data-index],[data-group],[data-return],[data-miss]')) {
      const d=el.dataset;
      el.classList.toggle('taking',Number(d.index)===i || Number(d.group)===i || Number(d.return)<=i);
      el.classList.toggle('missed',Number(d.miss)<(i<0?Infinity:i));
    }
    view.focus();
  }};
}

// Keep a fixed viewport. Move the SVG camera, never the surrounding page.
// x and y are the image origin in CSS pixels; k is pixels per SVG unit.
function canvas(host,viewport,svg,width,height,preview,fit,anchor=()=>null) {
  let w=0,h=0,minimum,frame,cam,target;
  const reduced=matchMedia('(prefers-reduced-motion: reduce)');
  const origin=svg.viewBox.baseVal;
  const ox=origin.x,oy=origin.y;
  const center=k=>({k,x:(w-width*k)/2,y:(h-height*k)/2});
  function paint(c) {
    cam=c;
    svg.setAttribute('viewBox',`${ox-c.x/c.k} ${oy-c.y/c.k} ${w/c.k} ${h/c.k}`);
  }
  // Retarget the pending frame instead of restarting the animation on
  // every wheel event. Trackpads can send several events per frame.
  let start,from;
  function tick(now) {
    frame=null;
    const t=Math.max(0,(now-start)/150);
    if (t>=1) return paint(target);
    const mix=key=>target[key]+(from[key]-target[key])*(1-t)**3;
    paint({x:mix('x'),y:mix('y'),k:mix('k')});
    frame=requestAnimationFrame(tick);
  }
  function move(c,animate=true) {
    target=c;
    if (!cam || !animate || reduced.matches) {
      cancelAnimationFrame(frame);
      frame=null;
      return paint(c);
    }
    if (from!==cam || frame==null) start=performance.now();
    from=cam;
    if (frame==null) frame=requestAnimationFrame(tick);
  }
  function focus(animate=true) {
    const pos=anchor();
    if (!pos || !target || fit) return;
    const {k,x,y}=target;
    const px=x+pos.x*k,py=y+pos.y*k;
    const margin=Math.min(w/2,(pos.margin??26)*k+8);
    if (px<margin || px>w-margin || py<20 || py>h-20)
      move({x:w/2-pos.x*k,y:h/2-pos.y*k,k},animate);
  }
  function resize() {
    if (!viewport.clientWidth) return;
    const oldW=w,oldH=h;
    w=viewport.clientWidth;
    const limit=parseFloat(getComputedStyle(viewport).maxHeight) || Infinity;
    h=host.id==='control'?viewport.clientHeight:
      Math.ceil(Math.min(height,limit,svg.classList.contains('network')?height*w/width:height));
    if (cam && oldW===w && oldH===h) return;
    svg.setAttribute('width',w); svg.setAttribute('height',h);
    minimum=Math.min(1,w/width,h/height);
    if (fit) move(center(minimum),false);
    else if (!cam) move({...center(1),x:Math.max(0,(w-width)/2)},false);
    else move({k:cam.k,x:cam.x+(w-oldW)/2,y:cam.y+(h-oldH)/2},false);
    focus(false);
  }
  resize();
  if (preview) return {resize,focus};
  // The pointer or pinch midpoint stays on the same point in the diagram.
  function zoom(k,x=w/2,y=h/2,dx=0,dy=0,animate=true) {
    fit=false;
    k=Math.max(minimum/2,Math.min(8,k));
    const ratio=k/target.k;
    move({k,x:x+dx-(x-target.x)*ratio,y:y+dy-(y-target.y)*ratio},animate);
  }
  function reset() { fit=true;move(center(minimum)); }
  const tools=document.createElement('div'); tools.className='canvas-tools';
  for (const [name,label,click] of [['−','Zoom out',()=>zoom(target.k/1.25)],['Fit','Fit whole program',reset],
      ['+','Zoom in',()=>zoom(target.k*1.25)],['1:1','Actual size (1:1)',()=>zoom(1)]]) {
    const button=document.createElement('button'); button.type='button';
    button.textContent=name; button.setAttribute('aria-label',label); button.onclick=click;
    tools.append(button);
  }
  host.append(tools);
  viewport.classList.add('interactive');
  viewport.tabIndex=0;
  viewport.setAttribute('aria-label','Diagram. Drag or use arrows to pan, wheel, pinch or + and − to zoom, 0 to fit.');
  viewport.ondblclick=reset;
  viewport.onkeydown=e=>{
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    const step={ArrowLeft:[45,0],ArrowRight:[-45,0],ArrowUp:[0,45],ArrowDown:[0,-45]}[e.key];
    if (step) zoom(target.k,w/2,h/2,...step);
    else if (e.key==='0') reset();
    else if (['+','=','-'].includes(e.key)) zoom(target.k*(e.key==='-' ? .8 : 1.25));
    else return;
    e.preventDefault();
  };
  const point=e=>{
    const b=svg.getBoundingClientRect();return {x:e.clientX-b.left,y:e.clientY-b.top};
  };
  viewport.addEventListener('wheel',e=>{
    e.preventDefault();
    const {x,y}=point(e), unit=e.deltaMode===1?16:e.deltaMode===2?h:1;
    if (e.shiftKey || (!e.ctrlKey && Math.abs(e.deltaX)>Math.abs(e.deltaY)))
      zoom(target.k,x,y,-unit*(e.deltaX||e.deltaY),0,false);
    else zoom(target.k*Math.exp(-unit*e.deltaY*(e.ctrlKey ? .008 : .002)),x,y,0,0,!e.ctrlKey);
  },{passive:false});
  const pointers=new Map();
  function gesture() {
    const [a,b]=pointers.values();
    return b?{x:(a.x+b.x)/2,y:(a.y+b.y)/2,d:Math.max(1,Math.hypot(a.x-b.x,a.y-b.y))}:{...a,d:1};
  }
  viewport.onpointerdown=e=>{
    if (e.button!==0 || pointers.size>=2) return;
    viewport.setPointerCapture(e.pointerId);
    pointers.set(e.pointerId,point(e)); move(cam,false);
  };
  viewport.onpointermove=e=>{
    if (!pointers.has(e.pointerId)) return;
    const old=gesture();pointers.set(e.pointerId,point(e));const now=gesture();
    zoom(cam.k*now.d/old.d,old.x,old.y,now.x-old.x,now.y-old.y,false);
  };
  viewport.onlostpointercapture=viewport.onpointercancel=viewport.onpointerup=e=>pointers.delete(e.pointerId);
  return {resize,focus};
}
if (typeof window!=='undefined') {
  const observer=new ResizeObserver(entries=>entries.forEach(({target})=>target.chart?.resize()));
  document.querySelectorAll('.flow').forEach(el=>observer.observe(el));
}
if (typeof module!=='undefined') module.exports={factorText,fractionText};
