'use strict';
// Conway §7: adjacent choices going to the same node share an arrow.
// A double chevron here is the unconditional fall-through, not a multiplication.
function drawFlow(host, fractions, next) {
  if (!host.flowState) {
    new ResizeObserver(()=>{
      if (host.clientWidth!==host.flowState.width) drawFlow(host,host.flowState.fractions,host.flowState.next);
    }).observe(host);
  }
  host.flowState={fractions,next,width:host.clientWidth};
  const ns='http://www.w3.org/2000/svg';
  function add(parent,tag,attrs={},text) {
    const child=document.createElementNS(ns,tag);
    for (const [key,value] of Object.entries(attrs)) child.setAttribute(key,value);
    if (text!==undefined) child.textContent=text;
    parent.append(child);
    return child;
  }
  function path(g,d) { return add(g,'path',{d}); }
  function head(g,x,y,angle,double=false) {
    const h=add(g,'g',{transform:`translate(${x} ${y}) rotate(${angle})`});
    path(h,'M-6 -6 L4 0 L-6 6');
    if (double) path(h,'M-14 -6 L-4 0 L-14 6');
  }
  const key=host.clientWidth+':'+fractions.join(' ');
  if (host.dataset.key!==key) {
    host.dataset.key=key;
    host.replaceChildren();
    if (!fractions.length) host.textContent='Empty list: halt.';
    // Keep labels at reading size; on narrow screens the figure scrolls.
    const groups=[];
    fractions.forEach((f,i)=>{
      const [a,b='1']=f.split('/');
      const w=12+10*Math.max(a.length,b.length);
      if (!groups.length || groups.at(-1).width+w>146 || groups.at(-1).items.length===3)
        groups.push({items:[],width:0});
      const group=groups.at(-1);
      group.items.push({a,b,i,w}); group.width+=w;
    });
    // Break long programs into strips. A always denotes the original start.
    const span=Math.max(120,...groups.map(g=>g.width+16));
    const columns=Math.max(1,Math.min(4,Math.floor((host.clientWidth-32)/span)));
    for (let start=0;start<groups.length;start+=columns) {
      const strip=groups.slice(start,start+columns);
      const left=span/2+16, y=86+(strip.length-1)*25;
      const width=2*left+(strip.length-1)*span, height=y+64;
      const svg=add(host,'svg',{viewBox:`0 0 ${width} ${height}`,width,height,role:'img',
        'aria-label':`Rules ${strip[0].items[0].i+1}–${strip.at(-1).items.at(-1).i+1}. Take the first integral product and return to A.`});
      const entry=add(svg,'g');
      path(entry,`M${left-49} ${y} h49`); head(entry,left-23,y,0);
      if (start) add(entry,'text',{x:left-57,y:y+5},'…');
      const origin=start?left-48:left;
      const top=start?y-28:y;
      add(svg,'text',{x:start?origin-14:origin-55,y:top-12,class:'start'},'A');
      if (start) add(svg,'circle',{cx:origin,cy:top,r:3.7});
      strip.forEach(({items,width:w},j)=>{
        const x=left+span*j, idx=start+j;
        const g=add(svg,'g',{'data-group':idx,class:'arc'});
        if (idx===0) {
          // Teardrop loop, tip on the instruction dot.
          path(g,`M${x} ${y} C${x-74} ${y-82} ${x-2} ${y-82} ${x} ${y}`);
          head(g,x-28.5,y-61.5,0);
        } else {
          const apex=y-56-j*29;
          const center=(origin+x)/2;
          const reach=(x-origin)*0.28;
          path(g,`M${x} ${y} C${x} ${apex} ${center+reach} ${apex} ${center} ${apex} C${origin+Math.min(24,reach)} ${apex} ${origin} ${apex} ${origin} ${top}`);
          head(g,center,apex,180);
        }
        let pos=x-w/2;
        for (const item of items) {
          const label=add(g,'g',{'data-index':item.i,class:'ratio'});
          const mid=pos+item.w/2;
          add(label,'rect',{x:pos,y:y+9,width:item.w,height:48,rx:5});
          add(label,'text',{x:mid,y:y+28},item.a);
          path(label,`M${pos+4} ${y+34} h${item.w-8}`);
          add(label,'text',{x:mid,y:y+51},item.b);
          pos+=item.w;
          if (pos<x+w/2-1) add(g,'text',{x:pos,y:y+38},',');
        }
        if (!items.some(({a,b})=>BigInt(a)%BigInt(b)===0n)) {
          const fallback=add(svg,'g',{'data-miss':idx});
          const length=j+1<strip.length?span:49;
          path(fallback,`M${x} ${y} h${length}`); head(fallback,x+length/2+5,y,0,true);
          if (j===strip.length-1 && idx+1<groups.length)
            add(fallback,'text',{x:x+57,y:y+5},'…');
        }
        add(svg,'circle',{cx:x,cy:y,r:4});
      });
    }
  }
  const chosen=host.querySelector(`[data-index="${next}"]`);
  if (chosen && !chosen.classList.contains('taking')) {
    const box=chosen.getBoundingClientRect(), viewport=host.getBoundingClientRect();
    if (box.bottom>viewport.bottom || box.top<viewport.top)
      host.scrollTop+=box.bottom-viewport.bottom+8;
  }
  const rank=chosen?Number(chosen.parentNode.dataset.group):Infinity;
  for (const el of host.querySelectorAll('[data-index],[data-group],[data-miss]')) {
    el.classList.toggle('taking',el===chosen || el===chosen?.parentNode);
    el.classList.toggle('missed',Number(el.dataset.miss)<rank);
  }
}
