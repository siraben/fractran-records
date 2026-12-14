'use strict';
// Conway's multiline form. Node names are control factors. Only arrows
// reachable from the specified input family are drawn. Each edge names the
// original one-based rows; its *data* fraction is derived from the listing.
// Bend is the signed displacement of the midpoint, positive to the left.
function layout(slug,pairs) {
  const nodes=new Map(), edges=[];
  function node(c,x,y,name=factorText(BigInt(c))) { nodes.set(String(c),{x,y,name}); }
  function edge(a,b,ids,bend=0,side=1,at=0.5) {
    edges.push({from:String(a),to:String(b),ids:[].concat(ids),bend,side,at});
  }
  const loop=(a,ids,dir,side=1)=>edge(a,a,ids,dir,side);
  const mode=(m,x,y)=>node(m,x,y,'m'+'₀₁₂₃₄₅₆₇₈'[m]);
  let width,height,start,stop;
  if (slug==='guest') {
    // These are decision points, not extra FRACTRAN steps. The first
    // unconditional rule cuts off all remaining, unreachable options.
    const always=pairs.findIndex(([a,b])=>a%b===0n);
    const n=always<0?pairs.length:always+1;
    const labelWidth=Math.max(22,...pairs.slice(0,n).flat().map(v=>factorText(v).length*11+12));
    width=Math.max(310,2*labelWidth+255);
    height=n<=3?310:230+100*(n-1);
    const x=n<=3?width/2:width-Math.max(90,labelWidth/2+10);
    node(1,x,155,'A');start=[1,-65,0];
    if (n<=3) {
      if (n) loop(1,1,'up');
      if (n>=2) loop(1,2,'down');
      if (n===3) loop(1,3,'right');
      if (always<0) stop=[1,62,n===3?54:0];
    } else {
      start=[1,62,0];
      loop(1,1,'up');
      for (let i=2;i<=n;i++) {
        node(i,x,155+100*(i-1),`#${i}`);
        edge(i-1,i,[]);
        edge(i,1,i,'return');
      }
      if (always<0) stop=[n,0,58];
    }
  } else if (slug==='rootgame') {
    width=790; height=440;
    const scale=173**3, refill=173**2;
    node(173,285,220);node(scale,95,220);node(1,490,220);node(refill,690,220);
    start=[173,-62,-69]; stop=[1,66,69];
    loop(scale,2,'up');edge(scale,173,3,32);
    loop(173,6,'up');edge(173,scale,7,32);edge(173,1,8);
    loop(1,9,'up');edge(1,refill,[10,11],32);loop(1,12,'down');
    loop(refill,4,'up');edge(refill,1,5,32);
  } else if (slug==='gcd') {
    width=630; height=290; start=[1,-60,0]; stop=[1,0,68];
    node(1,120,160);node(7,320,160);node(13,525,160);
    loop(1,[5,6,7],'up');edge(1,7,8,30);
    edge(7,13,[1,2],30);edge(7,1,4,30);edge(13,7,3,30);
  } else if (slug==='hamming') {
    width=650; height=270; start=[1,-52,0]; stop=[1,0,62];
    node(1,85,155);node(9,245,155);node(21,410,155);node(49,565,155);
    edge(1,9,4,28); loop(1,5,'up');
    edge(9,1,1,28);edge(9,21,2,28);
    edge(21,49,2,28);edge(21,9,3,28);edge(49,21,3,28);
  } else if (slug==='fibonacci') {
    width=760; height=440; start=[1,-56,0];
    node(1,100,240);node(109375,305,240);node(16807,175,60);node(42875,410,60);
    node(3125,540,240);node(1225,675,365);node(35,305,365);
    loop(1,5,'up');edge(1,109375,6);
    edge(109375,16807,1,0,-1);edge(109375,3125,3,0,1,.64);
    edge(16807,42875,2);edge(42875,109375,2);
    edge(3125,1225,4,26);edge(1225,3125,2,26,[530,315]);edge(1225,35,3);edge(35,1,3);
  } else if (slug==='primegame') {
    width=1340; height=1110; start=[1,-65,-64];
    // The only crossing without a node is the 7³ → 3·7 branch.
    for (const [x,y,u,v] of [
      [0,0,130,650],[0,1,130,410],[0,2,580,410],[0,3,740,175],
      [0,4,1110,650],[0,5,535,800],[1,0,740,570],[1,1,450,650],
      [1,2,130,175],[1,3,1110,410],[1,4,130,880],[2,0,305,410],
      [2,1,740,410],[2,2,910,650],[2,3,740,880],[3,0,450,175],
      [3,1,1110,175],[3,2,320,880],[4,0,910,410],[4,1,910,880],[5,0,535,960]
    ]) node(7**x*3**y,u,v);
    edge(1,21,5,32);edge(1,567,6);loop(1,7,'left');edge(1,3,8);
    edge(3,63,5);edge(9,49,2,0,1,.25);edge(27,147,2);edge(81,441,2);edge(243,1323,2);
    edge(7,147,5,27);edge(21,1,4,32);edge(21,441,5);edge(63,343,2);
    edge(189,1029,2);edge(567,3087,2);edge(49,3,3);
    edge(147,9,3,0,-1);edge(147,7,4,27);edge(441,2401,2);edge(1323,7203,2);
    edge(343,27,1);edge(343,21,3,0,1,.75);edge(1029,81,1,98);edge(1029,63,3,-105,-1);
    edge(3087,243,1);edge(3087,16807,2,0,-1);
    edge(2401,189,1,0,1,.38);edge(2401,147,3,0,-1);edge(7203,567,1,155);edge(7203,441,3,0,1,.36);
    edge(16807,1323,1,0,-1);
  } else if (slug==='interpreter') {
    width=1060; height=715; start=[0,-60,0]; stop=[5,62,0];
    for (let i=0;i<=5;i++) mode(i,95+170*i,355);
    mode(6,180,140);mode(7,350,140);mode(8,535,140);
    edge(0,6,3,0,[72,245]);loop(0,[4,5],'down');edge(0,1,14);
    edge(1,7,3,0,[265,207],.67);loop(1,6,'down');edge(1,2,14);
    edge(2,8,3,0,[442,207],.67);edge(2,3,14);
    edge(3,4,14,28);loop(4,8,'up');edge(4,2,9,172);edge(4,3,13,28);edge(4,5,14,28);
    loop(5,10,'up');edge(5,0,11,285);loop(5,12,'down',[1000,430]);edge(5,4,13,28,1,.61);
    loop(6,7,'up');edge(6,1,11,0,[265,269],.67);edge(7,2,11,0,[440,269],.67);edge(7,6,13,0,-1);edge(8,7,13,0,-1);
  } else if (slug==='pigame') {
    width=1010; height=750; start=['off',-65,-68];
    node('off',345,145,'1');node('tag',635,145,'89');
    mode(5,100,145);mode(6,855,145);mode(4,855,380);mode(3,345,380);
    mode(1,100,380);mode(2,345,590);mode(0,100,590);
    loop('off',18,'up');edge('off',5,19,26);loop('off',[20,21],'down');edge('off','tag',22);
    loop('tag',16,'up');edge('tag',6,17);
    loop(6,6,'up');edge(6,'tag',11,70,1,.64);edge(6,4,14,30);
    loop(4,5,'right');edge(4,6,8,30,1,.3);edge(4,3,9,0,-1);
    loop(3,6,'down');edge(3,1,7,30);edge(3,2,9,62);edge(3,'off',10,85,1,.44);
    loop(1,4,'up');edge(1,3,15,30);
    loop(2,6,'down');edge(2,0,14,30);edge(2,4,15,-60,-1);
    loop(0,3,'down');edge(0,2,15,30);
    loop(5,5,'up');edge(5,'off',[12,13],26);
  } else throw Error(`Unknown program ${slug}`);
  return {nodes,edges,width,height,start,stop};
}

function networkState(slug,state) {
  if (slug==='interpreter') return String(state.x[0]+state.x[1]);
  let c=controlPart(state.n,controls[slug]);
  if (slug==='rootgame') while (c%7n===0n) c=c/7n*173n;
  if (slug!=='pigame') return String(c);
  if (c===1n) return 'off';
  if (c===89n) return 'tag';
  let m=0;
  for (const p of [5n,17n]) while (c%p===0n) {m++; c/=p;}
  return String(m);
}
// Regions use the same control IDs and coordinates as layout(). These are
// parts of the graph, not assertions that shared rows have just one job.
const regions={
  gcd:[[[1],10,2,203,254,'Pair inputs and store the difference'],[[7,13],238,74,375,190,'Reload the minimum and difference']],
  hamming:[[[1],8,3,151,235,'Mark the next one'],[[9,21,49],166,62,470,192,'Halve and carry the marker']],
  fibonacci:[[[1],12,73,129,229,'Save the first exponent'],[[16807,42875,109375],148,10,324,268,'Copy the second exponent'],[[3125,1225],486,185,253,233,'Restore saved units'],[[35],239,314,143,105,'Exit']],
  rootgame:[[[173,173**3],10,22,365,335,'Scale by 100'],[[1,173**2],391,23,385,382,'Subtract successive odds and reduce modulo 10']],
  interpreter:[[[0,1],12,306,309,227,'Rewind and install the quotient'],[[6,7,8],87,0,525,190,'Reject and clear the trial'],[[2,3,4],356,196,474,239,'Count units and carry'],[[5],853,183,198,318,'Read a digit or separator']],
  pigame:[[['off',5],18,0,435,299,'Entry, division and cleanup'],[['tag',6],542,23,455,224,'Expand precision'],[[0,1,2,3,4],16,302,979,429,'Multiply and transfer accumulators']],
  primegame:[[[1,21],14,537,510,190,'Pair, test and restart'],[[3,63,343,9,49],44,52,602,455,'Prepare the next block'],[[27,147,7,81,441,2401,189,1029],666,37,617,688,'Shared counter transfers'],[[567,3087,243,1323,7203,16807],31,749,1230,326,'Reload after a failed trial']]
};
function network(host,slug,pairs,preview=false) {
  const {nodes,edges,width,height,start,stop}=layout(slug,pairs);
  const guest=slug==='guest', chain=guest && nodes.size>1;
  // Measure paths off-document: each geometry read would otherwise flush
  // pending layout, including unrelated formulas and diagrams.
  const viewport=document.createElement('div'); viewport.className='viewport';
  const add=(p,tag,attrs,text)=>{
    const e=document.createElementNS('http://www.w3.org/2000/svg',tag);
    for (const [k,v] of Object.entries(attrs)) e.setAttribute(k,v);
    if (text!==undefined) e.textContent=text;
    p.append(e);return e;
  };
  // Include the full numerator and denominator, not just the node positions.
  // Leave room for fallback fonts, bold active labels and device-pixel rounding.
  const pad=24;
  const frameWidth=width+2*pad, frameHeight=height+2*pad;
  const svg=add(viewport,'svg',{viewBox:`${-pad} ${-pad} ${frameWidth} ${frameHeight}`,role:'img',class:chain?'network long-guest':guest?'network guest-network':'network',
    'aria-label':`${slug} control flow, with ${nodes.size} control states. Fractions are in priority order.`});
  const ink=add(svg,'g',{class:'edges'}), labels=add(svg,'g',{});
  const styles=['M-7 -7 L6 0 -7 7','M-12 -7 L1 0 -12 7 M-2 -7 L11 0 -2 7',
    'M-7 -7 L6 0 -7 7 Z','M-12 -7 L1 0 -12 7 Z M-2 -7 L11 0 -2 7'];
  function arrow(group,d,priority,at=.5,distance=null) {
    const path=add(group,'path',{d});
    const s=distance??path.getTotalLength()*at;
    const {x,y}=path.getPointAtLength(s), b=path.getPointAtLength(s+0.5);
    const angle=Math.atan2(b.y-y,b.x-x);
    add(group,'path',{d:styles[priority],transform:`translate(${x} ${y}) rotate(${angle*180/Math.PI})`});
    return {x,y,angle};
  }
  function terminal([id,dx,dy],entry) {
    const {x,y}=nodes.get(String(id));
    arrow(ink,entry?`M${x+dx} ${y+dy} L${x} ${y}`:`M${x} ${y} l${dx} ${dy}`,0);
  }
  terminal(start,true);if (stop) terminal(stop,false);
  const ranks=new Map();
  const paths=edges.map(({from,to,ids,bend,side,at})=>{
    const src=nodes.get(from),dst=nodes.get(to);
    const rank=ranks.get(from)||0; ranks.set(from,rank+1);
    const g=add(ink,'g',{'data-rows':ids.join(',')});
    const l=add(labels,'g',{});
    const title=`${src.name} → ${dst.name} · `+(ids.length?ids.map(i=>`#${i} ${fractionText(pairs[i-1])}`).join(', '):'Try the next fraction');
    add(g,'title',{},title);add(l,'title',{},title);
    const dx=dst.x-src.x,dy=dst.y-src.y,len=Math.hypot(dx,dy);
    let path=`M${src.x} ${src.y} `;
    if (len===0) {
      const [u,v]={up:[0,-1],down:[0,1],left:[-1,0],right:[1,0]}[bend];
      path+=`c${u*99+v*62} ${v*99-u*62} ${u*99-v*62} ${v*99+u*62} 0 0`;
    } else if (bend==='return') {
      // Join the common return path up the left side of the diagram.
      path+=`H70 Q40 ${src.y} 40 ${src.y-30} V${dst.y+30} Q40 ${dst.y} 70 ${dst.y} H${dst.x}`;
    } else if (slug==='interpreter' && bend>100) {
      const turn=bend>200 ? .32 : .18;
      path+=`c${dx*turn} ${bend*4/3} ${dx*(1-turn)} ${bend*4/3} ${dx} 0`;
    } else {
      path+=`q${dx/2+2*bend*dy/len} ${dy/2-2*bend*dx/len} ${dx} ${dy}`;
    }
    if (slug==='primegame' && from==='343' && to==='21') add(g,'path',{d:path,class:'under'});
    const {x,y,angle}=arrow(g,path,rank,at,bend==='return'?(src.x-40)/2:null);
    const parts=ids.map(i=>pairs[i-1].map(n=>factorText(guest?n:n/controlPart(n,controls[slug]))));
    const sizes=parts.map(([a,b])=>Math.max(a.length,b.length)*10+6);
    const w=sizes.reduce((a,b)=>a+b,0)+10*Math.max(0,ids.length-1);
    const tx=Math.sin(angle),ty=-Math.cos(angle);
    const offset=19+Math.abs(tx)*w/2+Math.abs(ty)*(parts.some(p=>p[1]!=='1')?20:6);
    const [lx,ly]=Array.isArray(side)?side:[x+side*offset*tx,y+side*offset*ty];
    let left=lx-w/2;
    if (ids.length!==1 || parts[0].join()!=='1,1') parts.forEach(([a,b],j)=>{
      const mx=left+sizes[j]/2;
      if (j) add(l,'text',{x:left-5,y:ly+5},',');
      if (b==='1') add(l,'text',{x:mx,y:ly+6},a);
      else {
        add(l,'text',{x:mx,y:ly-8},a);
        add(l,'path',{d:`M${left} ${ly}h${sizes[j]}`});
        add(l,'text',{x:mx,y:ly+23},b);
      }
      left+=sizes[j]+10;
    });
    return {from,ids,g,l,lx,ly,w};
  });
  const sections=[];
  const legend=document.createElement('div');legend.className='phase-key';
  if (!preview && regions[slug]) {
    const layer=add(svg,'g',{class:'regions'});
    svg.insertBefore(layer,ink);
    // Break dotted boundaries behind each data label, not through its digits.
    const gaps=add(svg,'g',{class:'region-gaps'});
    svg.insertBefore(gaps,ink);
    for (const {l,lx,ly,w} of paths) if (l.querySelector('text')) {
      const half=l.querySelector('path')?32:16;
      add(gaps,'rect',{x:lx-w/2-5,y:ly-half,width:w+10,height:2*half,rx:4});
    }
    for (const [ids,x,y,w,h,name] of regions[slug]) {
      const rect=add(layer,'rect',{x,y,width:w,height:h,rx:18});
      add(rect,'title',{},name);
      const label=document.createElement('span');
      label.textContent=name;
      label.title=ids.map(id=>nodes.get(String(id)).name).join(', ');
      label.onpointerenter=()=>rect.classList.add('inspect');
      label.onpointerleave=()=>rect.classList.remove('inspect');
      legend.append(label);
      sections.push({ids:ids.map(String),rect,label});
    }
  }
  // Knock out the lines behind each node without stroking the characters.
  // Outlining text can paint over adjacent superscripts in fallback fonts.
  const masks=add(svg,'g',{class:'node-masks'});
  svg.insertBefore(masks,labels);
  for (const n of nodes.values()) {
    n.el=add(svg,'text',{x:n.x,y:n.y+7,class:'vertex'},n.name);
    n.mask=add(masks,'rect',{rx:4});
  }
  function measureNodes() {
    const bounds=Array.from(nodes.values(),({el,mask})=>[mask,el.getBBox()]);
    for (const [mask,b] of bounds) {
      for (const [key,value] of Object.entries({x:b.x-4,y:b.y-1,width:b.width+8,height:b.height+2}))
        mask.setAttribute(key,value);
    }
  }
  host.append(viewport);
  let current;
  const view=canvas(host,viewport,svg,frameWidth,frameHeight,preview,nodes.size<=6 || !chain,
    ()=>current && {x:current.x+pad,y:current.y+pad});
  if (sections.length) host.append(legend);
  host.chart={resize(){view.resize();measureNodes();}};
  document.fonts.ready.then(measureNodes);
  return (state,next)=>{
    const decision=chain?(next<0?nodes.size:next+1):1;
    const id=guest?String(decision):networkState(slug,state);
    current=nodes.get(id);
    for (const {ids,rect,label} of sections) {
      rect.classList.toggle('current',ids.includes(id));
      label.classList.toggle('current',ids.includes(id));
    }
    for (const n of nodes.values()) n.el.classList.toggle('taking',n===current);
    for (const {from,ids,g,l} of paths) {
      const active=from===id && ids.includes(next+1);
      if (chain && active) ink.append(g);
      g.classList.toggle('missed',chain && !ids.length && (next<0 || Number(from)<=next));
      g.classList.toggle('taking',active);l.classList.toggle('taking',active);
    }
    measureNodes();
    view.focus();
  };
}
if (typeof module!=='undefined') module.exports={layout,networkState,regions};
