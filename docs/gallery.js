'use strict';
if (window.renderMathInElement) {
  renderMathInElement(document.body, {delimiters:[
    {left:'\\[',right:'\\]',display:true}, {left:'\\(',right:'\\)',display:false}
  ], throwOnError:false, trust:false});
}
const adder=document.getElementById('adder');
if (adder) network(adder,'guest',[[2n,3n]],true)(null,0);
for (const preview of document.querySelectorAll('.card-preview')) {
  const {slug,seed,fractions}=preview.dataset;
  const pairs=fractions.split(' ').map(f=>f.split('/').map(BigInt));
  const self=slug==='interpreter';
  const state=self?boot(parseProgram('3/2, 1/5','5')):{n:BigInt(seed)};
  const next=self?choose(state.x):pairs.findIndex(([a,b])=>state.n*a%b===0n);
  network(preview,slug,pairs,true)(state,next);
}
const entry=document.querySelector('main.entry');
if (entry) setup(entry);

function setup(root) {
  const get=id=>document.getElementById(id);
  const list=Array.from(root.querySelectorAll('.decimal code'));
  const factored=Array.from(root.querySelectorAll('.factored li'));
  const fs=list.map(el=>el.textContent);
  const pairs=fs.map(f=>f.split('/').map(BigInt));
  const slug=root.dataset.slug,self=slug==='interpreter';
  const program=self?null:counterProgram(pairs);
  const basis=self?primes.map(BigInt):program.basis;
  const labels=self?machineLabels:basis.map(String);
  const select=self?s=>choose(s.x):program.select;
  const indexes=basis.map(Number);
  const two=indexes.indexOf(2),three=indexes.indexOf(3),five=indexes.indexOf(5);
  const other=indexes.map((_,i)=>i).filter(i=>i!==two && i!==(slug==='primegame'?five:slug==='fibonacci'?three:-1));
  const watch=slug==='primegame'?{zero:other,equal:[two,five]}:
    ['pigame','fibonacci'].includes(slug)?{zero:other}:null;
  // Only recognize outputs from the integer actually reached. The step
  // counter excludes seeds when the specification calls for a later power.
  function observe(s) {
    if (self) return scanReady(s.x)?`Full scan · guest input ${s.x[7]}`:'';
    const v=s.x;
    switch (slug) {
      case 'primegame': return s.steps && v[two] && v[two]===v[five] && other.every(i=>!v[i])?`Prime exponent: ${v[two]}`:'';
      case 'pigame': return s.steps && other.every(i=>!v[i])?`Digit of π: ${v[two]}`:'';
      case 'fibonacci': return other.every(i=>!v[i])?`Fibonacci pair: (${v[two]}, ${v[three]})`:'';
      case 'gcd': return select(s)<0?`Greatest common divisor: ${v[five]}`:'';
      case 'rootgame': return select(s)<0?`Digit of √2: ${v[two]}`:'';
      case 'hamming': return select(s)<0?`Hamming weight: ${v[indexes.indexOf(13)]}`:'';
      default: return '';
    }
  }
  get('markers').textContent=controls[root.dataset.slug].join(', ');
  const updateMap=network(get('network'),root.dataset.slug,pairs);
  const views={map:'map-view',whole:'whole-view',choices:'node-view'};
  for (const id of Object.keys(views)) get(id).onclick=()=>{
    for (const [button,pane] of Object.entries(views)) {
      get(pane).hidden=button!==id;
      get(button).setAttribute('aria-pressed',String(button===id));
    }
    render();
  };
  let state,run,job;
  const show=timeline(get('timeline'),seek);
  function cancel() {
    job?.cancel?.();job=null;
  }
  function seek(t) {
    cancel();
    if (!self) get('work').textContent='';
    state=run.at(t);
    render();
  }
  function describe(x) {
    const factors=basis.flatMap((p,j)=>x[j]?[registerPower(p,x[j])]:[]).join('·') || '1';
    const bits=x.reduce((sum,v,j)=>sum+Number(v)*Math.log2(indexes[j]),0);
    const decimal=bits<4096?String(basis.reduce((n,p,j)=>n*p**BigInt(x[j]),1n)):'';
    return {factors,decimal};
  }
  function render(note='') {
    const i=select(state);
    // Diagram dispatch depends only on control primes, not the huge data product.
    const diagramState=self?state:{n:basis.reduce((n,p,j)=>controls[slug].includes(p)?n*p**BigInt(state.x[j]):n,1n)};
    if (!get('map-view').hidden) updateMap(diagramState,i);
    if (!get('node-view').hidden) drawChoices(get('control'),slug,pairs,diagramState,i);
    if (!get('whole-view').hidden) drawFlow(get('diagram'),fs,i);
    list.forEach((el,j)=>el.parentNode.classList.toggle('active',i===j));
    factored.forEach((el,j)=>el.classList.toggle('active',i===j));
    get('position').textContent=`Step ${shortCount(state.steps)} ${note?'· '+note:''}`;
    const value=get('value');
    value.replaceChildren();
    if (self) {
      state.x.forEach((k,j)=>{
        if (k===0n) return;
        if (value.childNodes.length) value.append(' · ');
        value.append(String(primes[j]));
        if (k!==1n) {
          const sup=document.createElement('sup'); sup.textContent=shortCount(k); value.append(sup);
        }
      });
    } else {
      const {factors,decimal}=describe(state.x);
      get('factors').textContent=factors===decimal?'':factors;
      value.textContent=decimal;
    }
    get('observation').textContent=observe(state);
    get('operation').textContent=i<0?'Halted. No integral product.':`Next: #${i+1} · multiply by ${fractionText(pairs[i])}`;
    get('back').disabled=!state.steps;
    get('restart').disabled=!state.steps;
    get('pause').disabled=!job;
    if (!self) get('accelerate').disabled=!!job;
    for (const id of ['step','batch','digit','scan','observe']) if (get(id)) get(id).disabled=i<0 || !!job;
    show(run,state,labels);
  }
  function move(kind) {
    const token=job={};
    if (!self) get('work').textContent='';
    if (kind==='observe' && get('accelerate').checked) {
      return runGuarded(token,program,state,run,watch,(reason,stats)=>{
        if (token!==job) return;
        if (reason) job=null;
        get('work').textContent=workSummary(stats);
        render(reason || 'Running…');
      });
    }
    // For Next output, chunk boundaries yield to the browser, never end a run.
    let left=kind==='step'?1:kind==='batch'?100:self?100000:Infinity;
    function chunk() {
      if (token!==job) return;
      let note='';
      if (self) {
        const n=Math.min(2048,left);
        note=advance(state,kind==='step'?'single':kind,(s,c)=>run.save(s,c),n);
        left=note.startsWith('Paused')?left-n:0;
      } else {
        for (let k=0;k<100000 && left;k++) {
          const i=select(state);
          if (i<0) {left=0;break;}
          program.tick(state,i);left--;
          if (state.steps%512n===0n) run.save(state);
          if (kind==='observe' && observe(state)) {left=0;break;}
        }
      }
      run.save(state);
      if (!left) job=null;
      render(left?'Running…':note);
      if (left) setTimeout(chunk,0);
    }
    chunk();
  }
  for (const id of ['step','batch','digit','scan','observe']) if (get(id)) get(id).onclick=()=>move(id);
  function load(event) {
    event?.preventDefault();
    const num=id=>BigInt(get(id).valueAsNumber);
    const seed=get('seed');
    let initial;
    if (self) {
      try { initial=boot(parseProgram(get('program').value,get('input').value)); }
      catch (e) {get('query-error').textContent=e.message;return;}
      if (event) seed.textContent=basis.flatMap((p,j)=>initial.x[j]?[powerText(p,initial.x[j])]:[]).join('·') || '1';
    } else {
      let powers;
      switch (slug) {
        case 'rootgame': powers={173:1,2:num('index')};break;
        case 'pigame': powers={89:Number(get('tagged').checked),2:num('index')};break;
        case 'primegame': powers=get('start-kind').selectedIndex?{5:num('candidate')-1n}:{2:1,5:1};break;
        case 'hamming': powers={2:num('n')};break;
        default: powers={2:num('a'),3:num('b')};
      }
      initial={x:basis.map(p=>BigInt(powers[p]||0)),steps:0n};
      if (event) {
        const {factors,decimal}=describe(initial.x);
        seed.textContent=!decimal || factors===decimal?factors:`${factors} = ${decimal}`;
        seed.dataset.integer=decimal;
      }
    }
    get('query-error').textContent='';
    run=new RunTrace(initial,self?machineTick:program.tick);
    seek(0n);
  }
  if (get('candidate')) get('candidate').oninput=()=>get('start-kind').selectedIndex=1;
  get('query').onsubmit=load;
  if (get('index')) get('query').onchange=()=>{
    if (get('query').checkValidity()) get('query').requestSubmit();
  };
  get('pause').onclick=()=>{cancel();render('Paused');};
  get('back').onclick=()=>seek(state.steps-1n);
  get('restart').onclick=()=>seek(0n);
  load();
}
