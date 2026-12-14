'use strict';

// Deterministic runs have only one future: seeking never discards it. Store
// sparse checkpoints, not a copy of every potentially enormous integer.
class RunTrace {
  constructor(seed,tick) {
    this.tick=tick;
    this.points=[];
    this.save(seed);
  }
  get end() { return this.points.at(-1).state.steps; }
  save(state,cycle) {
    const points=this.points;
    if (points.length && state.steps<this.end) {
      if (!cycle || state.steps+cycle.period*cycle.count<=this.end) return;
      // A repeated scan can accelerate across the previous frontier.
      while (this.end>state.steps) points.pop();
    }
    if (points.length && state.steps===this.end) {
      if (!cycle) return;
      points.pop();
    }
    points.push({state:structuredClone(state),cycle});
  }
  checkpoint(step) {
    if (step<0n || step>this.end) throw RangeError('Outside recorded run');
    let lo=0,hi=this.points.length;
    while (lo+1<hi) {
      const mid=Math.floor((lo+hi)/2);
      if (this.points[mid].state.steps<=step) lo=mid; else hi=mid;
    }
    return this.points[lo];
  }
  at(step) {
    const {state,cycle}=this.checkpoint(step);
    const s=structuredClone(state);
    if (cycle) {
      const k=(step-s.steps)/cycle.period;
      s.x=s.x.map((v,i)=>v+k*cycle.delta[i]);
      s.steps+=k*cycle.period;
    }
    while (s.steps<step) this.tick(s);
    return s;
  }
}

// Compile the smooth gallery fractions to signed prime exponents. Only the
// running counters need to fit in memory, even when the integer has millions
// of digits. Subtracting common powers also handles unreduced fractions.
function counterProgram(pairs) {
  const factors=n=>{
    const powers=new Map();
    for (let p=2n;p*p<=n;p++) {
      while (n%p===0n) {powers.set(p,(powers.get(p)||0)+1);n/=p;}
    }
    if (n>1n) powers.set(n,1);
    return powers;
  };
  const basis=[...new Set(pairs.flat().flatMap(n=>[...factors(n).keys()]))].sort((a,b)=>Number(a-b));
  const vector=n=>{
    const f=factors(n);
    return basis.map(p=>f.get(p)||0);
  };
  const rules=pairs.map(([a,b])=>{
    const num=vector(a),den=vector(b);
    return num.map((v,i)=>v-den[i]);
  });
  function select(s) {
    for (let i=0;i<rules.length;i++) {
      let j=0;
      while (j<basis.length && s.x[j]+rules[i][j]>=0) j++;
      if (j===basis.length) return i;
    }
    return -1;
  }
  function tick(s,i=select(s)) {
    for (let j=0;j<basis.length;j++) s.x[j]+=rules[i][j];
    s.steps++;
  }
  return {basis,select,tick,seed:n=>({x:vector(n),steps:0n})};
}

const machineLabels=['2','3','7','5','P · 19','T · 11','C · 17','X · 13','Y · 29','B · 23','D · 37','R · 31'];
function machineTick(s) { advance(s,'single'); }
function timeline(host,seek) {
  host.classList.add('timeline');
  host.innerHTML=`<div class="time-head"><strong>Register history</strong><button type="button" class="end">Latest</button></div>
    <input type="range" min="0" value="0" aria-label="Step in recorded run">
    <form class="seek"><label>Step <input inputmode="numeric" pattern="[0-9]+" required></label><span></span><button>Go</button></form>
    <div class="time-head"><span class="extent"></span><select aria-label="Chart time scale"><option>Whole run</option><option>Nearby steps</option></select></div>
    <div class="cycle-note"></div><div class="tracks"></div><small>Prime exponents, each scaled independently. Select a point on a line to seek. The vertical line marks the current step.</small>
    <details hidden><summary>Full step and register values</summary><div></div></details>`;
  const find=q=>host.querySelector(q),slider=find('[type=range]'),input=find('.seek input'),mode=find('select');
  const tracks=find('.tracks');
  let end=0n,first,last,redraw;
  find('.end').onclick=()=>seek(end);
  slider.oninput=()=>seek((end*BigInt(slider.value)+BigInt(slider.max)/2n)/BigInt(slider.max));
  input.oninput=()=>input.setCustomValidity('');
  find('form').onsubmit=e=>{
    e.preventDefault();const t=BigInt(input.value);
    if (t<=end) seek(t);
    else {input.setCustomValidity('Run further first.');input.reportValidity();}
  };
  mode.onchange=()=>redraw();
  tracks.onclick=e=>{
    const svg=e.target.closest('svg'); if (!svg) return;
    const b=svg.getBoundingClientRect();
    const fraction=Math.round(1000000*Math.min(1,Math.max(0,(e.clientX-b.x)/b.width)));
    seek(first+((last-first)*BigInt(fraction)+500000n)/1000000n);
  };
  const short=n=>{
    const text=String(n);
    return text.length>9?`${text.slice(0,3)}…${text.slice(-3)}`:text;
  };
  let cache;
  return function show(run,s,labels,values=state=>state.x) {
    redraw=()=>show(run,s,labels,values);
    end=run.end;
    const pos=s.steps;
    slider.disabled=!end;
    slider.max=String(end>1000000n?1000000n:end||1n);
    slider.value=String((pos*BigInt(slider.max)+end/2n)/(end||1n));
    slider.setAttribute('aria-valuetext',`Step ${pos} of ${end}`);
    input.value=String(pos);input.setCustomValidity('');
    find('.seek span').textContent=`of ${short(end)}`;
    find('.end').disabled=pos===end;
    first=mode.selectedIndex && pos>64n?pos-64n:0n;
    last=mode.selectedIndex && end>first+128n?first+128n:end;
    if (mode.selectedIndex && last>=128n) first=last-128n;
    const span=last-first;
    const count=span>128n?128:Number(span);
    find('.extent').textContent=`${short(first)} – ${short(last)}${span>128n?' · sampled':''}`;
    const cursor=Number((pos-first)*10000n/(span||1n))/100;
    const {state,cycle}=run.checkpoint(pos);
    find('.cycle-note').textContent=cycle?
      `Repeated block · ${cycle.period} steps per pass · pass ${short((pos-state.steps)/cycle.period+1n)} of ${short(cycle.count)}`:'';
    if (cache?.run!==run || cache.first!==first || cache.last!==last) {
      cache={run,first,last};
      const samples=Array.from({length:count+1},(_,j)=>values(run.at(first+BigInt(j)*span/BigInt(count||1))));
      tracks.replaceChildren();
      labels.forEach((label,i)=>{
        const row=document.createElement('div');
        const series=samples.map(x=>BigInt(x[i]));
        const peak=series.reduce((a,b)=>a>b?a:b,1n);
        const y=v=>31-Number(v*2800n/peak)/100;
        const line=series.map((v,j)=>`${100*j/(count||1)},${y(v)}`).join(' ');
        row.innerHTML=`<span></span><svg viewBox="0 0 100 34" preserveAspectRatio="none" aria-hidden="true"><polyline points="${line}"/><line y1="0" y2="34"/></svg><output></output>`;
        row.firstChild.textContent=label;
        tracks.append(row);
      });
    }
    const v=values(s);
    const details=find('details');
    details.hidden=end<1000000000n && v.every(n=>n<1000000);
    if (!details.hidden) details.lastChild.textContent=`Step ${pos} of ${end}\n`+labels.map((name,i)=>`${name}: ${v[i]}`).join('\n');
    Array.from(tracks.children).forEach((row,i)=>{
      const line=row.querySelector('line');
      line.setAttribute('x1',cursor);line.setAttribute('x2',cursor);
      const val=String(v[i]);
      row.lastChild.textContent=val.length>6?`${val.slice(0,2)}…${val.slice(-2)}`:val;
      row.lastChild.title=val;
    });
  };
}
if (typeof module!=='undefined') module.exports={RunTrace,counterProgram};
