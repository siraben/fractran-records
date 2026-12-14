const assert=require('node:assert/strict');
const {RunTrace,counterProgram}=require('./docs/timeline.js');
const {parseProgram,boot,choose,advance}=require('./docs/machine.js');
global.factorText=String;
const {regions,layout}=require('./docs/network.js');

for (const [slug,blocks] of Object.entries(regions)) {
  const {nodes}=layout(slug);
  const covered=[];
  for (const [ids,x,y,w,h] of blocks) for (const id of ids) {
    const n=nodes.get(String(id));
    assert(n && n.x>x && n.y>y && n.x<x+w && n.y<y+h,`${slug} region ${id}`);
    covered.push(String(id));
  }
  assert.deepEqual(covered.sort(),[...nodes.keys()].sort());
  if (slug==='interpreter') continue;
  const data=require(`./programs/${slug}/program.json`);
  const pairs=data.fractions.map(f=>f.split('/').map(BigInt));
  const program=counterProgram(pairs);
  let n=BigInt(data.seed);
  const state=program.seed(n), trace=new RunTrace(state,program.tick);
  const numbers=[n];
  for (let k=0;k<3000;k++) {
    const i=pairs.findIndex(([a,b])=>n*a%b===0n);
    assert.equal(program.select(state),i,slug);
    if (i<0) break;
    n=n*pairs[i][0]/pairs[i][1];numbers.push(n);
    program.tick(state,i);
    if (state.steps%512n===0n) trace.save(state);
  }
  trace.save(state);
  for (let t=numbers.length-1;t>=0;t-=17) {
    const s=trace.at(BigInt(t));
    assert.equal(program.basis.reduce((a,p,i)=>a*p**BigInt(s.x[i]),1n),numbers[t],slug);
  }
  assert.throws(()=>trace.at(trace.end+1n),RangeError);
}

// Compare all steps inside compressed spans, including restores. Then start a
// second scan from an interior point and ensure it retains the same future.
for (const [text,input] of [['3/2, 1/5','5'],['1/1','10'],['2/3','16'],['','1']]) {
  const seed=boot(parseProgram(text,input));
  const tick=s=>advance(s,'single');
  const trace=new RunTrace(seed,tick);
  function scan(state) {
    advance(state,'scan',(s,c)=>trace.save(s,c));
    trace.save(state);
  }
  const s=structuredClone(seed);
  scan(s);scan(s);
  if (trace.end>5n) scan(trace.at(5n));
  const slow=structuredClone(seed);
  for (const {state,cycle} of trace.points) {
    if (!cycle) continue;
    const t=state.steps+cycle.period*(cycle.count-1n);
    const a=trace.at(t);
    for (let i=0n;i<cycle.period;i++) {
      assert.deepEqual(trace.at(t+i),a);
      tick(a);
    }
    assert.deepEqual(a,trace.at(t+cycle.period));
  }
  for (let i=0n;i<trace.end && i<4000n;i++) {
    assert.deepEqual(trace.at(i),slow);
    assert.notEqual(choose(slow.x),-1);tick(slow);
  }
  assert.deepEqual(trace.at(s.steps),s);
}
const huge=boot(parseProgram('100/1','1'));
const run=new RunTrace(huge,s=>advance(s,'single'));
advance(huge,'scan',(s,c)=>run.save(s,c));run.save(huge);
assert(run.end>2n**100n);
const prior=run.at(run.end-1n);advance(prior,'single');assert.deepEqual(prior,huge);
console.log('Checked diagram regions, register traces and exact seeks through accelerated cycles');
