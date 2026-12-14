// Run the 22 actual fractions to the next power from 8. No digit formula,
// product recurrence or assumed stopping time is passed to the simulator.
const assert=require('node:assert/strict');
const {execFileSync}=require('node:child_process');
const {counterProgram}=require('../../../docs/timeline.js');
const {guardedRunner}=require('../../../docs/accelerate.js');
const python=code=>execFileSync('python3',['-B','-c','from pigame import *\n'+code],{cwd:__dirname,encoding:'utf8'}).trim();
const pairs=python('for a,b in listing(22): print(f"{a}/{b}")').split('\n').map(f=>f.split('/').map(BigInt));
const m=counterProgram(pairs);
const watch={zero:m.basis.flatMap((p,j)=>p===2n?[]:[j])};
for (const tag of [1n,89n]) {
  const s=m.seed(tag*8n);
  let reason;
  for (let i=0;i<8;i++) {
    const engine=guardedRunner(m.rules,s,watch);
    reason=engine.chunk(500000,()=>{});
    if (!reason.startsWith('Paused')) break;
  }
  assert.equal(reason,'Output');
  assert.deepEqual(s.x,m.seed(2n).x);
  const expected=BigInt(python('e,c=setup(3,22)\nprint(hex(c+products(3,e,22)[2]))'));
  assert.equal(s.steps,expected-(tag===89n?1n:0n));
  console.log(`Seed ${tag*8n}: first subsequent power 2; ${String(s.steps).length} decimal digits in the exact step count; recurrence agrees`);
}
