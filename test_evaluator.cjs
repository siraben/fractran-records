// Run with `node test_evaluator.cjs`. No dependencies.
const assert = require('node:assert/strict');
const {parseProgram,boot,choose,advance,readerReady,scanReady} = require('./docs/machine.js');

assert.throws(()=>parseProgram('1/0','5'));
assert.throws(()=>parseProgram('2/1','0'));
const example=parseProgram('3/2, 1/5','5');
assert.equal(example.f,294912n);
assert.equal(example.d,10n);
assert.equal(parseProgram('2/4, 1/6','1').d,12n);
assert.throws(()=>parseProgram('1/4093, 1/7','1'),/tape/);
assert.throws(()=>parseProgram('99999999999999999/1','1'),/tape/);

// Compare fast-forward with individual applications, including the restorers.
for (const [program,n] of [['','5'],['1/1','1'],['1/2','8'],['2/2','3'],['3/2','2']]) {
  for (const kind of ['digit','scan']) {
    const slow=boot(parseProgram(program,n));
    const fast=structuredClone(slow);
    const boundary=kind==='digit'?readerReady:scanReady;
    for (let visit=0;visit<40;visit++) {
      // Interrupt in the middle of a restoration to test mixed stepping.
      if (visit%2===0) {
        advance(slow,'single');
        advance(fast,'single');
      }
      advance(fast,kind);
      do {
        if (choose(slow.x)<0) break;
        advance(slow,'single');
        assert.ok(slow.steps<2000000n);
      } while (!boundary(slow.x));
      assert.deepEqual(fast,slow);
      if (choose(fast.x)<0 || visit>=3 && kind==='scan') break;
    }
  }
}

// Independently compute guest steps and check the full program checkpoints.
for (const [program,n] of [['3/2, 1/5','5'],['1/2, 3/5, 1/3','45'],['1/1','7'],['2/1','5'],['1/3, 2/2','16']]) {
  const data=parseProgram(program,n);
  const state=boot(data);
  let expected=data.n;
  assert.equal(advance(state,'scan'),'Full scan');
  assert.equal(state.x[5],2n*data.f+1n);
  for (let i=0;i<10;i++) {
    assert.equal(scanReady(state.x),true);
    assert.equal(state.x[7],expected);
    const selected=data.guest.find(([a,d])=>expected*a%d===0n);
    if (!selected) {
      assert.equal(advance(state,'scan'),'Halted');
      assert.equal(choose(state.x),-1);
      assert.equal(state.x[9],expected);
      if (n==='45') assert.equal(state.steps,6512287118373782n);
      break;
    }
    expected=expected*selected[0]/selected[1];
    assert.equal(advance(state,'scan'),'Full scan');
  }
}
console.log('Interpreter step, digit and scan checks passed.');
