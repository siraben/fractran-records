// Build the gallery's fixed examples from the published listings. A step is
// one successful multiplication, including every control restoration.
const assert=require('node:assert/strict');
const {parseProgram,boot,advance,choose}=require('./docs/machine.js');
const {counterProgram}=require('./docs/timeline.js');
const range=n=>Array.from({length:n},(_,i)=>i);
const tables={};
function machine(slug) {
  const data=require(`./programs/${slug}/program.json`);
  return counterProgram(data.fractions.map(f=>f.split('/').map(BigInt)));
}
function until(m,s,stop) {
  do {
    const i=m.select(s);
    if (i<0) break;
    m.tick(s,i);
    assert(s.steps<2000000n,'unexpected step count');
  } while (!stop?.(s.x));
  return s.steps;
}
for (const slug of ['primegame','fibonacci']) {
  const m=machine(slug), prime=slug==='primegame';
  const s=m.seed(prime?10n:3n);
  const i=m.basis.indexOf(2n),j=m.basis.indexOf(prime?5n:3n);
  tables[slug]=range(10).map(k=>{
    const steps=until(m,s,x=>x.every((v,p)=>p===i || p===j || !v) && (!prime || (x[i]>0 && x[i]===x[j])));
    return [k+1,prime?s.x[i]:`(${s.x[i]}, ${s.x[j]})`,steps];
  });
}
for (const slug of ['gcd','hamming']) {
  const m=machine(slug), gcd=slug==='gcd';
  const examples=gcd?[[0,0],[0,8],[6,4],[12,12],[35,14],[55,34],[100,1],[233,144]]:
    [0,1,2,7,8,13,64,255,1024].map(n=>[n,0]);
  tables[slug]=examples.map(([a,b])=>{
    const s=m.seed(2n**BigInt(a)*3n**BigInt(b));
    const steps=until(m,s);
    return [gcd?`(${a}, ${b})`:a,s.x[m.basis.indexOf(gcd?5n:13n)],steps];
  });
}
tables.interpreter=[1,2,3,4,5,6,8,10,16].map(n=>{
  const s=boot(parseProgram('3/2, 1/5',String(n)));
  let v=n;
  while (v%2===0 || v%5===0) v=v%2===0?v*3/2:v/5;
  for (let j=0;choose(s.x)>=0;j++) {
    assert(j<100);advance(s,'scan');
  }
  return [n,v,s.steps];
});
const root=machine('rootgame');
tables.rootgame=range(9).map(n=>{
  let M=2n, scaling=0n;
  for (let j=0;j<n;j++) {scaling+=24n*M+4n;M*=100n;}
  let k=M;
  while (k*k>M) k=(k+M/k)/2n;
  const steps=scaling+1n+4n*M+2n*k+k/10n;
  const seed=173n<<BigInt(n);
  if (n<=2) assert.equal(until(root,root.seed(seed)),steps);
  return [n,seed,steps];
});
const pi=machine('pigame');
tables.pigame=range(6).map(n=>{
  const seed=1n<<BigInt(n);
  if (!n) return [0,seed,until(pi,pi.seed(seed),x=>x.slice(1).every(v=>!v))];
  // N >= (E/2)^(E/2); round the exponent of the lower bound DOWN.
  const H=(10n**BigInt(n+1)-10n)/9n;
  const half=(14n*4n**H-2n)/6n;
  const exponent=String(3n*(2n*H+1n)*half/10n);
  const lower=exponent.length<=9?exponent:`${exponent[0]}.${exponent.slice(1,3)}\\cdot 10^{${exponent.length-1}}`;
  return [n,seed,`\\(>10^{${lower}}\\)`];
});
console.log(JSON.stringify(tables,(_,v)=>typeof v==='bigint'?v.toLocaleString('en-US'):v));
