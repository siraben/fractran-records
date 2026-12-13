// Exercise the factor-labelled control view independently of SVG layout.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {controls,controlPart,outgoing} = require('./docs/control.js');
const katex = require('./docs/vendor/katex/katex.min.js');
const {parseProgram,boot,choose,advance} = require('./docs/machine.js');
for (const [slug,ps] of Object.entries(controls)) {
  const path=`docs/${slug}.html`;
  const html=fs.readFileSync(path,'utf8');
  const pairs=[...html.matchAll(/<li><code>(\d+)\/(\d+)<\/code><\/li>/g)].map(m=>[BigInt(m[1]),BigInt(m[2])]);
  const math=[...html.matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g)];
  assert(math.length>0,slug);
  for (const m of math) {
    const tex=(m[1]||m[2]).replaceAll('&lt;','<').replaceAll('&gt;','>').replaceAll('&amp;','&');
    katex.renderToString(tex,{throwOnError:true,displayMode:!!m[2]});
  }
  const self=slug==='interpreter';
  const sample=self?boot(parseProgram('1/2','4')):null;
  let n;
  if (self) n=7n**8n*11n*17n**2n*29n**4n*37n;
  else {
    const data=JSON.parse(fs.readFileSync(`programs/${slug}/program.json`));
    n=BigInt(data.seed);
    assert.deepEqual(pairs.map(f=>f.join('/')),data.fractions);
  }
  const reached=new Set();
  for (let k=0;k<3000;k++) {
    const c=controlPart(n,ps), v=n/c;
    const choices=outgoing(pairs,c,ps);
    const selected=choices.find(row=>v%row.den===0n);
    const i=pairs.findIndex(([a,b])=>n*a%b===0n);
    assert.equal(selected?.i??-1,i,slug);
    if (self) assert.equal(choose(sample.x),i);
    if (i===-1) break;
    reached.add(i);
    const [a,b]=pairs[i];
    n=n*a/b;
    assert.equal(n,selected.dest*(v/selected.den)*selected.num);
    if (self) advance(sample,'single');
  }
  console.log(`${slug}: ${math.length} expressions and ${reached.size} rules checked in control view`);
}
