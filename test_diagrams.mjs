// Optional browser regression test: CHROMIUM=/path/to/chromium node test_diagrams.mjs
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync,mkdtempSync,readFileSync,rmSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

// Runs in Chromium. SVG geometry is in viewBox units, not screen pixels.
function inspect(programs) {
  const host=document.querySelector('.flow');
  let count=0;
  function check(name) {
    const fail=message=>{throw Error(`${name}: ${message}`);};
    const svg=host.querySelector('svg');
    host.querySelector('[aria-label="Fit whole program"]').click();
    const frame=svg.viewBox.baseVal;
    const boxes=[];
    for (const el of svg.querySelectorAll('text')) {
      const b=el.getBBox();
      if (!b.width || !b.height) fail(`missing ${el.textContent}`);
      const gap=Math.min(b.x-frame.x,b.y-frame.y,frame.x+frame.width-b.x-b.width,frame.y+frame.height-b.y-b.height);
      if (gap<3) fail(`${el.textContent} at viewBox edge`);
      for (const a of boxes) {
        if (Math.max(a.x-b.x-b.width,b.x-a.x-a.width,a.y-b.y-b.height,b.y-a.y-a.height)<-0.5)
          fail(`overlap: ${a.name} / ${el.textContent}`);
      }
      boxes.push({x:b.x,y:b.y,width:b.width,height:b.height,name:el.textContent,vertex:el.classList.contains('vertex')});
    }
    // In particular, a line cannot cut through an unrelated control node.
    for (const path of svg.querySelectorAll('.network > g:first-child path:not(.under)')) {
      const length=path.getTotalLength();
      const matrix=svg.getScreenCTM().inverse().multiply(path.getScreenCTM());
      const point=t=>path.getPointAtLength(t).matrixTransform(matrix);
      const inside=(p,b)=>p.x>=b.x && p.x<=b.x+b.width && p.y>=b.y && p.y<=b.y+b.height;
      const ends=[point(0),point(length)];
      const labels=boxes.filter(b=>!b.vertex || !ends.some(p=>inside(p,b)));
      for (let i=0;i<length;i++) {
        const p=point(i);
        for (const b of labels) if (inside(p,b)) fail(`arrow overlaps ${b.name}`);
      }
    }
    const viewport=svg.parentElement;
    const rect=svg.getBoundingClientRect();
    const clientX=Math.round(rect.left+rect.width/3),clientY=Math.round(rect.top+rect.height/3);
    const pointer=()=>new DOMPoint(clientX,clientY).matrixTransform(svg.getScreenCTM().inverse());
    const initial=pointer(), width=frame.width;
    viewport.dispatchEvent(new WheelEvent('wheel',{clientX,clientY,deltaY:-120}));
    const zoomed=pointer();
    if (frame.width>=width || Math.hypot(initial.x-zoomed.x,initial.y-zoomed.y)>.05)
      fail('wheel zoom lost its anchor');
    viewport.dispatchEvent(new KeyboardEvent('keydown',{key:'ArrowRight'}));
    if (pointer().x<=zoomed.x) fail('pan');
    viewport.dispatchEvent(new KeyboardEvent('keydown',{key:'0'}));
    if (frame.width!==width) fail('fit');
    count++;
  }
  for (const [slug,fs] of Object.entries(programs)) {
    const pairs=fs.map(f=>f.split('/').map(BigInt));
    host.replaceChildren();
    network(host,slug,pairs);
    // Check a worst case: all the variable-weight labels bold at once.
    host.querySelectorAll('g, .vertex').forEach(el=>el.classList.add('taking'));
    check(slug);
    for (const id of layout(slug,pairs).nodes.keys()) {
      if (slug==='guest') break;
      const state=slug==='interpreter'?{x:[BigInt(id),0n,8n-BigInt(id),0n]}:
        {n:slug!=='pigame'?BigInt(id):id==='off'?1n:id==='tag'?89n:5n**BigInt(id)*13n**(6n-BigInt(id))};
      drawChoices(host,slug,pairs,state,-1);
      host.querySelectorAll('.choice').forEach(el=>el.classList.add('taking'));
      check(`${slug} control ${id}`);
    }
    host.chart=null;
    drawFlow(host,fs,0);
    check(`${slug} priority`);
  }
  for (const n of [0,1,2,3,4,32]) {
    host.replaceChildren();
    const update=network(host,'guest',Array(n).fill([3n,2n]));
    update(null,n-1);
    check(`guest length ${n}`);
  }
  const long=2n*3n*5n*7n*11n*13n*17n*19n*23n*29n*31n*37n*41n*43n;
  for (const n of [3,4]) {
    host.replaceChildren();
    network(host,'guest',Array(n).fill([long,long+1n]))(null,0);
    check(`wide guest length ${n}`);
  }
  return count;
}

const programs={};
const index=readFileSync('docs/index.html','utf8');
for (const [,slug] of index.matchAll(/class="card [^" ]+" href="([a-z]+)\.html"/g)) {
  const article=readFileSync(`docs/${slug}.html`,'utf8');
  programs[slug]=Array.from(article.matchAll(/<li><code>(\d+\/\d+)<\/code><\/li>/g),m=>m[1]);
  const card=index.split(`href="${slug}.html">`)[1].split('</a>')[0];
  assert(card.includes(`data-slug="${slug}"`));
  assert(card.includes(`data-fractions="${programs[slug].join(' ')}"`));
}
assert(Object.keys(programs).length>=7);
assert.equal(Object.keys(programs)[0],'interpreter');
mkdirSync('.auto',{recursive:true});
const dir=mkdtempSync('.auto/diagrams-');
try {
  const file=`${dir}/test.html`;
  const html=`<!doctype html><meta charset="utf-8"><link rel="stylesheet" href="../../docs/style.css">
    <div class="flow"></div><pre id="result"></pre>
    <script src="../../docs/flow.js"></script><script src="../../docs/control.js"></script>
    <script src="../../docs/network.js"></script><script>
    const result=document.getElementById('result');
    try { result.textContent='PASS '+(${inspect})(${JSON.stringify(programs)}); }
    catch (error) { result.textContent=error.stack; }
    document.querySelector('.flow').remove();</script>`;
  writeFileSync(file,html);
  const run=spawnSync(process.env.CHROMIUM||'chromium',['--headless','--force-prefers-reduced-motion','--disable-gpu','--no-first-run',
    `--user-data-dir=${pathToFileURL(dir).pathname}/profile`,'--dump-dom',pathToFileURL(file).href],{encoding:'utf8',timeout:30000});
  if (run.error) throw run.error;
  assert.equal(run.status,0,run.stderr);
  const message=run.stdout.match(/<pre id="result">([\s\S]*?)<\/pre>/)?.[1];
  assert.match(message,/^PASS \d+$/,message);
  console.log(message,'diagram layouts');
} finally {rmSync(dir,{recursive:true,force:true});}
