// Seven points containing no row, for the order bound.
// Graph vertices are single bits. All arithmetic is integral.
"use strict";
function check(ok){if(!ok)throw Error("failed check")}
function intersecting(){
const W=127,U=Array.from({length:128},(_,i)=>i),vs=U.filter(i=>i&&!(i&(i-1))),bits=U.map(i=>vs.filter(v=>v&i)),cc=bits.map(x=>x.length),pairs=U.filter(i=>cc[i]==2),rows=U.filter(i=>cc[i]==3);
const id=t=>cc[t]==2?pairs.indexOf(t)+1:cc[t]==3?rows.indexOf(t)+22:undefined;
const cl=[];
const constrain=(...a)=>cl.push(a);
const wh=(c,s)=>U.filter(h=>cc[h]==c&&(h&s)==h);
for(let z of rows){
 let ii=wh(2,z);constrain(...ii.map(t=>-id(t)));
 for(let e of ii)constrain(-id(z),-id(e));
 for(let q of rows)if(z<q&&!(z&q)){
   constrain(-id(z),-id(q));
 }
 for(let e of wh(2,W^z))for(let f of wh(2,W^z^e))if(e<f){
   // At least two of these ten triples must occur if z, e and f are active.
   let a=[...bits[z|f].map(b=>id(e|b)),...bits[z|e].map(b=>id(f|b))];
   for(let j=0;j<a.length;j++)constrain(-id(z),id(e),id(f),...a.filter((_,k)=>k!=j));
 }
}
for(let e of pairs)constrain(...wh(3,W^e).map(id));
for(let v of vs)for(let f of wh(3,W^v))constrain(...bits[f].map(a=>-id(v|a)));
constrain(id(7));
let val=new Int8Array(85),semi=new Int8Array(cl.length),positive=new Int8Array(cl.length),memo=[];
const occ=Array.from({length:170},()=>[]);
for(let j=0;j<cl.length;j++){let c=cl[j];semi[j]=c.length;for(let k of c)occ[85+k].push(j)}
let logs=0,sols=0,ans=[];
// semi counts literals not falsified, positive counts true literals.
function push(k,todo){
 let u=Math.abs(k),s=Math.sign(k);
 if(val[u])return val[u]==s;
 val[u]=s;memo.push(k);
 for(let j of occ[85+k])positive[j]++;
 let ok=true;
 for(let j of occ[85-k]){
   if(--semi[j]<2&&!positive[j]){
     if(!semi[j])ok=false;
     else for(let r of cl[j])if(!val[Math.abs(r)]){todo.push(r);break}
   }
 }
 return ok;
}
function undo(n){
 while(memo.length>n){
  let k=memo.pop();val[Math.abs(k)]=0;
  for(let j of occ[85+k])positive[j]--;
  for(let j of occ[85-k])semi[j]++;
 }
}
const order=[...rows.map(id),...pairs.map(id)];
function go(todo){
 logs++;
 while(todo.length)if(!push(todo.pop(),todo))return false;
 let a=order.find(u=>!val[u]);
 if(!a){
   check(cl.every(c=>c.some(k=>val[Math.abs(k)]==Math.sign(k))));
   sols++;ans.push([rows.filter(t=>val[id(t)]==1),pairs.filter(t=>val[id(t)]==1)]);
   return;
 }
 let b=memo.length;
 go([-a]);undo(b);
 go([a]);undo(b);
 return false;
}

go(cl.filter(c=>c.length==1).flat());
let fano=0,six=0;
for(let [D,K] of ans){
 let deg=e=>D.filter(t=>(t&e)==e).length;
 if(pairs.every(e=>deg(e)==1)){check(!K.length);fano++;continue}
 let w=vs.find(v=>!deg(v));check(w);
 let V=W^w,E=wh(2,V);
 check(E.every(e=>deg(e)==2));
 // q is marked if at least one choice of f={w,v} is active,
 // Z=V-q-v is in D, and v lies outside q.
 let marked=E.filter(q=>bits[V^q].some(v=>!K.includes(v|w)&&D.includes(V^q^v)));
 let linked=[D[0]];
 for(let i=0;i<linked.length;i++)
   for(let q of marked)if((linked[i]&q)==q)
     for(let t of D)if((t&q)==q&&!linked.includes(t))linked.push(t);
 check(linked.length==D.length&&D.length>1);
 check(bits[V].some(v=>!K.includes(v|w)&&E.every(q=>!(v&q)||marked.includes(q))
   &&D.some(z=>!(z&v)&&marked.includes(V^v^z))));
 six++;
}
return {logs,sols,fano,six};
}

const counts={intersecting:intersecting()};
// Regression guard against short searches or changes to the traversal.
const {logs,sols,fano,six}=counts.intersecting;
check(logs===5353 && sols===534 && fano===6 && six===528);

console.log(JSON.stringify(counts));
