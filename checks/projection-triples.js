// Delete four points in a non-reducible triple family on 13 points.
// Run with node. All sets are nine-bit masks.
"use strict";

function generate9(nq,n=9) {
 const N=1<<n,all=Array.from({length:N},(_,i)=>i),vs=all.filter(i=>i&&!(i&(i-1))),bits=all.map(t=>vs.filter(i=>i&t)),pop=bits.map(b=>b.length),rows=all.filter(t=>pop[t]==3);
 let families=[[]],H=[];
 function canonical(rows){
   // Lexicographically smallest sorted incidence rows, over all row orders.
   let best=Array(rows.length).fill(N);
   function go(R,columns,key=[]){
    if(!R.length){
      if(key.join()==best.join())return;
      best=key;return
    }
    let opts=[],least=N;
    for(let edge of R){
      let t=0,j=0;
      for(let Q of columns){
       t+=((1<<pop[Q&edge])-1)<<j;
       j+=pop[Q];
      }
      if(t<least)least=t,opts=[edge];
      else if(t==least)opts.push(edge)
    }
    let c=0;
    for(let j=0;j<key.length&&!c;j++)c=key[j]-best[j];
    if(!c)c=least-best[key.length];
    if(c>0)return;
    for(let edge of opts){
     let next=[];
     for(let q of columns){if(q&edge)next.push(q&edge);if(q&~edge)next.push(q&~edge)}
     go(R.filter(r=>r!=edge),next,key.concat(least));
    }
   }
   go(rows,[N-1]);return best;
 }
 for(let a=1;a<=nq;a++){
   let M=new Map();
   for(let K of families){
    let u=K.reduce((x,t)=>x|t,0);
    for(let t of rows){
      if(K.includes(t))continue;
      let e=t&~u;if(e&&e!=((1<<pop[e])-1)<<(pop[u]))continue;
      let F=canonical(K.concat(t));
      M.set(F.join(),F)
    }
   }
   families=[...M.values()];console.log('size',a,'representatives',families.length);H.push(families);
 }
 return H
}

function density(K,p){
 const V=Array.from({length:9},(_,i)=>1<<i);
 const data=V.map(v=>{
  const rows=K.filter(x=>x&v).map(x=>x^v),j=rows.length;
  const deg=V.map(u=>rows.filter(t=>t&u).length),nz=deg.filter(x=>x).length,mx=Math.max(...deg),poss=[];
  for(let d=nz;d<=Math.min(3+j,8);d++){
   if(d>=4&&j<=1)continue;
   if(p<=12&&d>=4&&j<=2)continue;
   if(p<=13&&d>=5&&j<=2)continue;
   if(p<=12&&d==6&&j<=4)continue;
   if(p==11&&j<=3){
    if(j==0&&d==2)continue;
    if(j==2&&!(d==3&&mx==2))continue;
    if(j==3&&!(d<=5&&(mx==3||nz==3)))continue;
   }
   poss.push(d);
  }
  return {v,j,rows,nz,mx,poss}
 });
 if(data.some(t=>!t.poss.length||t.j==K.length))return [];
 data.sort((a,b)=>a.poss.length-b.poss.length);
 const upper=[...data.map(t=>t.poss.at(-1)),0];for(let i=8;i>=0;i--)upper[i]+=upper[i+1];
 let out=[];
 function go(k=0,ds=[],tot=0,m=0,n=0){
  if(tot+upper[k]<4*p-10+2*(Math.max(m-4,0)+Math.max(n-6,0)))return;
  if(k<9){
   for(let d of data[k].poss)go(k+1,ds.concat(d),tot+d,Math.max(d,m),Math.max(n,Math.min(m,d)));
   return
  }
  if(tot%2)return;
  const sort=ds.slice().sort((x,y)=>y-x);
  for(let i=1;i<=9;i++)if(2*sort.slice(0,i).reduce((x,y)=>x+y)>tot+i*(i-1))return;
  out.push(data.map((t,i)=>[t.j,ds[i]]).sort().join("/"));
 }
 go();return [...new Set(out)];
}

const families=generate9(6);
const observed=[];
for(const group of families)for(let p=11;p<=14;p++)for(const K of group){
 const rows=density(K,p);
 if(rows.length)observed.push({p,K,rows:rows.sort()});
}
const expected=[{p:11,K:[7,11,13,22,26,28],rows:[
 "0,3/0,3/0,3/0,3/3,4/3,5/4,5/4,5/4,5",
 "0,3/0,3/0,3/0,3/3,4/3,5/4,7/4,7/4,7",
 "0,3/0,3/0,3/0,3/3,5/3,5/4,4/4,5/4,5"
]}];
if(JSON.stringify(expected)!==JSON.stringify(observed))throw Error(JSON.stringify(observed));
console.log(JSON.stringify(observed));
