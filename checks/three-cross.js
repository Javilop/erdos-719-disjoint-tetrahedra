// Critical triple families used in the disjoint-representatives lemma.
// No libraries, no isomorphism test. All sets are unsigned masks below 2^16.
"use strict";
function requireThat(condition){
  if(!condition)throw Error("unexpected family or failed bound");
}
function size(z){let n=0;while(z){z&=z-1;n++}return n}
function subsets(V,d,L=[],start=0){
  if(d==0)L.push(start);
  else while(V){
    const i=V&-V;
    V-=i;
    subsets(V,d-1,L,start+i);
  }
  return L;
}
function allHit(S,P){return S.every(t=>t&P)}
function stillCritical(S,V){
  // Supersets can only destroy witnesses. A witness using future
  // points can be restricted to the present support, hence size 0..2.
  return S.every(t=>{
    let W=V^t;
    for(let d=0;d<=2;d++){
      if(subsets(W,d).some(P=>S.every(h=>h==t||(h&P))))return true;
    }
    return false;
  });
}
let calls=0,terminals=0,disjoint=0,triangles=0;
const report={};
function checkTerminal(S,n,V){
  terminals++;
  // The only exceptional critical type is three disjoint triples.
  if(S.length==3&&n==9){disjoint++;return}
  const B=subsets(V,3).filter(t=>allHit(S,t));
  requireThat(B.length>0);
  const D=subsets(V,2).filter(e=>B.some(t=>(t&e)==e));
  // Generate cuts once. Base cost counts every possible edge inside X,
  // between X and Z, and each uncut edge of D.
  const cuts=[];
  for(let Z=0;Z<=V;Z++){
    let c=3+3*size(Z);
    if(c>22)continue;
    for(let e of D)if(!(e&Z)||(e&Z)==e)c++;
    if(c<=22)cuts.push([Z,c]);
  }
  cuts.sort((a,b)=>a[1]-b[1]);
  report[n]??={cases:0,worst:0};
  report[n].cases++;
  // Extra edges outside D are contained in a triangle H.
  for(let H of subsets(V,3)){
    triangles++;
    let best=Infinity;
    const A=subsets(H,2).filter(e=>!D.includes(e));
    for(let [Z,c] of cuts){
      if(c>=best)break;
      for(let e of A)if(!(e&Z)||(e&Z)==e)c++;
      best=Math.min(c,best);
    }
    requireThat(best<=22);
    report[n].worst=Math.max(report[n].worst,best);
  }
}
function visit(S,n){
  calls++;
  // At most three further bits are used before the next recursive call.
  requireThat(n<=13);
  const V=(1<<n)-1;
  let p=0,score=Infinity;
  for(let e of subsets(V,2)){
    if(!allHit(S,e))continue;
    const h=S.filter(t=>size(t&e)==1).length;
    if(h<score){p=e;score=h}
  }
  if(!p){
    // No pair hits S. A witness for S minus a row, plus one point
    // from that row, hits S using at most three points.
    checkTerminal(S,n,V);
    return;
  }
  // In any completion some new triple avoids p. Its fresh points can
  // be named consecutively, since no previously chosen triple uses them.
  for(let k=0;k<=3;k++){
    const fresh=((1<<k)-1)<<n;
    for(let t of subsets(V^p,3-k)){
      const F=S.concat(t|fresh);
      if(stillCritical(F,V|fresh))visit(F,n+k);
    }
  }
}
visit([7],3);
// Regression guard against short searches or changes to the traversal.
requireThat(calls===20982 && terminals===16815 && disjoint===1 && triangles===869044);
for(const [n,cases,worst] of [[5,1,12],[6,1041,16],[7,6122,20],
                              [8,6700,22],[9,2646,21],[10,304,21]]){
  requireThat(report[n].cases===cases && report[n].worst===worst);
}
console.log(JSON.stringify({calls,terminals,disjoint,triangles,report}));
