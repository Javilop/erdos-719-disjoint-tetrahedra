#!/usr/bin/env python3
# Six-centre obstruction on fourteen points. Write one proof obligation.
import itertools,sys
C=itertools.combinations
Y=tuple(1<<j for j in range(8))
ALL=sum(Y)
def subsets(S,k): return tuple(sum(t) for t in C((v for v in Y if v&S),k))
pairs=subsets(ALL,2)
rows=subsets(ALL,3)
fives=subsets(ALL,5)
def bits(w):return [v for v in Y if v&w]
class CNF:
 def __init__(self): self.ids={};self.c=[]
 def var(self,k,*args):
  t=(k,*args)
  if t not in self.ids:self.ids[t]=len(self.ids)+1
  return self.ids[t]
 def add(self,*a):
  assert all(t and type(t)==int for t in a)
  self.c.append(a)
 def write(self,path):
  with open(path,'w') as f:
   print("p cnf",len(self.ids),len(self.c),file=f)
   for c in self.c:print(*c,0,file=f)
def build(case):
 assert 1<=case<=6
 maxI=case if case<=4 else 0
 pivot=0 if case<=4 else case-4
 f=CNF();p=f.var;add=f.add
 E={t:p('E',t) for t in rows}
 I={e:p('I',e) for e in pairs}
 P={e:p('P',e) for e in pairs}
 L={t:p('L',t) for t in rows}
 H={t:p('H',t) for t in rows}
 for c in fives:add(*(E[t] for t in subsets(c,3)))
 # Threshold r is indexed by r-1. Contexts are disjoint by mask and offset.
 def thresh(V,cap,context):
  prev=[]
  for j,x in enumerate(V):
   new=[]
   for r in range(min(j+1,cap)):
    t=p("ge",context,j,r);new.append(t)
    if r<len(prev):add(-prev[r],t)
    if r==0:add(-x,t)
    else:add(-x,-prev[r-1],t)
    if r<len(prev):add(-t,prev[r],x)
    else:add(-t,x)
    if r>0:
     if r<len(prev):add(-t,prev[r],prev[r-1])
     else:add(-t,prev[r-1])
   prev=new
  return prev

 for e in pairs:
  add(I[e] if e in (3,12,48,192)[:maxI] else -I[e])
  if e in (3,12,48,192)[:maxI]:
   for t in rows:
    if t&e==e:add(-E[t])
 D={v:thresh([E[t] for t in rows if t&v],17,v)for v in Y}
 for v in Y:add(D[v][7])
 # Symmetry within pairs, between their first points, and among unmatched points.
 for i,v in enumerate(Y):
  if (i and i<2*maxI and i%2==1 or i>2*maxI) and (not pivot or i!=3):
   for j in range(8,17):add(-D[Y[i-1]][j],D[v][j])
  if i and i<2*maxI and i%2==0:
   for j in range(8,17):add(-D[Y[i-2]][j],D[v][j])
 for t in rows:add(-H[t],E[t]);add(-L[t],E[t]);add(-L[t],-H[t])
 for e in pairs:
  U=[t for t in rows if t&e==e]
  d=thresh([E[t]for t in U],6,e)
  l=thresh([L[t]for t in U],6,e+256)
  h=thresh([H[t]for t in U],6,e+512)
  add(-d[5])
  # Link packing lower bounds when no list on the pair is large.
  for v in bits(e):
   for k in range(2,6):
    add(-P[e],-d[k-1],D[v][5+2*k])
   for k in (4,5):add(h[0],-d[k-1],D[v][5+2*k])

  for t in U:add(-P[e],-H[t])
  add(-P[e],d[0])
  # Disjoint triples leaving an active pair force short lists.
  for t in subsets(ALL^e,3):
   u=ALL^e^t
   add(-E[t],-E[u],I[e],P[e])
   add(-E[t],-E[u],I[e],-H[t])
   add(-E[t],-E[u],I[e],d[1],L[t])
   add(-E[t],-E[u],I[e],L[t],-l[0])
  add(-d[4],h[0],-l[3])

 # If there is no missing pair, every list has size two or three.
 if pivot==1:add(L[7])
 if pivot==2:
  for t in rows:add(-L[t])
  M={t:p('C',t)for t in rows}
  for t in rows:add(-M[t],E[t])
  add(E[7]);add(M[7])
  W={t:p("B",t)for t in rows}
  for t in rows:add(-W[t],E[t]);add(-W[t],-M[t]);add(-E[t],M[t],W[t])
  add(*W.values())
  for t in rows:
   for u in rows:
    if not t&u:add(-M[t],-W[u])
 return f

if __name__=="__main__":
 if len(sys.argv)!=3:raise SystemExit("output.cnf case-number")
 build(int(sys.argv[2])).write(sys.argv[1])
