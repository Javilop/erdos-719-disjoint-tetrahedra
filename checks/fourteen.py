#!/usr/bin/env python3
# Fourteen points with a full shadow. Generate one DIMACS obligation.
import itertools,sys
C=itertools.combinations
Y=tuple(1<<j for j in range(10))
A=tuple(1<<j for j in range(10,14))
ALL=sum(Y)
def subsets(S,k): return tuple(sum(t) for t in C((v for v in Y if v&S),k))
pairs=subsets(ALL,2)
rows=subsets(ALL,3)
quads=subsets(ALL,4)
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
table="""11 0 40 40 40 40 0 40 40 40 1 1 40 40 3 3 0 40 6 6 3 3 10 10 6 6 3
11 1 40 40 40 40 40 40 40 40 40 40 40 40 3 40 3 40 6 6 6 6 10 10 6 6 3
11 2 40 40 40 40 40 40 40 40 40 40 40 40 3 40 40 40 6 6 6 40 10 10 6 10 3
11 3 40 40 40 40 40 40 40 40 40 40 40 40 40 40 40 40 6 40 6 40 10 10 10 10 3
12 0 40 40 40 0 0 40 40 40 0 1 40 40 2 3 0 40 4 6 3 3 8 10 6 6 3
12 1 40 40 40 40 40 40 40 40 0 40 40 40 2 40 3 40 4 6 6 6 8 10 6 6 3
12 2 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 6 6 40 8 10 6 10 3
12 3 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 40 6 40 8 10 10 10 3
13 0 40 40 40 0 0 40 40 40 0 0 40 40 2 2 0 40 4 4 2 3 8 8 4 6 3
13 1 40 40 40 40 40 40 40 40 0 40 40 40 2 2 0 40 4 4 2 6 8 8 4 6 3
13 2 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 4 2 40 8 8 4 10 3
13 3 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 4 2 40 8 8 4 10 3
14 0 40 40 40 0 0 40 40 40 0 0 40 40 2 2 0 40 4 4 2 2 8 8 4 4 2
14 1 40 40 40 40 40 40 40 40 0 40 40 40 2 2 0 40 4 4 2 2 8 8 4 4 2
14 2 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 4 2 40 8 8 4 4 2
14 3 40 40 40 40 40 40 40 40 40 40 40 40 2 40 40 40 4 4 2 40 8 8 4 4 2"""
T={}
for r in table.splitlines():
 a,k,*d=map(int,r.split())
 for n in range(1,6):T[a,k,n]=d[5*n-5:5*n]
cases='H63 H52 H42 H41 H31 H30 M40 M33 M32 M31 M25 M24 M23 M22 M21 M10'.split()
def build(case):
 assert case in cases
 high=case[0]=='H'
 size=int(case[1])
 part=int(case[2])
 f=CNF();p=f.var;add=f.add
 E={t:p('E',t) for t in rows}
 K={t:p('K',t) for t in quads}
 Q=7;Z=ALL^Q
 if high:
  for b in quads:
   if not b&Q:add(-K[b])
  for e in pairs:add(*(K[b]for b in quads if not b&e))
  assert 0<=size<=6 and 0<=part<=size-part<=3
  SS=8*((1<<part)-1)+64*((1<<(size-part))-1)
  add(E[56]);add(E[448])
  for z in bits(Z):add(K[7|z] if z&SS else -K[7|z])
 else:
  assert 1<=size<=4
  if size<=2:
   if part==0:
    add(K[15]);add(K[113])
   elif part>=4:
    assert size==2
    S=192 if part==4 else 72
    for z in bits(Z):add(K[7|z] if z&S else -K[7|z])
    for b0 in subsets(Z,4):add(-K[b0])
    add(E[56]);add(E[448])
   else:
    add(K[15]);add(K[23]);add(K[120])
    if part==2:add(K[24|32|128]) # two neighbours, adjacent
    if part==3:add(K[24|128|256]) # disjoint
  else:
   add(K[120])
   for u in bits(120)[:size]:add(K[7|u])
  if size==3 and part:
   for i0,x0 in enumerate([64,128,256,512]):
    add(K[56|x0]if i0<part else -K[56|x0])
  for e in pairs:add(*(K[b]for b in quads if not b&e))
 for b,d in C(quads,2):
  if not b&d:add(-K[b],-K[d])
 for v in Y:
  for w in Y:
   if v!=w:add(*(K[b] for b in quads if v&b and not w&b))
 for b in quads:
  for t in subsets(b,3):add(-K[b],E[t])
  add(K[b],*(-E[t]for t in subsets(b,3)))
  for t in subsets(ALL^b,3):
   u=ALL^b^t
   if t<u:add(-K[b],-E[t],-E[u])
 for c in fives:add(*(E[t] for t in subsets(c,3)))
 yes=p('true');add(yes)
 def ge(seq,i):return seq[i-1] if 0<i<=len(seq) else (yes if i<=0 else -yes)
 def thresh(V,cap,context,n=1):
  if len(V)==1:return V
  j=len(V)//2
  a=thresh(V[:j],cap,context,n*2)
  b=thresh(V[j:],cap,context,n*2+1)
  c=[p('cnt',context,n,h) for h in range(1,min(cap,len(V))+1)]
  for i in range(len(a)+1):
   for j in range(len(b)+1):
    if i+j>len(c):break
    if i+j:add(*([-a[i-1]]if i else []),*([-b[j-1]]if j else []),c[i+j-1])
    if i+j<len(c):add(*([a[i]]if i<len(a) else []),*([b[j]]if j<len(b) else []),-c[i+j])
  for x,y in zip(c,c[1:]):add(x,-y)
  return c
 def threshold(name,v,k):
  c=[p(name,v,i)for i in range(1,k+1)]
  for x,y in zip(c,c[1:]):add(x,-y)
  return c
 P={v:threshold('P',v,3)for v in Y} # lower bound on packing minus eleven
 J={v:thresh([K[b] for b in quads if b&v],7,('J',v))for v in Y}
 D={v:thresh([E[t] for t in rows if t&v],36,('D',v))for v in Y}
 d={e:thresh([E[t] for t in rows if t&e==e],8,('d',e))for e in pairs}
 j={e:thresh([K[b] for b in quads if b&e==e],10,('j',e))for e in pairs}
 k={t:thresh([K[t|v] for v in bits(ALL^t)],max(5,size+1),('k',t))for t in rows}
 if size==1:
  for e in pairs:
   add(-d[e][6]);add(-j[e][3])
   for r in range(1,4):add(-ge(j[e],r),ge(d[e],2*r))
   for r in [4,5,6]:add(-ge(d[e],r),ge(j[e],2 if r<6 else 3))
   for v in bits(e):
    add(-ge(d[e],6),P[v][1])
    add(-ge(d[e],5),ge(d[e],6),P[v][2])
 if size==2 and (part<=1 or part>=4):
  for t in rows:
   if part!=1:
    for b0 in subsets(ALL^t,4):add(-k[t][1],-K[b0])
   else:
    for b0,b1 in C(subsets(ALL^t,4),2):
     if (b0&b1).bit_count()>=2:add(-k[t][1],-K[b0],-K[b1])
 if not high and size==3 and part<3:
  for t0 in rows:
   for q0 in subsets(ALL^t0,3):
    for ext in C(bits(ALL^t0^q0),part+1):
     add(-k[t0][2],*(-K[q0|x0]for x0 in ext))
 L={t:threshold('L',t,3)for t in rows}# necessary A colours
 W={t:threshold('W',t,3)for t in rows}
 R={e:threshold('R',e,3)for e in pairs}
 H={v:threshold('H',v,6)for v in Y}# missing centre pairs
 G={v:threshold('G',v,10)for v in Y}# cut gain
 B={e:threshold('B',e,4)for e in pairs}# exterior active A colours
 for t in rows:
  if high and size==3:
   add(-k[t][3],*(K[b]for b in subsets(ALL^t,4)))
   add(-k[t][4])
  else:
   add(-k[t][size])
   if not high:add(-k[t][2],*(K[b]for b in subsets(ALL^t,4)))
  add(-E[t],k[t][1],L[t][0]);add(-E[t],k[t][0],L[t][1])
  for e in subsets(t,2):
   add(-E[t],d[e][2],L[t][1])
   add(-E[t],d[e][2],k[t][0],L[t][2])
   for v in bits(e):add(-E[t],d[e][2],P[v][0],L[t][2])
   for bet,g in zip(L[t],B[e]):add(-bet,g)
  for b in subsets(ALL^t,4):
   u=ALL^t^b
   for bet,g in zip(L[t],W[u]):add(-bet,-K[b],g)
  for v in bits(t):
   add(-W[t][0],H[v][0]);add(-W[t][2],H[v][1])
  for e in subsets(t,2):
   for a,g in zip(W[t],R[e]):add(-a,g)
 for e in pairs:
  x,y=bits(e)
  for v in (x,y):
   for z in range(1,9):
    for i in range(min(5,z)):add(-d[e][z-1],ge(B[e],i+1),ge(G[v],z-i))
   for z in range(4):add(-B[e][z],d[e][0])
   for z in range(6,9):add(-d[e][z-1],j[e][z-4])
   add(-d[e][5],d[e][6],j[e][4],P[v][1])
   for z in range(1,6):
    for r in range(4):
     for i in range(11,15):
      Q2=T[i,r,z]
      for b in range(5):
       h=Q2[b]
       if not h:continue
       add(-ge(d[e],z),ge(d[e],z+1),-ge(R[e],r),*([ge(P[v],i-10)] if i<14 else []),-ge(B[e],b),ge(B[e],b+1),ge(j[e],h))
  for r,m in [(1,3),(2,1),(3,0)]:
   for b in range(2,5):
    loss=b*(b-1)//2-m
    for i in range(loss):
     add(-ge(R[e],r),-ge(B[e],b),ge(H[x],i+1),ge(H[y],loss-i))
 for v in Y:
  add(J[v][-1])
  h=thresh([E[t]for t in subsets(Z,3)if t&v],10,('H',v))if high and Z&v else []
  for z in range(4):
   if h:add(-ge(P[v],z),h[1+2*z])
   for r in range(7):
    for q in range(11):add(-ge(P[v],z),-ge(H[v],r),-ge(G[v],q),ge(D[v],17+2*z+r+q))
  for x,y in C(bits(ALL^v),2):
   e,g=v|x,v|y
   add(d[e][0],d[g][0])
   for m in [7,8]:
    for n in [7,8]:add(-ge(d[e],m),-ge(d[g],n),ge(G[v],m+n-10))
 if not high:
  # Tight cuts require a private witness on each paid outside pair.
  for v in Y:
   Hv=thresh([ge(H[v],i) for i in range(1,7)]+[ge(P[v],i) for i in range(1,4)for _ in range(2)],12,('hp',v))
   for x in [0]+bits(ALL^v):
    mx=4 if x else 0
    tight=p("tight",v,x)
    for k0 in range(mx+1):
     for h in range(13):
      add(-ge(Hv,h),*([-ge(d[v|x],4+k0)] if k0 else []),ge(D[v],18+h+k0),tight)
    for t in rows:
     if t&x or not t&v:continue
     kt=K[t|x]if x else -yes
     add(-tight,-E[t],kt,L[t][0])
     add(-tight,-E[t],P[v][1],L[t][0])
     add(-tight,-E[t],P[v][1],kt,L[t][1])
 return f
if __name__=="__main__":
 if len(sys.argv)!=3:raise SystemExit("output.cnf case")
 build(sys.argv[2]).write(sys.argv[1])
