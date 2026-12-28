// Independent check of the small induced graph restrictions of Section 10.
// C++17 (GCC or Clang). See PROJECTION-PROFILES.md and SECTIONS-9-10.md.
// No graph generator, SAT solver, input file or third-party library.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace std;
using Edges = uint64_t;
using Columns = array<int, 4>;
using Perm = array<int, 64>;   // induced permutation of subsets of marked vertices
int sizeOf(Edges x) { return __builtin_popcountll(x); }
int first(Edges x) { return __builtin_ctzll(x); }  // called only on nonempty masks
int indexOf(int x, int y) { return x < y ? y*(y-1)/2+x : x*(x-1)/2+y; }
Edges edge(int x, int y) { return Edges(1) << indexOf(x,y); }

int n, d, k, V, B, target;   // d marked vertices first, then k unmarked
Edges induced[1024], star[10];
int endpoints[45];
vector<int> subsets[11];
vector<Perm> automorphisms;
struct Counts { long long patterns=0, graphs=0, pruned=0, pairs=0, paid=0; } totals[11];

// Regression checks, indexed by order minus five. These totals never enter
// the search. The fast mode checks for inheritance before filtering degrees.
constexpr Counts expected[6] = {
#ifdef FULL
    {3,8,0,8,0}, {65,10,0,10,0}, {469,3409,0,3408,1},
    {6618,218808,0,193531,25277}, {51502,2082199,0,2082162,37},
    {1115062,67810445,0,67810437,8}
#else
    {3,2,22,2,0}, {65,3,37,3,0}, {469,1213,2371,1212,1},
    {6618,45051,191811,43856,1195}, {51502,167166,2058305,167144,22},
    {1115062,5459347,64793177,5459339,8}
#endif
};

void setup() {
    V=(1<<n)-1; B=(1<<d)-1;
    for (auto &v:subsets) v.clear();
    for (int s=0;s<=V;s++) {
        subsets[sizeOf(s)].push_back(s);
        induced[s]=0;
        for (int a=s;a;a&=a-1) for (int b=a&(a-1);b;b&=b-1)
            induced[s]|=edge(first(a),first(b));
    }
    for (int x=0;x<n;x++) star[x]=induced[V]^induced[V^(1<<x)];
    for (int x=1;x<n;x++) for (int y=0;y<x;y++)
        endpoints[indexOf(x,y)]=(1<<x)|(1<<y);
}

int ends(Edges F) {
    int t=0;
    for (;F;F&=F-1) t|=endpoints[first(F)];
    return t;
}

// Add r disjoint edges on S to F. Zero denotes failure when a nonempty
// matching is requested. Every application requests a nonempty final matching.
Edges extend(Edges G, int S, int r, Edges F) {
    if (r==0) return F;
    if (sizeOf(S)<2*r) return 0;
    int x=first(S);
    S^=1<<x;
    for (int y=S;y;y&=y-1) {
        Edges e=edge(x,first(y));
        if (G&e) if (Edges f=extend(G,S^(y&-y),r-1,F|e)) return f;
    }
    return extend(G,S,r,F);
}

// Optional direct inspection of the returned certificates.
#ifdef AUDIT
void inspectCover(Edges G, int S, int budget) {
    if ((S&~V) || sizeOf(S)>budget) abort();
    for (Edges r=G;r;r&=r-1) if (!(endpoints[first(r)]&S)) abort();
}
void inspectPayment(Edges G, Edges F, int S) {
    if (!F || (F&~G) || sizeOf(ends(F))!=2*sizeOf(F) || sizeOf(F)<sizeOf(S)) abort();
    for (Edges r=G^F;r;r&=r-1) {
        int uv=endpoints[first(r)];
        if ((uv&ends(F)) && !(uv&S)) abort();
    }
}
#else
void inspectCover(Edges, int, int) {}
void inspectPayment(Edges, Edges, int) {}
#endif

// For a payment S take isolated edges outside S, then use edges on S
// and the isolated outside vertices. No other edge touching them avoids S.
Edges reduction(Edges G) {
    for (int r=1;r<=n/2;r++) for (int S:subsets[r]) {
        int W=V^S;
        Edges H=G&induced[W], F=H;
        for (int q=W;q;q&=q-1) {
            Edges incident=H&star[first(q)];
            if (sizeOf(incident)>1) F&=~incident;
        }
        if (sizeOf(F)>=r) { inspectPayment(G,F,S); return F; }
        if (Edges f=extend(G,V^ends(H),r-sizeOf(F),F)) { inspectPayment(G,f,S); return f; }
    }
    return 0;
}

bool cover(Edges G, int budget) {
    for (int S:subsets[max(0,n-budget)]) if (!(G&induced[S])) {
        inspectCover(G,V^S,budget);
        return true;
    }
    return false;
}

// Choose the vertices outside the second cover before choosing its matching.
// Every edge between those vertices is compulsory.
Edges second(Edges G) {
    for (int j=n/2;j>=target;j--) for (int S:subsets[n-j]) {
        Edges F=G&induced[S];
        if (sizeOf(F)>j) continue;
        int T=ends(F);
        if (sizeOf(T)!=2*sizeOf(F)) continue;
        if (Edges f=extend(G,V^T,j-sizeOf(F),F)) {
            inspectCover(G^f,V^S,sizeOf(f));
            return f;
        }
    }
    return 0;
}

// R is undecided. L is left unmatched and must stay independent.
Edges successive(Edges G, int R, int L, Edges M) {
    int h=sizeOf(M);
    if (h+sizeOf(R)/2<target-1) return 0;
    if (!R) {
        if (cover(G^M,h+2)) if (Edges N=second(G^M)) {
#ifdef AUDIT
            if ((M&N) || ((M|N)&~G) || sizeOf(ends(M))!=2*h ||
                sizeOf(ends(N))!=2*sizeOf(N) || sizeOf(N)<target || h<target-1) abort();
            inspectCover(G,ends(M),2*h);  // maximality of M
#endif
            return M|N;
        }
        return 0;
    }
    int x=first(R);
    R^=1<<x;
    for (int y=R;y;y&=y-1) {
        Edges e=edge(x,first(y));
        if (G&e) if (Edges F=successive(G,R^(y&-y),L,M|e)) return F;
    }
    L|=1<<x;
    return (G&induced[L]) ? 0 : successive(G,R,L,M);
}

// Test all unmarked edge sets J. A witness valid at J also works on every
// subset of J retaining all its matching edges. Maximality is preserved.
void completions(Edges base) {
    Counts &q=totals[n];
    q.patterns++;
    Edges A=induced[V^B];
    int minDegree=n==5 ? 3 : n==6 ? 4 : 2;
#ifndef FULL
    Edges required[64], upper[64];
    int used=0;
#endif
    for (Edges J=A;;J=(J-1)&A) {
        Edges G=base|J;
        bool skip=false;
#ifndef FULL
        for (int i=0;i<used;i++)
            if (!(J&~upper[i]) && !(required[i]&~J)) { skip=true; break; }
        if (skip) q.pruned++;
#endif
        for (int x=0;!skip && x<n;x++) if (sizeOf(star[x]&G)<minDegree) skip=true;
        if (!skip) {
            Edges F=target ? successive(G,V,0,0) : 0;
            if (F) q.pairs++;
            else if ((F=reduction(G))) q.paid++;
            else {
                fprintf(stderr,"Unresolved n=%d d=%d G=%llu\n",n,d,(unsigned long long)G);
                exit(1);
            }
            q.graphs++;
#ifndef FULL
            upper[used]=J;
            required[used++]=F&A;
            if (J==A && !(F&A)) { q.pruned+=(1LL<<sizeOf(A))-1; break; }
#endif
        }
        if (!J) break;
    }
}

bool canonical(Edges H) {
    array<int,6> p={0,1,2,3,4,5};
    automorphisms.clear();
    do {
        Edges T=0;
        for (int i=1;i<d;i++) for (int j=0;j<i;j++)
            if (H&edge(i,j)) T|=edge(p[i],p[j]);
        if (T<H) return false;
        if (T==H) {
            Perm f={};
            for (int s=1;s<=B;s++) f[s]=f[s&(s-1)]|(1<<p[first(s)]);
            automorphisms.push_back(f);
        }
    } while (next_permutation(p.begin(),p.begin()+d));
    return true;
}

void generate(Edges H, Columns Q, int i=0, int lower=0) {
    if (i<k) {
        for (int c=lower;c<=B;c++) { Q[i]=c; generate(H,Q,i+1,c); }
        return;
    }
    if (!H && d!=2 && k==4 && Q[0]==B) return;  // allowed j=0 profile
    // Lemma 3 on independent marked subsets before choosing unmarked edges.
    for (int S=1;S<=B;S++) if (!(H&induced[S])) {
        int touched=ends(H&~induced[B^S])&~S;
        for (int a=0;a<k;a++) if (Q[a]&S) touched|=1<<(a+d);
        if (sizeOf(touched)<=sizeOf(S)) return;
        if (2*sizeOf(S)==n-1) {
            for (int v=B^S;v;v&=v-1)
                if (sizeOf(star[first(v)]&H&~induced[B^S])<2) return;
            for (int a=0;a<k;a++) if (sizeOf(Q[a]&S)<2) return;
        }
    }
    for (const Perm &f:automorphisms) {
        Columns z=Q;
        for (int a=0;a<k;a++) z[a]=f[Q[a]];
        sort(z.begin(),z.begin()+k);
        if (z<Q) return;
    }
    for (int a=0;a<k;a++) for (int r=Q[a];r;r&=r-1) H|=edge(d+a,first(r));
    completions(H);
}

int main() {
    for (d=1;d<=6;d++) for (k=0;k<=4;k++) {
        n=d+k;
        if (n<5) continue;
        setup();
        for (Edges H=0;H<=induced[B];H++) {
            int j=sizeOf(H);
            if (d>j+3 || j>4) continue;
            if (j==0) target=2;
            else if (j==1 && d==4) target=0;  // unconditional reduction
            else if (j==2 && d>=4) target=d-1;
            else if (d==6) target=3;
            else if (j==3) {
                bool disjoint=false;
                for (Edges t=H;t;t&=t-1)
                    if (H&induced[B^endpoints[first(t)]]) disjoint=true;
                if (!disjoint) continue;  // star or triangle
                target=2;
            } else continue;
            if (canonical(H)) generate(H,{});
        }
    }
    puts("order  patterns  direct  inherited  two-matchings  payments");
    for (n=5;n<=10;n++) {
        auto q=totals[n];
        printf("%d %lld %lld %lld %lld %lld\n",n,q.patterns,q.graphs,q.pruned,q.pairs,q.paid);
        auto e=expected[n-5];
        if (q.graphs!=q.pairs+q.paid || q.patterns!=e.patterns || q.graphs!=e.graphs ||
            q.pruned!=e.pruned || q.pairs!=e.pairs || q.paid!=e.paid) {
            fprintf(stderr,"Unexpected counts for order %d\n",n);
            return 1;
        }
    }
    puts("PASS");
}
