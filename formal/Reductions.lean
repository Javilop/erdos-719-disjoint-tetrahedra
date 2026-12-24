import Steps

/-!
Selected reductions for "Covering tetrahedra without three vertex-disjoint
members". The rows and their faces may belong to any incidence structure.
Section 2 uses 4-sets and triples. For the private-witness argument they
are triples and pairs. The numerical results isolate their hypotheses.
-/

set_option autoImplicit false
namespace Tetrahedra

variable {α β : Type} {hit : α → β → Prop} {A : α → Prop}
  {p m : Nat} {f : Nat → α}

def Saturated (hit : α → β → Prop) (A : α → Prop) : Prop :=
  ∀ x, (∀ b, hit x b → ∃ y, A y ∧ hit y b) → A x

def After (hit : α → β → Prop) (A : α → Prop) (c : Nat → β) (n : Nat) (x : α) : Prop :=
  A x ∧ ∀ i, i < n → ¬hit x (c i)

/-- A missing row in a full family has a missing face. -/
theorem noDefect (full : Saturated hit A) {x : α} (missing : ¬ A x) :
    ∃ b, hit x b ∧ ¬ ∃ y, A y ∧ hit y b := by
  apply Classical.byContradiction
  intro no
  apply missing
  apply full
  intro b hb
  exact Classical.byContradiction (fun h => no ⟨b,hb,h⟩)

/-- Membership in a component is closed under sharing a face. -/
theorem componentFull (full : Saturated hit A) {B : α → Prop}
    (inside : ∀ x, B x → A x)
    (adj : ∀ x y b, A x → B y → hit x b → hit y b → B x)
    (faces : ∀ x, A x → ∃ b, hit x b) : Saturated hit B := by
  intro x hx
  have xa : A x := by
    apply full
    intro b hb
    obtain ⟨y,hy,hyb⟩ := hx b hb
    exact ⟨y,inside y hy,hyb⟩
  obtain ⟨b,hb⟩ := faces x xa
  obtain ⟨y,hy,hyb⟩ := hx b hb
  exact adj x y b xa hy hb hyb

/-- Deleting all rows containing a paid face preserves fullness. -/
theorem paidFull (full : Saturated hit A) (c : Nat → β) (n : Nat) :
    Saturated hit (After hit A c n) := by
  intro x hx
  constructor
  · apply full
    intro b hb
    obtain ⟨y,hy,hyb⟩ := hx b hb
    exact ⟨y,hy.1,hyb⟩
  · intro i hi hxi
    obtain ⟨y,hy,hyi⟩ := hx (c i) hxi
    exact hy.2 i hi hyi

/-- Minimality among full subfamilies forbids paying for a packing
    and all contacts with at most three faces per packed row. Any
    extra hereditary hypothesis can be built into the choice of A. -/
theorem noCheapReduction (full : Saturated hit A) (hp : Bound hit A p)
    (expensive : ¬ Costs hit A (3*p))
    (minimal : ∀ B : α → Prop, (∀ x, B x → A x) →
      (∃ x, A x ∧ ¬B x) → Saturated hit B →
      ∀ r, Bound hit B r → Costs hit B (3*r))
    (pack : Packs hit A f m) (hm : 0 < m) :
    ¬ Costs hit (Closed hit A f m) (3*m) := by
  rintro ⟨c,hc⟩
  let B := After hit A c (3*m)
  have incl : ∀ x, B x → Leftover hit A f m x := by
    intro x hx
    refine ⟨hx.1,Classical.byContradiction ?_⟩
    intro h
    obtain ⟨i,hi,hi'⟩ := hc x ⟨hx.1,h⟩
    exact hx.2 i hi hi'
  have strict : ∃ x, A x ∧ ¬B x := by
    refine ⟨f 0,pack.1 0 hm,?_⟩
    intro h
    exact ((incl _ h).2 0 hm).1 rfl
  have bound : Bound hit B (p-m) := by
    intro j g hg
    have left : Packs hit (Leftover hit A f m) g j :=
      ⟨fun i hi => incl _ (hg.1 i hi), hg.2⟩
    have := hp (m+j) _ (extendPacking pack left)
    omega
  obtain ⟨d,hd⟩ := minimal B (fun _ hx => hx.1) strict (paidFull full c _) _ bound
  have mp := hp m f pack
  apply expensive
  refine ⟨join c d (3*m),?_⟩
  intro x hx
  by_cases paid : ∃ i, i < 3*m ∧ hit x (c i)
  · obtain ⟨i,hi,h⟩ := paid
    exact ⟨i,by omega,by simpa only [join,if_pos hi] using h⟩
  · have bx : B x := ⟨hx,fun i hi h => paid ⟨i,hi,h⟩⟩
    obtain ⟨j,hj,h⟩ := hd _ bx
    refine ⟨3*m+j,by omega,?_⟩
    simpa only [join,if_neg (show ¬ 3*m+j < 3*m by omega),Nat.add_sub_cancel_left] using h

/-- Ledger for a tree after deleting k points. A perfect matching uses
    half its vertices and pays for all the other edges. Otherwise the
    selected side is an independent set larger than half the tree.
    The existence and global matching of the latter sets use the
    graph arguments of Lemma 4. -/
structure Bill where
  vertices : Nat
  matched : Nat
  payment : Nat
  source : (vertices = 2*matched ∧ 0 < matched ∧ payment + matched = vertices-1) ∨
    (vertices < 2*matched ∧ payment + matched = vertices)

theorem savesOne (t : Bill) : t.payment + 1 ≤ t.matched := by
  have := t.source
  omega

theorem treeLedger (ts : List Bill) :
    (ts.map Bill.payment).sum + ts.length ≤ (ts.map Bill.matched).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons]
    have := savesOne t
    omega

theorem treeCount (ts : List Bill) (k : Nat) (pos : 0 < k)
    (irreducible : 0 < (ts.map Bill.matched).sum →
      (ts.map Bill.matched).sum < k + (ts.map Bill.payment).sum) :
    ts.length ≤ k-1 := by
  have := treeLedger ts
  omega

/-- At order 14 each active point has at most one inactive neighbour.
    At order 15 the analogous bound is two. -/
theorem missingDegree (n neighbours absent : Nat)
    (partition : 1 + neighbours + absent = n) (degree : 12 ≤ neighbours) :
    absent ≤ n-13 ∧ (n ≤ 14 → absent ≤ 1) ∧ (n ≤ 15 → absent ≤ 2) := by
  omega

/-- If the clipped packing count makes the star cover tight, clipping
    has not lost anything. Arithmetic is written without subtraction. -/
theorem tightCost (D H gain cost z : Nat)
    (lo : 11 ≤ p) (trunc : z = min 3 (p-11))
    (size : cost + H + gain = 6 + D) (hard : 2*p+1 ≤ cost)
    (tight : D ≤ 17 + 2*z + H + gain) :
    cost = 2*p+1 ∧ z = p-11 ∧ p ≤ 14 := by
  omega

/-- For an outside pair, code a private triple by its extension colour
    or by the exceptional star extension. When there are at least three
    colours, the inequalities follow directly even after truncation. -/
theorem privateThresholds (three : Three hit A)
    (hp : Bound hit A p) (hex : ∃ q, Packs hit A q p)
    (small : Small hit A) (hard : Hard hit A p) (lo : 11 ≤ p)
    {c : Nat → β} (cover : ∀ x, A x → ∃ j, j < 2*p+1 ∧ hit x (c j))
    {i : Nat} (idx : i < 2*p+1)
    (colours extra : Nat) (one : extra ≤ 1)
    (code : α → Nat)
    (range : ∀ x, Own hit A c (2*p+1) i x → code x < colours+extra)
    (unique : ∀ x y, Own hit A c (2*p+1) i x → Own hit A c (2*p+1) i y →
      code x = code y → x = y) :
    let L := min 3 colours
    (extra = 0 → 1 ≤ L) ∧ (p ≤ 12 → 1 ≤ L) ∧ (p ≤ 12 → extra = 0 → 2 ≤ L) := by
  obtain ⟨q,hq⟩ := hex
  obtain ⟨x,hx,_⟩ := privateOutside hard hq cover idx
  have first := range x hx
  have second : p ≤ 12 → 2 ≤ colours+extra := by
    intro hi
    obtain ⟨u,v,ne,hu,hv⟩ := twoPrivate three hp ⟨q,hq⟩ small hard (by omega) hi cover idx
    have du := range u hu
    have dv := range v hv
    have different : code u ≠ code v := fun h => ne (unique u v hu hv h)
    omega
  dsimp
  omega

/-- The arithmetic classification behind the H branches. The inputs
    count extensions in each of two disjoint triples, smaller first. -/
theorem hCases (s h u : Nat) (sum : s = h+u) (order : h ≤ u) (top : u ≤ 3) (lo : 3 ≤ s) :
    (s,h) = (6,3) ∨ (s,h) = (5,2) ∨ (s,h) = (4,2) ∨
    (s,h) = (4,1) ∨ (s,h) = (3,1) ∨ (s,h) = (3,0) := by
  simp only [Prod.mk.injEq]
  omega

/-- Pair degrees in M10. The link on exterior vertices is a matching.
    The three implications are the small induced graph inputs of Section 10. -/
theorem mTen (d j : Nat) (matching : 2*j ≤ d) (trees : d ≤ j+3)
    (tiny : j ≤ 1 → d ≤ 3)
    (five : p ≤ 13 → j ≤ 2 → d ≤ 4)
    (six : p ≤ 12 → j ≤ 4 → d ≠ 6) :
    d ≤ 6 ∧ j ≤ 3 ∧ (4 ≤ d → 2 ≤ j) ∧ (d = 6 → j = 3 ∧ 13 ≤ p) ∧
    (d = 5 → j = 2 ∧ 14 ≤ p) := by
  omega

/-- Integer meaning of the two kinds of counter clauses: lower
    thresholds on both inputs force the sum, and upper bounds prevent
    the next threshold. Only the first cap thresholds are retained. -/
def SumRules (x y cap z : Nat) : Prop :=
  z ≤ cap ∧
  (∀ i j : Nat, i+j ≤ cap → i ≤ x → j ≤ y → i+j ≤ z) ∧
  (∀ i j : Nat, i+j < cap → x ≤ i → y ≤ j → z ≤ i+j)

theorem sumCriterion (x y cap z : Nat) : SumRules x y cap z ↔ z = min cap (x+y) := by
  constructor
  · rintro ⟨le,lo,hi⟩
    let i := min cap x
    let j := min (cap-i) y
    have low := lo i j (by dsimp [i,j]; omega) (by dsimp [i]; omega) (by dsimp [j]; omega)
    have upper := fun h => hi x y h (Nat.le_refl x) (Nat.le_refl y)
    dsimp [i,j] at low
    omega
  · intro eq
    refine ⟨by omega,?_,?_⟩
    · intros
      omega
    · intros
      omega

/-- Threshold splitting for the two endpoints of a pair in (fullpair). -/
theorem splitLoss (x y loss : Nat) :
    loss ≤ x+y ↔ ∀ i : Nat, i < loss → i+1 ≤ x ∨ loss-i ≤ y := by
  constructor
  · intros
    omega
  · intro h
    apply Classical.byContradiction
    intro low
    have := h x (by omega)
    omega

#print axioms noDefect
#print axioms componentFull
#print axioms paidFull
#print axioms noCheapReduction
#print axioms savesOne
#print axioms treeLedger
#print axioms treeCount
#print axioms missingDegree
#print axioms tightCost
#print axioms privateThresholds
#print axioms hCases
#print axioms mTen
#print axioms sumCriterion
#print axioms splitLoss
end Tetrahedra
