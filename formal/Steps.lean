import Init

/-!
The argument about two successive packings, in an arbitrary incidence system.
A family is a predicate on rows. The lists are indexed by natural numbers,
and only the indicated initial segment is ever used. For the paper take
the rows to be triples, the labels to be pairs, and 'hit' to be inclusion.
The small packing bound is an explicit hypothesis, not a new axiom.
-/
set_option autoImplicit false
namespace Tetrahedra

variable {α β : Type} (hit : α → β → Prop)

def Apart (x y : α) : Prop :=
  x ≠ y ∧ ∀ b, hit x b → hit y b → False

def Packs (A : α → Prop) (q : Nat → α) (m : Nat) : Prop :=
  (∀ i, i < m → A (q i)) ∧ ∀ i, i < m → ∀ j, j < m → i < j → Apart hit (q i) (q j)

def Bound (A : α → Prop) (p : Nat) : Prop :=
  ∀ j g, Packs hit A g j → j ≤ p

def Costs (A : α → Prop) (b : Nat) : Prop :=
  ∃ c : Nat → β, ∀ x, A x → ∃ j, j < b ∧ hit x (c j)

def Outside (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ ∀ i, i < m → q i ≠ x

def Free (q : Nat → α) (m : Nat) (x : α) : Prop :=
  ∀ i, i < m → Apart hit (q i) x

def Leftover (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ Free hit q m x

def Closed (A : α → Prop) (q : Nat → α) (m : Nat) (x : α) : Prop :=
  A x ∧ ¬ Free hit q m x

def Small (A : α → Prop) : Prop :=
  ∀ (T : α → Prop), (∀ x, T x → A x) →
    ∀ q, q ≤ 9 → Bound hit T q → Costs hit T (2*q)

def Hard (A : α → Prop) (p : Nat) : Prop :=
  ∀ q, Packs hit A q p → ¬ Costs hit (Outside A q p) (2*p)

def join {γ : Type} (f g : Nat → γ) (m i : Nat) : γ :=
  if i < m then f i else g (i-m)

variable {hit} {A T : α → Prop} {p m n b d : Nat} {f g : Nat → α}

theorem extendPacking (hf : Packs hit A f m)
    (hg : Packs hit (Leftover hit A f m) g n) :
    Packs hit A (join f g m) (m+n) := by
  constructor
  · intro i hi
    by_cases h : i < m
    · simpa only [join, if_pos h] using hf.1 i h
    · simpa only [join, if_neg h] using (hg.1 (i-m) (by omega)).1
  · intro i hi j hj hij
    by_cases h : j < m
    · have h' : i < m := by omega
      simpa only [join, if_pos h, if_pos h'] using hf.2 i h' j h hij
    · by_cases h' : i < m
      · simpa only [join, if_pos h', if_neg h] using (hg.1 (j-m) (by omega)).2 i h'
      · simpa only [join, if_neg h, if_neg h'] using
          hg.2 (i-m) (by omega) (j-m) (by omega) (by omega)

theorem buyBoth (h1 : Costs hit (Closed hit A f m) b)
    (h2 : Costs hit (Leftover hit A f m) d) : Costs hit A (b+d) := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨e, he⟩ := h2
  refine ⟨join c e b, ?_⟩
  intro x hx
  by_cases a : Free hit f m x
  · obtain ⟨j, hj, hj'⟩ := he x ⟨hx, a⟩
    refine ⟨b+j, by omega, ?_⟩
    simpa only [join, if_neg (show ¬ b+j < b by omega), Nat.add_sub_cancel_left] using hj'
  · obtain ⟨j, hj, hj'⟩ := hc x ⟨hx, a⟩
    exact ⟨j, by omega, by simpa only [join, if_pos hj] using hj'⟩

theorem twoSuccessive (hp : Bound hit A p) (hex : ∃ q, Packs hit A q p)
    (small : Small hit A) (hard : Hard hit A p) (hf : Packs hit A f m)
    (hm : p ≤ m+10) (pay : Costs hit (Closed hit A f m) (2*m+2)) :
    (∃ q, Packs hit A q p ∧ ∀ i, i < m → q i = f i) ∧
    (∀ q, Packs hit A q p → ∀ j, p ≤ j+9 → ∀ u, Packs hit (Outside A q p) u j →
        ¬ Costs hit (Closed hit (Outside A q p) u j) (2*j)) := by
  classical
  constructor
  · by_cases h : p = m
    · subst p
      exact ⟨f, hf, fun _ _ => rfl⟩
    · apply Classical.byContradiction
      intro hx
      have hmp := hp _ _ hf
      have hrest : Bound hit (Leftover hit A f m) (p-m-1) := by
        intro j g hg
        have hj := extendPacking hf hg
        have hle := hp _ _ hj
        have hne : m+j ≠ p := by
          intro heq
          rw [heq] at hj
          exact hx ⟨join f g m, hj, fun i hi => by simp only [join, if_pos hi]⟩
        omega
      have full := buyBoth pay (small _ (fun _ x => x.1) _ (by omega) hrest)
      rw [show 2*m+2+2*(p-m-1) = 2*p by omega] at full
      obtain ⟨q, hq⟩ := hex
      obtain ⟨c, hc⟩ := full
      exact hard q hq ⟨c, fun x a => hc x a.1⟩
  · intro q hq j hj u hu huC
    have lifted : ∀ {k v}, Packs hit (Outside A q p) v k → Packs hit A v k :=
      fun h => ⟨fun i hi => (h.1 i hi).1, h.2⟩
    have hjp := hp _ _ (lifted hu)
    have hrest : Bound hit (Leftover hit (Outside A q p) u j) (p-j) := by
      intro k v hv
      have := hp _ _ (lifted (extendPacking hu hv))
      omega
    have full := buyBoth huC (small _ (fun _ x => x.1.1) _ (by omega) hrest)
    rw [show 2*j+2*(p-j) = 2*p by omega] at full
    exact hard q hq full



/- The definitions above and twoSuccessive are from the author's earlier
   Point transversals and covers of tetrahedra, formal/Two.lean,
   revision 09bb601b8e7363afd62d5fd93546706fcd8ee24c (MIT).
   Here we apply it to a tight cover and to a pair of matchings. -/

theorem matchingBound (l : Nat) (hp : Bound hit A p) (hex : ∃ q, Packs hit A q p)
    (small : Small hit A) (hard : Hard hit A p)
    (hf : Packs hit A f m) (hm : l ≤ m+1)
    (pay : Costs hit (Closed hit A f m) (2*m+2))
    (next : ∀ q, Packs hit A q p → (∀ i, i < m → q i = f i) →
      ∃ (j : Nat) (u : Nat → α), l ≤ j ∧ Packs hit (Outside A q p) u j ∧
        Costs hit (Closed hit (Outside A q p) u j) (2*j)) :
    10+l ≤ p := by
  apply Classical.byContradiction
  intro hp'
  obtain ⟨⟨q,hq,eq⟩,cannot⟩ := twoSuccessive hp hex small hard hf (by omega) pay
  obtain ⟨j,u,hj,hu,cost⟩ := next q hq eq
  exact cannot q hq j (by omega) u hu cost

def Own (hit : α → β → Prop) (A : α → Prop) (c : Nat → β) (b i : Nat)
    (x : α) : Prop :=
  A x ∧ hit x (c i) ∧ ∀ j, j < b → hit x (c j) → j = i

/-- Deleting any maximum packing leaves a private witness on each label
    of a tight cover. This uses the given lower bound after deletion. -/
theorem privateOutside (hard : Hard hit A p) {q : Nat → α} (hq : Packs hit A q p)
    {c : Nat → β} (cover : ∀ x, A x → ∃ j, j < 2*p+1 ∧ hit x (c j))
    {i : Nat} (hi : i < 2*p+1) :
    ∃ x, Own hit A c (2*p+1) i x ∧ Outside A q p x := by
  classical
  apply Classical.byContradiction
  intro no
  apply hard q hq
  let c' := fun j => if j < i then c j else c (j+1)
  refine ⟨c', ?_⟩
  intro x hx
  have other : ∃ j, j < 2*p+1 ∧ hit x (c j) ∧ j ≠ i := by
    apply Classical.byContradiction
    intro hn
    have forced : ∀ j, j < 2*p+1 → hit x (c j) → j = i := by
      intro j hj a
      exact Classical.byContradiction (fun h => hn ⟨j,hj,a,h⟩)
    obtain ⟨j,hj,fj⟩ := cover x hx.1
    have own : hit x (c i) := (forced j hj fj) ▸ fj
    exact no ⟨x, ⟨hx.1, own, forced⟩, hx⟩
  obtain ⟨j,hj,t,diff⟩ := other
  by_cases a : j < i
  · exact ⟨j, by omega, by simpa only [c', if_pos a] using t⟩
  · refine ⟨j-1, by omega, ?_⟩
    simpa only [c', if_neg (show ¬ j-1 < i by omega),
      show j-1+1 = j by omega] using t

def Three (hit : α → β → Prop) (A : α → Prop) : Prop :=
  ∀ x, A x → ∃ t : Nat → β, ∀ d, hit x d ↔ ∃ k, k < 3 ∧ t k = d

theorem pairPacking (three : Three hit A) (hex : ∃ q, Packs hit A q p)
    (lo : 4 ≤ p) {x : α} (hx : A x) :
    ∃ f, Packs hit A f 2 ∧ f 0 = x := by
  classical
  obtain ⟨q,hq⟩ := hex
  obtain ⟨t,ht⟩ := three x hx
  have found : ∃ i, i < p ∧ Apart hit x (q i) := by
    apply Classical.byContradiction
    intro no
    have same : ∀ i, i < p → ∃ k, k < 3 ∧ hit (q i) (t k) := by
      intro i hi
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨i,hi,?_,?_⟩
      · intro eq
        have h : hit x (t 0) := (ht _).mpr ⟨0,by decide,rfl⟩
        exact bad ⟨0,by decide,eq ▸ h⟩
      · intro d u w
        obtain ⟨k,hk,h⟩ := (ht _).mp u
        exact bad ⟨k,hk, h.symm ▸ w⟩
    obtain ⟨a,ha,ua⟩ := same 0 (by omega)
    obtain ⟨b,hb,ub⟩ := same 1 (by omega)
    obtain ⟨c,hc,uc⟩ := same 2 (by omega)
    obtain ⟨d,hd,ud⟩ := same 3 (by omega)

    have neq : ∀ i j r s, i < j → j < p → hit (q i) (t r) →
        hit (q j) (t s) → r ≠ s := by
      intro i j r s lt lt' u v eq
      subst s
      exact (hq.2 i (by omega) j lt' lt).2 _ u v
    have ab := neq 0 1 a b (by omega) (by omega) ua ub
    have ac := neq 0 2 a c (by omega) (by omega) ua uc
    have ad := neq 0 3 a d (by omega) (by omega) ua ud
    have bc := neq 1 2 b c (by omega) (by omega) ub uc
    have bd := neq 1 3 b d (by omega) (by omega) ub ud
    have cd := neq 2 3 c d (by omega) (by omega) uc ud
    omega
  obtain ⟨i,hi,apart⟩ := found
  refine ⟨(fun k => if k = 0 then x else q i), ⟨?_, ?_⟩, rfl⟩
  · intro j _
    change A (if j = 0 then x else q i)
    split
    · exact hx
    · exact hq.1 _ hi
  · intro a ha b hb lt
    have u : a = 0 := by omega
    have v : b ≠ 0 := by omega
    simpa only [if_pos u, if_neg v] using apart

theorem paySix (three : Three hit A) (hf : Packs hit A f 2) :
    Costs hit (Closed hit A f 2) 6 := by
  classical
  obtain ⟨s,hs⟩ := three _ (hf.1 0 (by decide))
  obtain ⟨t,ht⟩ := three _ (hf.1 1 (by decide))
  refine ⟨join s t 3, ?_⟩
  intro y hy
  apply Classical.byContradiction
  intro no
  apply hy.2
  have separate : ∀ (x : α) (v : Nat → β),
      (∀ d, hit x d ↔ ∃ k, k < 3 ∧ v k = d) →
      (∀ k, k < 3 → ¬hit y (v k)) → Apart hit x y := by
    intro x v hv neg
    constructor
    · intro eq
      apply neg 0 (by decide)
      exact eq ▸ (hv _).mpr ⟨0,by decide,rfl⟩
    · intro d u w
      obtain ⟨k,hk,h⟩ := (hv d).mp u
      exact neg k hk (h.symm ▸ w)
  intro i hi
  by_cases a : i = 0
  · subst i
    apply separate _ s hs
    intro k hk h
    exact no ⟨k,by omega,by simpa only [join, if_pos hk] using h⟩
  · have eq : i = 1 := by omega
    subst i
    apply separate _ t ht
    intro k hk h
    refine no ⟨3+k,by omega,?_⟩
    simpa only [join, if_neg (show ¬ 3+k < 3 by omega), Nat.add_sub_cancel_left] using h

/-- Every entry of a tight cover has two different private rows. The
    proof constructs a two-row packing through the first private row,
    extends it and produces a second witness outside that extension. -/
theorem twoPrivate (three : Three hit A)
    (hp : Bound hit A p) (hex : ∃ q, Packs hit A q p)
    (small : Small hit A) (hard : Hard hit A p) (lo : 4 ≤ p) (hi : p ≤ 12)
    {c : Nat → β} (cover : ∀ x, A x → ∃ j, j < 2*p+1 ∧ hit x (c j))
    {i : Nat} (idx : i < 2*p+1) :
    ∃ x y, x ≠ y ∧ Own hit A c (2*p+1) i x ∧ Own hit A c (2*p+1) i y := by
  obtain ⟨q,hq⟩ := hex
  obtain ⟨x,own,_⟩ := privateOutside hard hq cover idx
  obtain ⟨u,hu,head⟩ := pairPacking three ⟨q,hq⟩ lo own.1
  obtain ⟨⟨r,hr,first⟩,_⟩ := twoSuccessive hp ⟨q,hq⟩ small hard hu hi (paySix three hu)
  obtain ⟨y,other,out⟩ := privateOutside hard hr cover idx
  refine ⟨x,y,?_,own,other⟩
  intro eq
  exact out.2 0 (by omega) ((first 0 (by decide)).trans (head.trans eq))

#print axioms twoSuccessive
#print axioms matchingBound
#print axioms privateOutside
#print axioms pairPacking
#print axioms paySix
#print axioms twoPrivate
end Tetrahedra
