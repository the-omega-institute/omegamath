/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Heap.Basic
public import OmegaMath.Data.Finite.Product

/-!
Omega original.

How far a bijection between two finite groups is from preserving the ternary operation
`x · y⁻¹ · z`. Twice the number of triples on which it fails is at least the square of the group
order times the difference of the numbers of involutions, and if these numbers differ at least a
quarter of all triples fail.
-/

noncomputable section

@[expose] public section

namespace Omega

open FiniteCount

/-- An involution is an element other than the unit whose square is the unit. -/
def GroupOps.IsInvolution {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)
    (a : A) : Prop :=
  And (Not (G.eqv a G.one)) (G.eqv (G.mul a a) G.one)

/-- The comparison of group elements is an equivalence relation. -/
theorem GroupOps.Laws.equivalence {A : Type u} {relation : A → A → Prop}
    {G : GroupOps A relation} (law : G.Laws) : Equivalence G.eqv :=
  ⟨law.refl, law.symm, law.trans⟩

namespace HeapDiscrepancy

variable {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop}

/-- Triples are compared entry by entry. -/
def SameTriple (G : GroupOps A r) : Prod A (Prod A A) → Prod A (Prod A A) → Prop :=
  Both G.eqv (Both G.eqv G.eqv)

/-- The map `p` fails on the triple `(x, y, z)` when `p(x · y⁻¹ · z)` differs from
`p(x) · p(y)⁻¹ · p(z)`. -/
def Fails (G : GroupOps A r) (H : GroupOps B s) (p : A → B) (t : Prod A (Prod A A)) : Prop :=
  Not (H.eqv (p (G.heap.tri t.fst t.snd.fst t.snd.snd))
    (H.heap.tri (p t.fst) (p t.snd.fst) (p t.snd.snd)))

variable {G : GroupOps A r} {H : GroupOps B s}

/-- Comparing triples entry by entry is an equivalence relation. -/
theorem tripleEquivalence (hG : G.Laws) : Equivalence (SameTriple G) :=
  bothEquivalence hG.equivalence (bothEquivalence hG.equivalence hG.equivalence)

private theorem tri_congr (hG : G.Laws) {x x' y y' z z' : A} (hx : G.eqv x x') (hy : G.eqv y y')
    (hz : G.eqv z z') : G.eqv (G.heap.tri x y z) (G.heap.tri x' y' z') :=
  hG.mul_congr (hG.mul_congr hx (hG.inv_congr hy)) hz

private theorem mul_right_cancel (hG : G.Laws) {a b c : A}
    (h : G.eqv (G.mul a c) (G.mul b c)) : G.eqv a b :=
  hG.trans (hG.symm (hG.mul_inv_cancel_right a c))
    (hG.trans (hG.mul_congr_left h (G.inv c)) (hG.mul_inv_cancel_right b c))

section

variable (hG : G.Laws) (hH : H.Laws) {p : A → B} {q : B → A}
include hG hH

private theorem fails_congr (congr : ∀ a b, G.eqv a b → H.eqv (p a) (p b)) :
    Respects (SameTriple G) (Fails G H p) := fun _ _ e h agree =>
  h (hH.trans (congr _ _ (tri_congr hG e.left e.right.left e.right.right)) (hH.trans agree
    (hH.symm (tri_congr hH (congr _ _ e.left) (congr _ _ e.right.left)
      (congr _ _ e.right.right)))))

private theorem fails_inverse (bij : IsBijection G.eqv H.eqv p q) {t : Prod A (Prod A A)}
    (h : Fails G H p t) : Fails H G q ⟨p t.fst, p t.snd.fst, p t.snd.snd⟩ := fun agree =>
  h (hH.trans (bij.left.left _ _ (hG.symm (hG.trans agree
      (tri_congr hG (bij.right.left _) (bij.right.left _) (bij.right.left _)))))
    (bij.right.right _))

private theorem count_inverse (bij : IsBijection G.eqv H.eqv p q) {d : Nat}
    (h : HasCount (SameTriple G) (Fails G H p) d) : HasCount (SameTriple H) (Fails H G q) d :=
  HasCount.image (tripleEquivalence hH) h (fun t => ⟨p t.fst, p t.snd.fst, p t.snd.snd⟩)
    (fun _ f => fails_inverse hG hH bij f)
    (fun _ _ _ _ e => ⟨bij.left.left _ _ e.left, bij.left.left _ _ e.right.left,
      bij.left.left _ _ e.right.right⟩)
    (fun _ _ _ _ e => ⟨bij.reflects hG.equivalence e.left,
      bij.reflects hG.equivalence e.right.left, bij.reflects hG.equivalence e.right.right⟩)
    (fun t f => ⟨⟨q t.fst, q t.snd.fst, q t.snd.snd⟩, fails_inverse hH hG bij.inverse f,
      hH.symm (bij.right.right _), hH.symm (bij.right.right _), hH.symm (bij.right.right _)⟩)

end

/-! ### Rows -/

/-- The left difference `p(h · y) · p(y)⁻¹`. -/
private def row (G : GroupOps A r) (H : GroupOps B s) (p : A → B) (h y : A) : B :=
  H.mul (p (G.mul h y)) (H.inv (p y))

/-- A value taken at more than half of the places of a row. -/
private def Majority (G : GroupOps A r) (H : GroupOps B s) (p : A → B) (n : Nat) (h : A) (b : B) :
    Prop :=
  Exists fun c => And (HasCount G.eqv (fun y => H.eqv (row G H p h y) b) c)
    (Nat.lt n (Nat.mul 2 c))

/-- No value is taken at more than half of the places of the row. -/
private def Spread (G : GroupOps A r) (H : GroupOps B s) (p : A → B) (n : Nat) (h : A) : Prop :=
  ∀ b c, HasCount G.eqv (fun y => H.eqv (row G H p h y) b) c → Nat.le (Nat.mul 2 c) n

section

variable (hG : G.Laws) (hH : H.Laws) {p : A → B}
  (congr : ∀ a b, G.eqv a b → H.eqv (p a) (p b))
include hG hH congr

private theorem row_congr {h k y z : A} (e : G.eqv h k) (f : G.eqv y z) :
    H.eqv (row G H p h y) (row G H p k z) :=
  hH.mul_congr (congr _ _ (hG.mul_congr e f)) (hH.inv_congr (congr _ _ f))

/-- Two places of the row `h` have equal values exactly when the triple `(h · z, z, y)` is
preserved. -/
private theorem fails_iff (h y z : A) : Iff (Fails G H p ⟨G.mul h y, y, z⟩)
    (Not (H.eqv (row G H p h z) (row G H p h y))) :=
  have source : H.eqv (p (G.heap.tri (G.mul h y) y z)) (p (G.mul h z)) :=
    congr _ _ (hG.mul_congr_left (hG.mul_inv_cancel_right h y) z)
  not_congr ⟨fun agree => mul_right_cancel hH (c := p z)
      (hH.trans (hH.inv_mul_cancel_right _ _) (hH.trans (hH.symm source) agree)),
    fun agree => hH.trans source (hH.trans (hH.symm (hH.inv_mul_cancel_right _ (p z)))
      (hH.mul_congr_left agree (p z)))⟩

/-- Along an involution the left difference turns into its inverse. -/
private theorem row_involution {h : A} (square : G.eqv (G.mul h h) G.one) (y : A) :
    H.eqv (row G H p h (G.mul h y)) (H.inv (row G H p h y)) :=
  hH.trans (hH.mul_congr_left (congr _ _ (hG.trans (hG.symm (hG.mul_assoc h h y))
      (hG.trans (hG.mul_congr_left square y) (hG.one_mul y)))) _)
    (hH.symm (hH.trans (hH.mul_inv_rev _ _)
      (hH.mul_congr_left (hH.symm (hH.eq_inv_of_mul_eq_one (hH.inv_mul (p y)))) _)))

omit congr in
/-- Different elements have different left differences at every place. -/
private theorem row_injective (reflects : ∀ a b, H.eqv (p a) (p b) → G.eqv a b) {h k y : A}
    (e : H.eqv (row G H p h y) (row G H p k y)) : G.eqv h k :=
  mul_right_cancel hG (reflects _ _ (mul_right_cancel hH e))

variable {n : Nat} (hA : HasCard G.eqv n) (dec : ∀ a b : B, Or (H.eqv a b) (Not (H.eqv a b)))
include hA dec

private theorem exists_row_count (h : A) (b : B) :
    Exists (HasCount G.eqv (fun y => H.eqv (row G H p h y) b)) :=
  let ⟨c, _, hc⟩ := HasCard.count hG.equivalence (Q := fun y => H.eqv (row G H p h y) b) hA
    (fun _ _ e f => hH.trans (hH.symm (row_congr hG hH congr (hG.refl h) e)) f)
    (fun _ => dec _ _)
  ⟨c, hc⟩

omit hH congr dec in
/-- Two majority predicates have a common place. -/
private theorem exists_common {P Q : A → Prop} {a b : Nat} (hP : HasCount G.eqv P a)
    (hQ : HasCount G.eqv Q b) (respects : Respects G.eqv Q) (la : Nat.lt n (Nat.mul 2 a))
    (lb : Nat.lt n (Nat.mul 2 b)) : Exists fun y => And (P y) (Q y) :=
  match HasCount.exists_or_forall hG.equivalence hP (Q := Q) (S := fun y => Not (Q y))
      (fun _ _ e no q => no (respects _ _ (hG.symm e) q))
      (fun y _ => hQ.or_not hG.equivalence hA respects y) with
  | .inl h => h
  | .inr no =>
    have total : Nat.le (Nat.add a b) n := HasCount.le_of_imp hG.equivalence
      (HasCount.union hP hQ (fun y _ py qz e => no y py (respects _ _ (hG.symm e) qz))) hA
      (fun _ _ => True.intro)
    have twice : Nat.lt (Nat.add n n) (Nat.mul 2 (Nat.add a b)) :=
      Eq.subst (motive := Nat.lt _) (Nat.mul_add 2 a b).symm (Nat.add_lt_add la lb)
    False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le twice
      (Eq.subst (motive := Nat.le _) (Nat.two_mul n) (Nat.mul_le_mul_left 2 total))))

/-- A row has a majority value or is spread. -/
private theorem majority_or_spread (hB : HasCard H.eqv n) (h : A) :
    Or (Exists (Majority G H p n h)) (Spread G H p n h) :=
  match HasCount.exists_or_forall hH.equivalence hB (Q := Majority G H p n h)
      (S := fun b => ∀ c, HasCount G.eqv (fun y => H.eqv (row G H p h y) b) c →
        Nat.le (Nat.mul 2 c) n)
      (fun _ _ e all c hc => all c (hc.congr (fun _ => ⟨fun f => hH.trans f (hH.symm e),
        fun f => hH.trans f e⟩)))
      (fun b _ =>
        let ⟨c, hc⟩ := exists_row_count hG hH congr hA dec h b
        match Nat.lt_or_ge n (Nat.mul 2 c) with
        | .inl l => .inl ⟨c, hc, l⟩
        | .inr g => .inr (fun _ hc' =>
            Eq.subst (motive := fun t => Nat.le (Nat.mul 2 t) n)
              (HasCount.unique hG.equivalence hc hc') g)) with
  | .inl ⟨b, _, m⟩ => .inl ⟨b, m⟩
  | .inr all => .inr (fun b => all b True.intro)

omit hA dec in
private theorem respects_row (h : A) (b : B) :
    Respects G.eqv (fun y => H.eqv (row G H p h y) b) := fun _ _ e f =>
  hH.trans (hH.symm (row_congr hG hH congr (hG.refl h) e)) f

omit dec in
/-- The majority value of the row of an involution is an involution. -/
private theorem majority_involution (reflects : ∀ a b, H.eqv (p a) (p b) → G.eqv a b) {h : A}
    (hh : G.IsInvolution h) {b : B} (m : Majority G H p n h b) : H.IsInvolution b :=
  let ⟨c, hc, lc⟩ := m
  have back (y : A) : G.eqv (G.mul h (G.mul h y)) y := hG.trans (hG.symm (hG.mul_assoc h h y))
    (hG.trans (hG.mul_congr_left hh.right y) (hG.one_mul y))
  have reflected : HasCount G.eqv (fun y => H.eqv (row G H p h y) (H.inv b)) c :=
    HasCount.image hG.equivalence hc (G.mul h)
      (fun y e => hH.trans (row_involution hG hH congr hh.right y) (hH.inv_congr e))
      (fun _ _ _ _ e => hG.mul_congr_right h e) (fun _ _ _ _ e => hG.mul_left_cancel e)
      (fun y e => ⟨G.mul h y, hH.trans (row_involution hG hH congr hh.right y)
          (hH.trans (hH.inv_congr e) (hH.symm (hH.eq_inv_of_mul_eq_one (hH.inv_mul b)))),
        hG.symm (back y)⟩)
  let ⟨_, e, f⟩ := exists_common hG hA hc reflected
    (respects_row hG hH congr h (H.inv b)) lc lc
  ⟨fun one => hh.left (row_injective hG hH reflects (hH.trans e (hH.trans one
      (hH.symm (hH.trans (hH.mul_congr_left (congr _ _ (hG.one_mul _)) _) (hH.mul_inv _)))))),
    hH.trans (hH.mul_congr_left (hH.trans (hH.symm e) f) b) (hH.inv_mul b)⟩

/-- A row that is spread fails on at least half of its pairs of places. -/
private theorem spread_fails {h : A} (spread : Spread G H p n h) :
    Exists fun c => And (HasCount (Both G.eqv G.eqv)
      (fun t => Fails G H p ⟨G.mul h t.fst, t.fst, t.snd⟩) c)
      (And (Nat.le (Nat.mul n n) (Nat.mul 2 c)) (Nat.le (Nat.mul 2 c) (Nat.mul n (Nat.mul 2 n)))) :=
  let ⟨c, hc, bounds⟩ := HasCount.pairs_of_fibres hG.equivalence hG.equivalence hA
    (Q := fun y z => Fails G H p ⟨G.mul h y, y, z⟩) (k := 2) (low := n) (high := Nat.mul 2 n)
    (fun _ _ _ _ => True.intro)
    (fun y y' z e f => fails_congr hG hH congr ⟨G.mul h y, y, z⟩ ⟨G.mul h y', y', z⟩
      ⟨hG.mul_congr_right h e, e, hG.refl _⟩ f)
    (fun y _ =>
      let ⟨j, k, hj, hk, sum⟩ := HasCount.split hG.equivalence hA
        (respects_row hG hH congr h (row G H p h y)) (fun _ _ => dec _ _)
      have half : Nat.le (Nat.mul 2 j) n := spread _ j
        (hj.congr (fun _ => ⟨fun e => e.right, fun e => ⟨True.intro, e⟩⟩))
      have double : Eq (Nat.add (Nat.mul 2 j) (Nat.mul 2 k)) (Nat.add n n) :=
        (Nat.mul_add 2 j k).symm.trans ((congrArg (Nat.mul 2) sum).trans (Nat.two_mul n))
      ⟨k, hk.congr (fun z => ⟨fun e => (fails_iff hG hH congr h y z).mpr e.right,
          fun f => ⟨True.intro, (fails_iff hG hH congr h y z).mp f⟩⟩),
        Nat.le_of_add_le_add_left (a := n) (Eq.subst (motive := fun t => Nat.le t _) double
          (Nat.add_le_add_right half _)),
        Nat.mul_le_mul_left 2 (Eq.subst (motive := Nat.le k) sum (Nat.le_add_left k j))⟩)
  ⟨c, hc.congr (fun _ => ⟨fun f => f.right, fun f => ⟨True.intro, f⟩⟩), bounds⟩

omit dec in
/-- If a row fails on `c` pairs of places, `n * c ≤ d + d`: a failure in the row makes one of two
triples with an arbitrary first entry fail. -/
private theorem row_le {d : Nat} (hd : HasCount (SameTriple G) (Fails G H p) d) {h : A} {c : Nat}
    (hc : HasCount (Both G.eqv G.eqv)
      (fun t => Fails G H p ⟨G.mul h t.fst, t.fst, t.snd⟩) c)
    (decided : ∀ t, Or (Fails G H p t) (Not (Fails G H p t))) :
    Nat.le (Nat.mul n c) (Nat.add d d) :=
  have cancel (x y z : A) : G.eqv (G.heap.tri x (G.mul h y) (G.mul h z)) (G.heap.tri x y z) :=
    hG.trans (hG.mul_assoc x _ _) (hG.trans (hG.mul_congr_right x
      (hG.trans (hG.mul_congr_left (hG.mul_inv_rev h y) _)
        (hG.trans (hG.mul_assoc _ _ _) (hG.mul_congr_right _ (hG.inv_mul_cancel_left h z)))))
      (hG.symm (hG.mul_assoc x _ _)))
  have moved : HasCount (SameTriple G)
      (fun t => Fails G H p ⟨t.fst, G.mul h t.snd.fst, G.mul h t.snd.snd⟩) d :=
    HasCount.image (tripleEquivalence hG) hd
      (fun t => ⟨t.fst, G.mul (G.inv h) t.snd.fst, G.mul (G.inv h) t.snd.snd⟩)
      (fun t f => fails_congr hG hH congr t _ ⟨hG.refl _, hG.symm (hG.mul_inv_cancel_left h _),
        hG.symm (hG.mul_inv_cancel_left h _)⟩ f)
      (fun _ _ _ _ e => ⟨e.left, hG.mul_congr_right _ e.right.left,
        hG.mul_congr_right _ e.right.right⟩)
      (fun _ _ _ _ e => ⟨e.left, hG.mul_left_cancel e.right.left,
        hG.mul_left_cancel e.right.right⟩)
      (fun t f => ⟨⟨t.fst, G.mul h t.snd.fst, G.mul h t.snd.snd⟩, f, hG.refl _,
        hG.symm (hG.inv_mul_cancel_left h _), hG.symm (hG.inv_mul_cancel_left h _)⟩)
  have all := HasCount.prod hG.equivalence (bothEquivalence hG.equivalence hG.equivalence) hA hc
    (fun _ _ _ _ => True.intro)
  le_of_atMost (tripleEquivalence hG) all (HasAtMost.mono (hd.atMost.union moved.atMost)
    (fun t f => match decided t with
      | .inl g => .inl g
      | .inr agree => .inr (fun agree' => agree (fun one => f.right
          (hH.trans (congr _ _ (hG.trans
              (hG.mul_congr_left (hG.mul_inv_cancel_right h t.snd.fst) t.snd.snd)
              (hG.refl _)))
            (hH.symm (hH.trans (hH.mul_assoc _ _ _) (hH.trans (hH.mul_congr_right _
              (hH.mul_left_cancel (a := p t.fst) (hH.trans (hH.symm (hH.mul_assoc _ _ _))
                (hH.trans (hH.symm one) (hH.trans (congr _ _ (hG.symm (cancel _ _ _)))
                  (hH.trans agree' (hH.mul_assoc _ _ _)))))))
              (hH.mul_inv_cancel_left _ _)))))))))

end

/-! ### The bounds -/

/-- The rows of involutions without a majority value: their number `m` is at least the excess of
the involutions of the source over those of the target, each fails on half of its pairs, and one
of them alone forces a quarter of all triples to fail. -/
private theorem excess (hG : G.Laws) (hH : H.Laws) {p : A → B} {q : B → A}
    (bij : IsBijection G.eqv H.eqv p q) {n a b d : Nat} (hA : HasCard G.eqv n)
    (ha : HasCount G.eqv G.IsInvolution a) (hb : HasCount H.eqv H.IsInvolution b)
    (hd : HasCount (SameTriple G) (Fails G H p) d) :
    Exists fun m => And (Nat.le a (Nat.add m b))
      (And (Nat.le (Nat.mul m (Nat.mul n n)) (Nat.mul 2 d))
        (Nat.lt Nat.zero m → Nat.le (Nat.mul n (Nat.mul n n)) (Nat.mul 4 d))) :=
  have congr := bij.left.left
  have hB : HasCard H.eqv n := hA.of_bijection hG.equivalence hH.equivalence bij
  have dec (x y : B) : Or (H.eqv x y) (Not (H.eqv x y)) :=
    HasCount.rel_or_not hH.equivalence hB True.intro True.intro
  have decided (t) : Or (Fails G H p t) (Not (Fails G H p t)) := match dec _ _ with
    | .inl e => .inr (fun f => f e)
    | .inr f => .inl f
  have respects : Respects G.eqv (Spread G H p n) := fun _ _ e spread x c hc =>
    spread x c (hc.congr (fun _ =>
      have same := row_congr hG hH congr e (hG.refl _)
      ⟨fun f => hH.trans same f, fun f => hH.trans (hH.symm same) f⟩))
  have either (h : A) := majority_or_spread hG hH congr hA dec hB h
  have clash {h : A} {x : B} (m : Majority G H p n h x) (spread : Spread G H p n h) : False :=
    let ⟨c, hc, l⟩ := m
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l (spread x c hc))
  let ⟨m, k, hm, hk, sum⟩ := HasCount.split hG.equivalence ha respects (fun h _ =>
    match either h with
    | .inl ⟨_, m⟩ => .inr (clash m)
    | .inr spread => .inl spread)
  have matched : Nat.le k b := le_of_matching hH.equivalence (Majority G H p n)
    (fun h f => match either h with
      | .inl ⟨x, m⟩ => ⟨x, majority_involution hG hH congr hA
          (fun _ _ => bij.reflects hG.equivalence) f.left m, m⟩
      | .inr spread => False.elim (f.right spread))
    (fun _ h' _ _ _ _ ⟨_, hc, lc⟩ ⟨_, hc', lc'⟩ e =>
      let ⟨_, u, v⟩ := exists_common hG hA hc hc' (respects_row hG hH congr h' _) lc lc'
      row_injective hG hH (fun _ _ => bij.reflects hG.equivalence)
        (hH.trans u (hH.trans e (hH.symm v)))) hk hb.atMost
  let ⟨t, ht, low, _⟩ := HasCount.pairs_of_fibres hG.equivalence
    (bothEquivalence hG.equivalence hG.equivalence) hm
    (Q := fun h t => Fails G H p ⟨G.mul h t.fst, t.fst, t.snd⟩) (k := 2)
    (low := Nat.mul n n) (high := Nat.mul n (Nat.mul 2 n))
    (fun _ _ e f => ⟨⟨fun one => f.left.left (hG.trans e one),
        hG.trans (hG.symm (hG.mul_congr e e)) f.left.right⟩, respects _ _ e f.right⟩)
    (fun h k t e f => fails_congr hG hH congr ⟨G.mul h t.fst, t.fst, t.snd⟩
      ⟨G.mul k t.fst, t.fst, t.snd⟩ ⟨hG.mul_congr_left e _, hG.refl _, hG.refl _⟩ f)
    (fun _ f => spread_fails hG hH congr hA dec f.right)
  have inside : Nat.le t d := HasCount.le_of_injective (tripleEquivalence hG)
    (fun t => ⟨G.mul t.fst t.snd.fst, t.snd⟩) (fun _ f => f.right)
    (fun _ y _ _ e => ⟨mul_right_cancel hG (hG.trans e.left
      (hG.mul_congr_right y.fst (hG.symm e.right.left))), e.right⟩) ht hd
  ⟨m, Eq.subst (motive := fun x => Nat.le x (Nat.add m b)) sum (Nat.add_le_add_left matched m),
    Nat.le_trans low (Nat.mul_le_mul_left 2 inside), fun pos =>
      let ⟨_, f⟩ := hm.pos_iff.mp pos
      let ⟨c, hc, half, _⟩ := spread_fails hG hH congr hA dec f.right
      have upper := row_le hG hH congr hA hd hc decided
      Nat.le_trans (Nat.mul_le_mul_left n half)
        (Eq.subst (motive := fun x => Nat.le x (Nat.mul 4 d)) (Nat.mul_left_comm 2 n c)
          (Eq.subst (motive := Nat.le _) (Nat.mul_assoc 2 2 d).symm
            (Nat.mul_le_mul_left 2 (Eq.subst (motive := Nat.le _) (Nat.two_mul d).symm upper))))⟩

/-- **The gap between the numbers of involutions bounds the failures.** Let `p` be a bijection,
with inverse `q`, from a group with `n` elements onto a second group, let the groups have `a` and
`b` involutions, and let `p(x · y⁻¹ · z) = p(x) · p(y)⁻¹ · p(z)` fail on `d` triples. Then
`|a - b| * n ^ 2 ≤ 2 * d`. The absolute difference is written `(a - b) + (b - a)` with truncated
subtraction, in which one summand is zero. No equality test is assumed on either group. -/
theorem heap_discrepancy_involution_gap (hG : G.Laws) (hH : H.Laws) {p : A → B} {q : B → A}
    (bij : IsBijection G.eqv H.eqv p q) {n a b d : Nat} (hA : HasCard G.eqv n)
    (ha : HasCount G.eqv G.IsInvolution a) (hb : HasCount H.eqv H.IsInvolution b)
    (hd : HasCount (SameTriple G) (Fails G H p) d) :
    Nat.le (Nat.mul (Nat.add (Nat.sub a b) (Nat.sub b a)) (Nat.pow n 2)) (Nat.mul 2 d) :=
  have square : Eq (Nat.mul n n) (Nat.pow n 2) := (Nat.pow_two n).symm
  have bound {a b m : Nat} (excess : Nat.le a (Nat.add m b))
      (rows : Nat.le (Nat.mul m (Nat.mul n n)) (Nat.mul 2 d)) (le : Nat.le b a) :
      Nat.le (Nat.mul (Nat.add (Nat.sub a b) (Nat.sub b a)) (Nat.pow n 2)) (Nat.mul 2 d) :=
    Eq.subst (motive := fun t => Nat.le (Nat.mul _ t) _) square
      (Eq.subst (motive := fun t => Nat.le (Nat.mul (Nat.add (Nat.sub a b) t) _) _)
        (Nat.sub_eq_zero_of_le le).symm
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_of_le_add excess)) rows))
  match Nat.le_total b a with
  | .inl le => let ⟨_, more, rows, _⟩ := excess hG hH bij hA ha hb hd; bound more rows le
  | .inr le =>
    let ⟨_, more, rows, _⟩ := excess hH hG bij.inverse
      (hA.of_bijection hG.equivalence hH.equivalence bij) hb ha (count_inverse hG hH bij hd)
    Eq.subst (motive := fun t => Nat.le (Nat.mul t _) _) (Nat.add_comm _ _) (bound more rows le)

/-- **Groups with different numbers of involutions disagree on a quarter of all triples.** Let
`p` be a bijection, with inverse `q`, from a group with `n` elements onto a group with a different
number of involutions, and let `p(x · y⁻¹ · z) = p(x) · p(y)⁻¹ · p(z)` fail on `d` triples. Then
`n ^ 3 ≤ 4 * d`. No equality test is assumed on either group. -/
theorem heap_discrepancy_quarter (hG : G.Laws) (hH : H.Laws) {p : A → B} {q : B → A}
    (bij : IsBijection G.eqv H.eqv p q) {n a b d : Nat} (hA : HasCard G.eqv n)
    (ha : HasCount G.eqv G.IsInvolution a) (hb : HasCount H.eqv H.IsInvolution b)
    (hd : HasCount (SameTriple G) (Fails G H p) d) (different : Not (Eq a b)) :
    Nat.le (Nat.pow n 3) (Nat.mul 4 d) :=
  have cube : Eq (Nat.mul n (Nat.mul n n)) (Nat.pow n 3) :=
    (Nat.mul_comm n _).trans (congrArg (fun t => Nat.mul t n) (Nat.pow_two n).symm)
  have positive {a b m : Nat} (excess : Nat.le a (Nat.add m b)) (l : Nat.lt b a) :
      Nat.lt Nat.zero m :=
    match Nat.eq_zero_or_pos m with
    | .inr pos => pos
    | .inl z => False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le l
        (Eq.subst (motive := Nat.le a) (Nat.zero_add b)
          (Eq.subst (motive := fun t => Nat.le a (Nat.add t b)) z excess))))
  Eq.subst (motive := fun t => Nat.le t _) cube (match Nat.lt_or_ge b a with
    | .inl l => let ⟨_, more, _, quarter⟩ := excess hG hH bij hA ha hb hd
      quarter (positive more l)
    | .inr g =>
      let ⟨_, more, _, quarter⟩ := excess hH hG bij.inverse
        (hA.of_bijection hG.equivalence hH.equivalence bij) hb ha (count_inverse hG hH bij hd)
      quarter (positive more (Nat.lt_of_le_of_ne g different)))

/-- The numbers in the two bounds exist: a finite group has a number of involutions, at most its
order. -/
theorem exists_involution_count (hG : G.Laws) {n : Nat} (hA : HasCard G.eqv n) :
    Exists fun a => And (Nat.le a n) (HasCount G.eqv G.IsInvolution a) :=
  have dec (x y : A) : Or (G.eqv x y) (Not (G.eqv x y)) :=
    HasCount.rel_or_not hG.equivalence hA True.intro True.intro
  HasCard.count hG.equivalence hA
    (fun _ _ e f => ⟨fun one => f.left (hG.trans e one),
      hG.trans (hG.symm (hG.mul_congr e e)) f.right⟩)
    (fun x => match dec x G.one, dec (G.mul x x) G.one with
      | .inl one, _ => .inr (fun f => f.left one)
      | .inr other, .inl square => .inl ⟨other, square⟩
      | .inr _, .inr no => .inr (fun f => no f.right))

/-- The numbers in the two bounds exist: a map between finite groups that respects the
comparisons fails on some number of triples, at most `n * (n * n)`. -/
theorem exists_failure_count (hG : G.Laws) (hH : H.Laws) {p : A → B}
    (congr : ∀ a b, G.eqv a b → H.eqv (p a) (p b)) {n m : Nat} (hA : HasCard G.eqv n)
    (hB : HasCard H.eqv m) : Exists fun d => And (Nat.le d (Nat.mul n (Nat.mul n n)))
      (HasCount (SameTriple G) (Fails G H p) d) :=
  HasCard.count (tripleEquivalence hG)
    (HasCard.prod hG.equivalence (bothEquivalence hG.equivalence hG.equivalence) hA
      (HasCard.prod hG.equivalence hG.equivalence hA hA))
    (fails_congr hG hH congr)
    (fun _ => match HasCount.rel_or_not hH.equivalence hB True.intro True.intro with
      | .inl e => .inr (fun f => f e)
      | .inr f => .inl f)

end HeapDiscrepancy
end Omega
