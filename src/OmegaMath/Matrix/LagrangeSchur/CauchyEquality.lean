/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.Gram
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

The case of equality in the Cauchy–Schwarz inequality for finite sequences: all minors vanish, or
equivalently the two vectors are linearly dependent.
-/

noncomputable section

@[expose] public section

namespace Omega.LagrangeSchur

/-- A relation holding between the entries at any two positions `i < j` of the sequence. -/
def Sequence.AllPairs {α : Type} (p : α → α → Prop) (xs : Sequence α) : Prop :=
  Sequence.rec (motive := fun _ => Prop) True
    (fun x tail rest => And (Sequence.All (p (x .false)) tail) rest) xs

/-- A commutative ring without zero divisors, with decidable vanishing, and with a predicate
`P` containing all squares, closed under sums, such that a vanishing sum of two members of `P`
has vanishing summands. -/
structure SquareDomain {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
    (P : A → Prop) : Prop where
  laws : r.Laws
  zero_mem : P r.zero
  square_mem : ∀ a, P (r.square a)
  add_mem : ∀ a b, P a → P b → P (r.add a b)
  split : ∀ a b, P a → P b → r.eqv (r.add a b) r.zero → And (r.eqv a r.zero) (r.eqv b r.zero)
  domain : ∀ a b, r.eqv (r.mul a b) r.zero → Or (r.eqv a r.zero) (r.eqv b r.zero)
  decide : ∀ a, Or (r.eqv a r.zero) (Not (r.eqv a r.zero))
  nontrivial : Not (r.eqv r.one r.zero)

namespace SquareDomain

variable {A : Type} {relation : A → A → Prop} {r : CommRingOps A relation} {P : A → Prop}

/-- The products `uᵢvⱼ` and `uⱼvᵢ` agree at two positions. -/
def Proportional (r : CommRingOps A relation) (p q : CoordinatePair A) : Prop :=
  r.eqv (r.mul p.u q.v) (r.mul q.u p.v)

/-- Some pair of scalars `(s, t)`, not both zero, satisfies `s uᵢ = t vᵢ` at every position. -/
def Dependent (r : CommRingOps A relation) (xs : Sequence (CoordinatePair A)) : Prop :=
  Exists fun s : A => Exists fun t : A => And (Not (And (r.eqv s r.zero) (r.eqv t r.zero)))
    (xs.All (fun p => r.eqv (r.mul s p.u) (r.mul t p.v)))

variable (h : SquareDomain r P)
include h

private theorem sub_zero_iff (a b : A) : Iff (r.eqv (r.sub a b) r.zero) (r.eqv a b) :=
  let law := h.laws
  Iff.intro
    (fun e => law.trans (law.symm (law.neg_neg a))
      (law.trans (law.neg_congr (law.symm (law.eq_neg_of_add_eq_zero e))) (law.neg_neg b)))
    (fun e => law.trans (law.sub_congr e (law.refl b)) (law.add_neg b))

private theorem minor_iff (p q : CoordinatePair A) :
    Iff (r.eqv (r.square (minor r p q)) r.zero) (Proportional r p q) :=
  have test := h.sub_zero_iff (r.mul p.u q.v) (r.mul q.u p.v)
  Iff.intro (fun e => test.mp ((h.domain _ _ e).elim (fun e => e) (fun e => e)))
    (fun e => h.laws.trans (h.laws.mul_congr (test.mpr e) (h.laws.refl (minor r p q)))
      (h.laws.zero_mul (minor r p q)))

private theorem row_iff (p : CoordinatePair A) (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (xs.sum r.zero r.add (fun q => r.square (minor r p q))) r.zero)
      (xs.All (Proportional r p)) :=
  let f := fun q => r.square (minor r p q)
  Sequence.rec (motive := fun xs =>
      Iff (r.eqv (Sequence.sum r.zero r.add f xs) r.zero) (Sequence.All (Proportional r p) xs))
    (Iff.intro (fun _ => True.intro) (fun _ => h.laws.refl r.zero))
    (fun x tail ih =>
      let q := x .false
      have tailMem : P (Sequence.sum r.zero r.add f tail) :=
        Sequence.sum_closed r P h.zero_mem h.add_mem f tail
          (Sequence.all_of_forall (fun q => P (f q)) (fun q => h.square_mem (minor r p q)) tail)
      Iff.intro
        (fun e =>
          have parts := h.split _ _ (h.square_mem (minor r p q)) tailMem e
          And.intro ((h.minor_iff p q).mp parts.left) (ih.mp parts.right))
        (fun e => h.laws.trans
          (h.laws.add_congr ((h.minor_iff p q).mpr e.left) (ih.mpr e.right))
          (h.laws.add_zero r.zero))) xs

private theorem pairs_iff (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (minorSquares r xs) r.zero) (xs.AllPairs (Proportional r)) :=
  let f := fun p q => r.square (minor r p q)
  Sequence.rec (motive := fun xs =>
      Iff (r.eqv (minorSquares r xs) r.zero) (Sequence.AllPairs (Proportional r) xs))
    (Iff.intro (fun _ => True.intro) (fun _ => h.laws.refl r.zero))
    (fun x tail ih =>
      let p := x .false
      have rowMem : P (Sequence.sum r.zero r.add (f p) tail) :=
        Sequence.sum_closed r P h.zero_mem h.add_mem (f p) tail
          (Sequence.all_of_forall (fun q => P (f p q)) (fun q => h.square_mem (minor r p q)) tail)
      have tailMem : P (minorSquares r tail) :=
        Sequence.sum_pairs_closed r P h.zero_mem h.add_mem f
          (fun p q => h.square_mem (minor r p q)) tail
      Iff.intro
        (fun e =>
          have parts := h.split _ _ rowMem tailMem e
          And.intro ((h.row_iff p tail).mp parts.left) (ih.mp parts.right))
        (fun e => h.laws.trans
          (h.laws.add_congr ((h.row_iff p tail).mpr e.left) (ih.mpr e.right))
          (h.laws.add_zero r.zero))) xs

/-- The two by two Gram determinant of a pair of vectors vanishes exactly when `uᵢvⱼ = uⱼvᵢ` for
all positions `i < j`. -/
theorem gramDet_eq_zero_iff (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (gramDet r xs) r.zero) (xs.AllPairs (Proportional r)) :=
  have same := lagrange_gram r h.laws xs
  have pairs := h.pairs_iff xs
  Iff.intro (fun e => pairs.mp (h.laws.trans (h.laws.symm same) e))
    (fun e => h.laws.trans same (pairs.mpr e))

open Polynomial

private theorem dependent_head (s t : A)
    (hst : Not (And (r.eqv s r.zero) (r.eqv t r.zero))) (p q : CoordinatePair A)
    (hp : r.eqv (r.mul s p.u) (r.mul t p.v)) (hq : r.eqv (r.mul s q.u) (r.mul t q.v)) :
    Proportional r p q :=
  let law := h.laws
  let m := minor r p q
  let vars := Variables.cons s (.cons t (.cons p.u (.cons p.v (.cons q.u (.cons q.v
    (Variables.nil r))))))
  let m' := (e2.mul e5).sub (e4.mul e3)
  have hs : r.eqv (r.mul s m) r.zero :=
    law.trans (prove r law vars (e0.mul m') (((e0.mul e2).mul e5).sub ((e0.mul e4).mul e3)) rfl)
      (law.trans (law.sub_congr (law.mul_congr hp (law.refl q.v)) (law.mul_congr hq (law.refl p.v)))
        (prove r law vars (((e1.mul e3).mul e5).sub ((e1.mul e5).mul e3)) .zero rfl))
  have ht : r.eqv (r.mul t m) r.zero :=
    law.trans (prove r law vars (e1.mul m') ((e2.mul (e1.mul e5)).sub (e4.mul (e1.mul e3))) rfl)
      (law.trans (law.sub_congr (law.mul_congr (law.refl p.u) (law.symm hq))
          (law.mul_congr (law.refl q.u) (law.symm hp)))
        (prove r law vars ((e2.mul (e0.mul e4)).sub (e4.mul (e0.mul e2))) .zero rfl))
  (h.sub_zero_iff _ _).mp ((h.domain s m hs).elim
    (fun s0 => (h.domain t m ht).elim (fun t0 => False.elim (hst (And.intro s0 t0))) (fun e => e))
    (fun e => e))

private theorem pairs_of_dependent (s t : A)
    (hst : Not (And (r.eqv s r.zero) (r.eqv t r.zero))) (xs : Sequence (CoordinatePair A)) :
    xs.All (fun p => r.eqv (r.mul s p.u) (r.mul t p.v)) → xs.AllPairs (Proportional r) :=
  let Q := fun p : CoordinatePair A => r.eqv (r.mul s p.u) (r.mul t p.v)
  Sequence.rec (motive := fun xs => Sequence.All Q xs → Sequence.AllPairs (Proportional r) xs)
    (fun _ => True.intro)
    (fun x tail ih e => And.intro
      (Sequence.all_imp Q (Proportional r (x .false))
        (fun q hq => h.dependent_head s t hst (x .false) q e.left hq) tail e.right)
      (ih e.right)) xs

private theorem dependent_of_pairs (xs : Sequence (CoordinatePair A)) :
    xs.AllPairs (Proportional r) → Dependent r xs :=
  let law := h.laws
  Sequence.rec (motive := fun xs => Sequence.AllPairs (Proportional r) xs → Dependent r xs)
    (fun _ => Exists.intro r.one (Exists.intro r.zero
      (And.intro (fun e => h.nontrivial e.left) True.intro)))
    (fun x tail ih e =>
      let p := x .false
      have pivot : Not (And (r.eqv p.v r.zero) (r.eqv p.u r.zero)) →
          Dependent r (.consFn x tail) := fun hp =>
        Exists.intro p.v (Exists.intro p.u (And.intro hp (And.intro (law.mul_comm p.v p.u)
          (Sequence.all_imp (Proportional r p)
            (fun q => r.eqv (r.mul p.v q.u) (r.mul p.u q.v))
            (fun q hq => law.trans (law.mul_comm p.v q.u) (law.symm hq)) tail e.left))))
      (h.decide p.v).elim
        (fun hv => (h.decide p.u).elim
          (fun hu => (ih e.right).elim (fun s hs => hs.elim (fun t ht =>
            Exists.intro s (Exists.intro t (And.intro ht.left (And.intro
              (law.trans (law.trans (law.mul_congr (law.refl s) hu) (law.mul_zero s))
                (law.symm (law.trans (law.mul_congr (law.refl t) hv) (law.mul_zero t))))
              ht.right))))))
          (fun hu => pivot (fun e => hu e.right)))
        (fun hv => pivot (fun e => hv e.left))) xs

/-- The two by two Gram determinant of a pair of vectors vanishes exactly when the vectors are
linearly dependent. -/
theorem gramDet_eq_zero_iff_dependent (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (gramDet r xs) r.zero) (Dependent r xs) :=
  have pairs := h.gramDet_eq_zero_iff xs
  Iff.intro (fun e => h.dependent_of_pairs xs (pairs.mp e))
    (fun e => pairs.mpr (e.elim (fun s hs => hs.elim (fun t ht =>
      h.pairs_of_dependent s t ht.left xs ht.right))))

/-- Equality holds in Cauchy–Schwarz exactly when all minors vanish. -/
theorem cauchy_schwarz_eq_iff (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (r.square (sumUV r xs)) (r.mul (sumU2 r xs) (sumV2 r xs)))
      (xs.AllPairs (Proportional r)) :=
  have test := h.sub_zero_iff (r.mul (sumU2 r xs) (sumV2 r xs)) (r.square (sumUV r xs))
  have pairs := h.gramDet_eq_zero_iff xs
  Iff.intro (fun e => pairs.mp (test.mpr (h.laws.symm e)))
    (fun e => h.laws.symm (test.mp (pairs.mpr e)))

/-- Equality holds in Cauchy–Schwarz exactly when the two vectors are linearly dependent. -/
theorem cauchy_schwarz_eq_iff_dependent (xs : Sequence (CoordinatePair A)) :
    Iff (r.eqv (r.square (sumUV r xs)) (r.mul (sumU2 r xs) (sumV2 r xs))) (Dependent r xs) :=
  have minors := h.cauchy_schwarz_eq_iff xs
  have first := h.gramDet_eq_zero_iff xs
  have second := h.gramDet_eq_zero_iff_dependent xs
  Iff.intro (fun e => second.mp (first.mpr (minors.mp e)))
    (fun e => minors.mpr (first.mp (second.mpr e)))

end SquareDomain

private theorem int_split (a b : Int) (ha : Int.NonNeg a) (hb : Int.NonNeg b)
    (e : Eq (a.add b) Int.zero) : And (Eq a Int.zero) (Eq b Int.zero) :=
  (Int.nonneg_def.mp ha).elim (fun m hm => (Int.nonneg_def.mp hb).elim (fun n hn =>
    have sum : Eq (m.add n) Nat.zero :=
      Int.ofNat_inj.mp ((Eq.map₂ Int.add hm hn).symm.trans e)
    have parts := Nat.eq_zero_of_add_eq_zero sum
    And.intro (hm.trans (congrArg Int.ofNat parts.left))
      (hn.trans (congrArg Int.ofNat parts.right))))

/-- The integers with their nonnegative elements satisfy the hypotheses of the equality case. -/
theorem int_square_domain : SquareDomain intRing Int.NonNeg where
  laws := intRingLaws
  zero_mem := Int.NonNeg.mk Nat.zero
  square_mem := Int.square_nonneg
  add_mem := int_nonneg_add
  split := int_split
  domain := fun _ _ => Int.mul_eq_zero.mp
  decide := Int.eq_zero_or_ne_zero
  nontrivial := Int.ofNat_succ_ne_zero Nat.zero

open FiniteRatio in
/-- The rational numbers with their nonnegative elements satisfy the hypotheses of the equality
case. -/
theorem rational_square_domain : SquareDomain rationalRing (Le zero) where
  laws := rationalRingLaws
  zero_mem := le_refl zero
  square_mem := fun a => zero_le_iff_num_nonneg.mpr (ratio_nonneg_square a)
  add_mem := fun a b ha hb => le_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl (a.add b)) (add_le_add ha hb)
  split := fun a b ha hb e =>
    have bound := fun x y (hy : Le zero y) (e : (x.add y).Equivalent zero) =>
      le_congr (rationalRingLaws.add_zero x) e (add_le_add_left hy x)
    And.intro (le_antisymm (bound a b hb e) ha)
      (le_antisymm (bound b a ha (rationalRingLaws.trans (rationalRingLaws.add_comm b a) e)) hb)
  domain := fun _ _ => mul_eq_zero_iff.mp
  decide := fun a => equivalent_or_not a zero
  nontrivial := ne_zero_of_pos zero_lt_one

/-- For rational vectors of any finite length, `⟨u,v⟩² = ⟨u,u⟩⟨v,v⟩` exactly when
`uᵢvⱼ = uⱼvᵢ` for all positions `i < j`. -/
theorem rational_cauchy_schwarz_eq_iff (xs : Sequence (CoordinatePair FiniteRatio)) :
    Iff ((FiniteRatio.square (sumUV rationalRing xs)).Equivalent
        ((sumU2 rationalRing xs).mul (sumV2 rationalRing xs)))
      (xs.AllPairs (fun p q => (p.u.mul q.v).Equivalent (q.u.mul p.v))) :=
  rational_square_domain.cauchy_schwarz_eq_iff xs

/-- For rational vectors of any finite length, `⟨u,v⟩² = ⟨u,u⟩⟨v,v⟩` exactly when `s u = t v` for
some rational `s`, `t` that are not both zero. -/
theorem rational_cauchy_schwarz_eq_iff_dependent
    (xs : Sequence (CoordinatePair FiniteRatio)) :
    Iff ((FiniteRatio.square (sumUV rationalRing xs)).Equivalent
        ((sumU2 rationalRing xs).mul (sumV2 rationalRing xs)))
      (Exists fun s : FiniteRatio => Exists fun t : FiniteRatio =>
        And (Not (And (s.Equivalent FiniteRatio.zero) (t.Equivalent FiniteRatio.zero)))
          (xs.All (fun p => (s.mul p.u).Equivalent (t.mul p.v)))) :=
  rational_square_domain.cauchy_schwarz_eq_iff_dependent xs

end Omega.LagrangeSchur
