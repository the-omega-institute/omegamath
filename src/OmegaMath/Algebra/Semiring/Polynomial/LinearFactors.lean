/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Ring.Comaximal
public import OmegaMath.Algebra.Semiring.Polynomial.Ring

/-!
Omega original.

Products of linear factors `X - c` over a commutative ring. The coefficients of such a product are,
up to sign, the elementary symmetric functions of the members `c`.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open CommRingOps (Divides Comaximal)

variable {A : Type} {relation : A → A → Prop} {R : CommSemiringOps A relation}
variable {B : Type} {relation' : B → B → Prop} (r : CommRingOps B relation')

private def vars (a b c d e g h i : B) : Variables B :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons g (.cons h (.cons i (.nil r))))))))

/-- The polynomial `X - c`. -/
def linear (c : B) : List B := List.cons (r.neg c) (List.cons r.one List.nil)

/-- The product `(X - c₁) ... (X - cₙ)` for a list `[c₁, ..., cₙ]`. -/
def rootProduct (L : List B) : List B :=
  List.rec (motive := fun _ => List B) (polyRing r).one
    (fun c _ rest => (polyRing r).mul (linear r c) rest) L

/-- The elementary symmetric function of degree `j` of the members of a list: the sum of the
products over all choices of `j` places. -/
def elementarySymmetric (L : List B) (j : Nat) : B :=
  List.rec (motive := fun _ => Nat → B)
    (fun j => Nat.rec (motive := fun _ => B) r.one (fun _ _ => r.zero) j)
    (fun c _ rest j => Nat.rec (motive := fun _ => B) r.one
      (fun j _ => r.add (rest j.succ) (r.mul c (rest j))) j) L j

/-- The sum of the members of a list. -/
def memberSum (L : List B) : B :=
  List.rec (motive := fun _ => B) r.zero (fun c _ rest => r.add c rest) L

/-- The product of the members of a list. -/
def memberProduct (L : List B) : B :=
  List.rec (motive := fun _ => B) r.one (fun c _ rest => r.mul c rest) L

/-- The sum of `m` times `c` over a list of pairs `(c, m)`. -/
def weightedSum (L : List (Prod B Nat)) : B :=
  List.rec (motive := fun _ => B) r.zero
    (fun a _ rest => r.add (r.toCommSemiringOps.nsmul a.snd a.fst) rest) L

/-- The list with the member `c` repeated `m` times before `L`. -/
def repeated (c : B) (m : Nat) (L : List B) : List B :=
  Nat.rec (motive := fun _ => List B) L (fun _ rest => List.cons c rest) m

/-- The list in which every `c` from a list of pairs `(c, m)` is repeated `m` times. -/
def withMultiplicity (L : List (Prod B Nat)) : List B :=
  List.rec (motive := fun _ => List B) List.nil (fun a _ rest => repeated a.fst a.snd rest) L

/-- The number of members of `withMultiplicity L`. -/
def totalMultiplicity (L : List (Prod B Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun a _ rest => a.snd.add rest) L

/-- The polynomial has the degree `n` and the highest coefficient one. -/
structure IsMonic (p : List B) (n : Nat) : Prop where
  top : r.eqv (coeff r.toCommSemiringOps p n) r.one
  above : ∀ k, Nat.lt n k → r.eqv (coeff r.toCommSemiringOps p k) r.zero

/-! ### Repeated members -/

/-- Repeating a member `m` times adds `m` to the length. -/
theorem length_repeated (c : B) (m : Nat) (L : List B) :
    Eq (repeated c m L).length (m.add L.length) :=
  Nat.rec (motive := fun m => Eq (repeated c m L).length (m.add L.length))
    (Nat.zero_add L.length).symm
    (fun m ih => (congrArg Nat.succ ih).trans (Nat.succ_add m L.length).symm) m

/-- The length of the list with repetitions is the sum of the multiplicities. -/
theorem length_withMultiplicity (L : List (Prod B Nat)) :
    Eq (withMultiplicity L).length (totalMultiplicity L) :=
  List.rec (motive := fun L => Eq (withMultiplicity L).length (totalMultiplicity L)) rfl
    (fun a L ih => (length_repeated a.fst a.snd (withMultiplicity L)).trans
      (congrArg (Nat.add a.snd) ih)) L

variable {r} (law : r.Laws)
include law

/-! ### Coefficients of products of linear factors -/

/-- The constant coefficient of `(X - c) p`. -/
theorem coeff_linear_mul_zero (c : B) (p : List B) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) p) Nat.zero)
      (r.neg (r.mul c (coeff r.toCommSemiringOps p Nat.zero))) :=
  let s := law.toCommSemiringLaws
  s.trans (coeff_add s (smul r.toCommSemiringOps (r.neg c) p) _ Nat.zero)
    (s.trans (law.add_zero _) (s.trans (coeff_smul s (r.neg c) p Nat.zero) (law.neg_mul c _)))

/-- The coefficient of degree `k + 1` of `(X - c) p`. -/
theorem coeff_linear_mul_succ (c : B) (p : List B) (k : Nat) :
    r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) p) k.succ)
      (r.sub (coeff r.toCommSemiringOps p k)
        (r.mul c (coeff r.toCommSemiringOps p k.succ))) :=
  let s := law.toCommSemiringLaws
  s.trans (coeff_add s (smul r.toCommSemiringOps (r.neg c) p) _ k.succ)
    (s.trans (s.add_congr (s.trans (coeff_smul s (r.neg c) p k.succ) (law.neg_mul c _))
      ((polyRingLaws law).one_mul p k)) (s.add_comm _ _))

/-- The polynomial one has the degree zero and the highest coefficient one. -/
theorem IsMonic.one : IsMonic r (polyRing r).one Nat.zero :=
  IsMonic.mk (law.refl r.one) (fun k => Nat.rec (motive := fun k => Nat.lt Nat.zero k →
      r.eqv (coeff r.toCommSemiringOps (polyRing r).one k) r.zero)
    (fun h => False.elim (Nat.lt_irrefl Nat.zero h)) (fun _ _ _ => law.refl r.zero) k)

/-- A factor `X - c` raises the degree by one and keeps the highest coefficient one. -/
theorem IsMonic.linear_mul {p : List B} {n : Nat} (h : IsMonic r p n) (c : B) :
    IsMonic r ((polyRing r).mul (linear r c) p) n.succ :=
  IsMonic.mk
    (law.trans (coeff_linear_mul_succ law c p n) (proveOf₂ law
      (vars r (coeff r.toCommSemiringOps p n) c (coeff r.toCommSemiringOps p n.succ) c c c c c)
      (e0.sub (e1.mul e2)) .one .one e0 .one e1.neg e2 .zero h.top
      (h.above n.succ (Nat.le_refl n.succ)) rfl))
    (fun k => Nat.rec (motive := fun k => Nat.lt n.succ k →
        r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) p) k) r.zero)
      (fun l => False.elim (Nat.not_succ_le_zero _ l))
      (fun k _ l =>
        have below := Nat.le_of_succ_le_succ l
        law.trans (coeff_linear_mul_succ law c p k) (proveOf₂ law
          (vars r (coeff r.toCommSemiringOps p k) c (coeff r.toCommSemiringOps p k.succ) c c c c c)
          (e0.sub (e1.mul e2)) .zero .one e0 .zero e1.neg e2 .zero (h.above k below)
          (h.above k.succ (Nat.le_succ_of_le below)) rfl)) k)

/-- The product of `n` linear factors has the degree `n` and the highest coefficient one. -/
theorem isMonic_rootProduct (L : List B) : IsMonic r (rootProduct r L) L.length :=
  List.rec (motive := fun L => IsMonic r (rootProduct r L) L.length) (IsMonic.one law)
    (fun c _ ih => ih.linear_mul law c) L

/-- There is no choice of more places than the list has. -/
theorem elementarySymmetric_eq_zero (L : List B) : ∀ j, Nat.lt L.length j →
    r.eqv (elementarySymmetric r L j) r.zero :=
  let s := law.toCommSemiringLaws
  List.rec (motive := fun L => ∀ j, Nat.lt L.length j → r.eqv (elementarySymmetric r L j) r.zero)
    (fun j => Nat.rec (motive := fun j => Nat.lt Nat.zero j →
        r.eqv (elementarySymmetric r List.nil j) r.zero)
      (fun h => False.elim (Nat.lt_irrefl Nat.zero h)) (fun _ _ _ => law.refl r.zero) j)
    (fun c L ih j => Nat.rec (motive := fun j => Nat.lt L.length.succ j →
        r.eqv (elementarySymmetric r (List.cons c L) j) r.zero)
      (fun h => False.elim (Nat.not_succ_le_zero _ h))
      (fun j _ h =>
        have below := Nat.le_of_succ_le_succ h
        s.add_eq_zero (ih j.succ (Nat.le_succ_of_le below))
          (s.mul_of_right_zero c (ih j below))) j) L

/-- The elementary symmetric function of degree zero is one. -/
theorem elementarySymmetric_zero (L : List B) : r.eqv (elementarySymmetric r L Nat.zero) r.one :=
  List.rec (motive := fun L => r.eqv (elementarySymmetric r L Nat.zero) r.one) (law.refl r.one)
    (fun _ _ _ => law.refl r.one) L

/-- The elementary symmetric function of degree one is the sum. -/
theorem elementarySymmetric_one (L : List B) :
    r.eqv (elementarySymmetric r L Nat.zero.succ) (memberSum r L) :=
  List.rec (motive := fun L => r.eqv (elementarySymmetric r L Nat.zero.succ) (memberSum r L))
    (law.refl r.zero)
    (fun c L ih => law.trans (law.add_comm _ _) (law.add_congr
      (law.trans (law.mul_congr (law.refl c) (elementarySymmetric_zero law L))
        (law.mul_one c)) ih)) L

/-- The elementary symmetric function of the degree of the length is the product. -/
theorem elementarySymmetric_length (L : List B) :
    r.eqv (elementarySymmetric r L L.length) (memberProduct r L) :=
  let s := law.toCommSemiringLaws
  List.rec (motive := fun L => r.eqv (elementarySymmetric r L L.length) (memberProduct r L))
    (law.refl r.one)
    (fun c L ih => law.trans (s.add_of_left_zero
        (elementarySymmetric_eq_zero law L L.length.succ (Nat.le_refl _)) _)
      (law.mul_congr (law.refl c) ih)) L

/-- The sum of a list with repetitions is the sum of the multiples. -/
theorem memberSum_withMultiplicity (L : List (Prod B Nat)) :
    r.eqv (memberSum r (withMultiplicity L)) (weightedSum r L) :=
  let s := law.toCommSemiringLaws
  have many (c : B) (m : Nat) (K : List B) : r.eqv (memberSum r (repeated c m K))
      (r.add (r.toCommSemiringOps.nsmul m c) (memberSum r K)) :=
    Nat.rec (motive := fun m => r.eqv (memberSum r (repeated c m K))
        (r.add (r.toCommSemiringOps.nsmul m c) (memberSum r K)))
      (law.symm (law.zero_add _))
      (fun _ ih => law.trans (law.add_congr (law.refl c) ih)
        (law.trans (law.symm (law.add_assoc c _ _))
          (law.add_congr (s.add_comm c _) (law.refl _)))) m
  List.rec (motive := fun L => r.eqv (memberSum r (withMultiplicity L)) (weightedSum r L))
    (law.refl r.zero)
    (fun a L ih => law.trans (many a.fst a.snd (withMultiplicity L))
      (law.add_congr (law.refl _) ih)) L

/-- **Coefficients and roots.** The coefficient of degree `k` of `(X - c₁) ... (X - cₙ)` is
`(-1) ^ j` times the elementary symmetric function of degree `j = n - k` of `c₁, ..., cₙ`. -/
theorem coeff_rootProduct (L : List B) : ∀ k j, Eq (Nat.add k j) L.length →
    r.eqv (coeff r.toCommSemiringOps (rootProduct r L) k)
      (r.mul (r.toCommSemiringOps.pow (r.neg r.one) j) (elementarySymmetric r L j)) :=
  let sign := r.toCommSemiringOps.pow (r.neg r.one)
  List.rec (motive := fun L => ∀ k j, Eq (Nat.add k j) L.length →
      r.eqv (coeff r.toCommSemiringOps (rootProduct r L) k)
        (r.mul (sign j) (elementarySymmetric r L j)))
    (fun k j => Nat.rec (motive := fun j => Eq (Nat.add k j) Nat.zero →
        r.eqv (coeff r.toCommSemiringOps (rootProduct r List.nil) k)
          (r.mul (sign j) (elementarySymmetric r List.nil j)))
      (fun e => Eq.subst (motive := fun k => r.eqv
          (coeff r.toCommSemiringOps (rootProduct r List.nil) k) (r.mul r.one r.one))
        (show Eq k Nat.zero from e).symm (law.symm (law.mul_one r.one)))
      (fun j _ e => False.elim (Nat.succ_ne_zero (k.add j) e)) j)
    (fun c L ih k j =>
      let M := rootProduct r L
      Nat.rec (motive := fun k => Eq (Nat.add k j) L.length.succ →
          r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) M) k)
            (r.mul (sign j) (elementarySymmetric r (List.cons c L) j)))
        (fun e => Eq.subst (motive := fun j => r.eqv
            (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) M) Nat.zero)
            (r.mul (sign j) (elementarySymmetric r (List.cons c L) j)))
          ((Nat.zero_add j).symm.trans e).symm
          (law.trans (coeff_linear_mul_zero law c M) (proveOf₂ law
            (vars r c (coeff r.toCommSemiringOps M Nat.zero) (sign L.length)
              (elementarySymmetric r L L.length) (elementarySymmetric r L L.length.succ) c c c)
            (e0.mul e1).neg ((Expr.one.neg.mul e2).mul (e4.add (e0.mul e3)))
            e0.neg e1 (e2.mul e3) e2 e4 .zero (ih Nat.zero L.length (Nat.zero_add L.length))
            (elementarySymmetric_eq_zero law L L.length.succ (Nat.le_refl _)) rfl)))
        (fun k _ => Nat.rec (motive := fun j => Eq (Nat.add k.succ j) L.length.succ →
            r.eqv (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) M) k.succ)
              (r.mul (sign j) (elementarySymmetric r (List.cons c L) j)))
          (fun e => law.trans (Eq.subst (motive := fun n => r.eqv
              (coeff r.toCommSemiringOps ((polyRing r).mul (linear r c) M) n) r.one) e.symm
            ((isMonic_rootProduct law L).linear_mul law c).top) (law.symm (law.mul_one r.one)))
          (fun j _ e =>
            have e' : Eq (k.succ.add j) L.length := Nat.succ.inj e
            law.trans (coeff_linear_mul_succ law c M k) (proveOf₂ law
              (vars r c (coeff r.toCommSemiringOps M k) (coeff r.toCommSemiringOps M k.succ)
                (sign j) (elementarySymmetric r L j.succ) (elementarySymmetric r L j) c c)
              (e1.sub (e0.mul e2)) ((Expr.one.neg.mul e3).mul (e4.add (e0.mul e5)))
              .one e1 ((Expr.one.neg.mul e3).mul e4) e0.neg e2 (e3.mul e5)
              (ih k j.succ ((Nat.succ_add k j).symm.trans e')) (ih k.succ j e') rfl)) j) k) L

end Omega.CoeffList
