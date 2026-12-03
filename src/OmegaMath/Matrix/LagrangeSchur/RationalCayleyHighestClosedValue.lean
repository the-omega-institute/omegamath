/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Algebra.ReciprocalPowerMoments
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIntegerMoments

/-!
Omega original.

Exact cleared highest Cayley moments and their squared norms.
The existing ordered range product has n+1 factors, and the existing
signed-binomial sum uses the local coefficient index j at every offset.
The phase is two times the existing slope -i, hence is -2i.
All factorials are the existing JetSeq.factorial.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyHighestClosedValue

open Polynomial SignedBinomial
open Omega.RationalAffineReciprocalSpecialization
open RationalCayleyHighestMoment

/-- Existing product of the n+1 factors u_(l+j)=1-i(l+j). -/
abbrev denominatorProduct (n l : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  AffineReciprocal.P (QuadPoly.ring rationalRing) u n l

/-- H_n(l)=sum_(j=0)^n (-1)^j choose(n,j) v_(l+j)^n/u_(l+j). -/
abbrev highest (n l : Nat) : RatQuadPoly Int.zero Int.one.neg :=
  SignedPascal.B (QuadPoly.ring rationalRing)
    (coefficient (QuadPoly.ring rationalRing)) n
    (fun j => QuadPoly.mul rationalRing (q j) (QuadPoly.pow rationalRing (v j) n)) l

/-- The actual phase -2i, with its sign inherited from slope=-i. -/
def phase : RatQuadPoly Int.zero Int.one.neg :=
  QuadPoly.mul rationalRing two slope

/-- The existing scalar product of the exact factors 1+(l+j)^2. -/
abbrev normDenominator (n l : Nat) : FiniteRatio :=
  sumRange rationalRing.one rationalRing.mul
    (fun j => RationalCayleyIdentifications.denominator (l.add j)) n.succ

/-- 2^(n+n)*(n!)^2, entirely in the existing rational ring. -/
def normNumerator (n : Nat) : FiniteRatio :=
  (rationalRing.powNat rationalRing.two (n.add n)).mul
    (FiniteRatio.ofInt (Int.square (Int.ofNat (JetSeq.factorial n))))

private theorem power_congr {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) {a b : A}
    (h : r.eqv a b) (n : Nat) :
    r.eqv (r.powNat a n) (r.powNat b n) :=
  Nat.rec (motive := fun n => r.eqv (r.powNat a n) (r.powNat b n))
    (law.refl r.one) (fun _ ih => law.mul_congr h ih) n

private theorem power_mul {A : Type} {relation : A → A → Prop}
    (r : CommRingOps A relation) (law : r.Laws) (a b : A) (n : Nat) :
    r.eqv (r.powNat (r.mul a b) n) (r.mul (r.powNat a n) (r.powNat b n)) :=
  Nat.rec (motive := fun n =>
    r.eqv (r.powNat (r.mul a b) n) (r.mul (r.powNat a n) (r.powNat b n)))
    (law.symm (law.one_mul r.one))
    (fun n ih =>
      let vars := Variables.cons a (.cons b
        (.cons (r.powNat a n) (.cons (r.powNat b n) (Variables.nil r))))
      law.trans (law.mul_congr (law.refl (r.mul a b)) ih)
        (prove r law vars (.mul (.mul e0 e1) (.mul e2 e3))
          (.mul (.mul e0 e2) (.mul e1 e3)) rfl)) n

/-- The exact diagonal reciprocal-power identity, with actual conjugate v. -/
theorem highest_eq_scaled_reciprocal (n l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
        (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
    gr.eqv (highest n l)
      (gr.mul (gr.powNat two n) (AffineReciprocal.S gr q n l)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.trans
    (SignedPascal.B_congr gr gl (coefficient gr) n _ _
      (fun j => gl.mul_congr (gl.refl (q j))
        (power_congr gr gl (conjugate_eq_complement j) n)) l)
    (ReciprocalPowerMoments.reciprocal_power_diagonal gr gl
      u q slope two hu hq n l)

/-- The full equality P_n(l)*H_n(l)=n!*(-2i)^n, at every order and offset. -/
theorem highest_cleared (n l : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
        (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
    gr.eqv (gr.mul (denominatorProduct n l) (highest n l))
      (nsmul gr (JetSeq.factorial n) (gr.powNat phase n)) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let p := denominatorProduct n l
  let s := AffineReciprocal.S gr q n l
  let a := gr.powNat two n
  let b := gr.powNat slope n
  let fac := JetSeq.factorial n
  have moveProduct : gr.eqv (gr.mul p (gr.mul a s)) (gr.mul a (gr.mul p s)) :=
    let vars := Variables.cons p (.cons a (.cons s (Variables.nil gr)))
    prove gr gl vars (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl
  have combine : gr.eqv (gr.mul a (nsmul gr fac b))
      (nsmul gr fac (gr.powNat phase n)) :=
    gl.trans (gl.mul_comm a (nsmul gr fac b))
      (gl.trans (AffineReciprocal.nsmul_mul_right gr gl fac b a)
        (nsmul_congr gr gl fac
          (gl.trans (gl.mul_comm b a) (gl.symm (power_mul gr gl two slope n)))))
  gl.trans (gl.mul_congr (gl.refl p) (highest_eq_scaled_reciprocal n l))
    (gl.trans moveProduct
      (gl.trans (gl.mul_congr (gl.refl a)
        (Omega.RationalAffineReciprocalSpecialization.cleared n l)) combine))

private theorem norm_two :
    (QuadPoly.norm rationalRing two).Equivalent rationalRing.two.square :=
  rationalRingLaws.trans (ComplexGram.norm_eq_normSq rationalRing rationalRingLaws two)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (Expr.add (Expr.add .one .one).square (Expr.add .zero .zero).square)
      (Expr.add .one .one).square rfl)

/-- The squared norm of the signed phase is four. -/
theorem phase_norm :
    (QuadPoly.norm rationalRing phase).Equivalent rationalRing.two.square :=
  rationalRingLaws.trans (QuadPoly.norm_mul rationalRingLaws two slope)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr norm_two slope_norm_one)
      (rationalRingLaws.mul_one rationalRing.two.square))

private theorem power_four (n : Nat) :
    (rationalRing.powNat rationalRing.two.square n).Equivalent
      (rationalRing.powNat rationalRing.two (n.add n)) :=
  Nat.rec (motive := fun n =>
    (rationalRing.powNat rationalRing.two.square n).Equivalent
      (rationalRing.powNat rationalRing.two (n.add n)))
    (rationalRingLaws.refl FiniteRatio.one)
    (fun n ih =>
      have index : Eq (n.succ.add n.succ) (n.add n).succ.succ :=
        (Nat.succ_add n n.succ).trans (congrArg Nat.succ (Nat.add_succ n n))
      have normalized :
          (rationalRing.powNat rationalRing.two.square n.succ).Equivalent
            (rationalRing.powNat rationalRing.two (n.add n).succ.succ) :=
        rationalRingLaws.trans
          (rationalRingLaws.mul_congr
            (rationalRingLaws.refl rationalRing.two.square) ih)
          (rationalRingLaws.mul_assoc rationalRing.two rationalRing.two
            (rationalRing.powNat rationalRing.two (n.add n)))
      Eq.subst (motive := fun exponent =>
        (rationalRing.powNat rationalRing.two.square n.succ).Equivalent
          (rationalRing.powNat rationalRing.two exponent)) index.symm normalized) n

private theorem factorial_scalar_norm (n : Nat) :
    (QuadPoly.norm rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt (Int.ofNat (JetSeq.factorial n))) :
        RatQuadPoly Int.zero Int.one.neg)).Equivalent
      (FiniteRatio.ofInt (Int.square (Int.ofNat (JetSeq.factorial n)))) :=
  let a := Int.ofNat (JetSeq.factorial n)
  have integer : Eq ((Int.square a).add (Int.square Int.zero)) (Int.square a) :=
    prove intRing intRingLaws (Variables.cons a (Variables.nil intRing))
      (Expr.add e0.square (Expr.zero).square) e0.square rfl
  Eq.subst (motive := fun value =>
    (QuadPoly.norm rationalRing
      (QuadPoly.ofScalar rationalRing (FiniteRatio.ofInt a) :
        RatQuadPoly Int.zero Int.one.neg)).Equivalent (FiniteRatio.ofInt value))
    integer (integer_pair_norm a Int.zero)

private theorem cleared_rhs_norm (n : Nat) :
    let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
        (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
    (QuadPoly.norm rationalRing
      (nsmul gr (JetSeq.factorial n) (gr.powNat phase n))).Equivalent
        (normNumerator n) :=
  let scalar : RatQuadPoly Int.zero Int.one.neg :=
    QuadPoly.ofScalar rationalRing
      (FiniteRatio.ofInt (Int.ofNat (JetSeq.factorial n)))
  let power := QuadPoly.pow rationalRing phase n
  have powerNorm : (QuadPoly.norm rationalRing power).Equivalent
      (rationalRing.powNat rationalRing.two (n.add n)) :=
    rationalRingLaws.trans (QuadPoly.norm_pow rationalRingLaws phase n)
      (rationalRingLaws.trans (power_congr rationalRing rationalRingLaws phase_norm n)
        (power_four n))
  rationalRingLaws.trans
    (QuadPoly.norm_congr rationalRingLaws
      (nsmul_as_scalar_mul (JetSeq.factorial n) power))
    (rationalRingLaws.trans (QuadPoly.norm_mul rationalRingLaws scalar power)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (factorial_scalar_norm n) powerNorm)
        (rationalRingLaws.mul_comm
          (FiniteRatio.ofInt (Int.square (Int.ofNat (JetSeq.factorial n))))
          (rationalRing.powNat rationalRing.two (n.add n)))))

private theorem norm_product (f : Nat → RatQuadPoly Int.zero Int.one.neg) (count : Nat) :
    (QuadPoly.norm rationalRing
      (sumRange (QuadPoly.one rationalRing) (QuadPoly.mul rationalRing) f count)).Equivalent
        (sumRange rationalRing.one rationalRing.mul
          (fun j => QuadPoly.norm rationalRing (f j)) count) :=
  Nat.rec (motive := fun count =>
    (QuadPoly.norm rationalRing
      (sumRange (QuadPoly.one rationalRing) (QuadPoly.mul rationalRing) f count)).Equivalent
        (sumRange rationalRing.one rationalRing.mul
          (fun j => QuadPoly.norm rationalRing (f j)) count))
    (QuadPoly.norm_one rationalRingLaws)
    (fun j ih => rationalRingLaws.trans
      (QuadPoly.norm_mul rationalRingLaws
        (sumRange (QuadPoly.one rationalRing) (QuadPoly.mul rationalRing) f j) (f j))
      (rationalRingLaws.mul_congr ih
        (rationalRingLaws.refl (QuadPoly.norm rationalRing (f j))))) count

/-- Norm of the actual ordered clearing product is product_(j=0)^n (1+(l+j)^2). -/
theorem denominator_product_norm (n l : Nat) :
    (QuadPoly.norm rationalRing (denominatorProduct n l)).Equivalent
      (normDenominator n l) :=
  rationalRingLaws.trans (norm_product (fun j => u (l.add j)) n.succ)
    (RangeProduct.prod_congr rationalRing rationalRingLaws _ _
      (fun j => RationalCayleyIdentifications.norm_u_integer (l.add j)) n.succ)

/-- Exact scalar cleared identity D_n(l)*norm(H_n(l))=2^(2n)*(n!)^2. -/
theorem highest_norm_cleared (n l : Nat) :
    ((normDenominator n l).mul (QuadPoly.norm rationalRing (highest n l))).Equivalent
      (normNumerator n) :=
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr
      (rationalRingLaws.symm (denominator_product_norm n l))
      (rationalRingLaws.refl (QuadPoly.norm rationalRing (highest n l))))
    (rationalRingLaws.trans
      (rationalRingLaws.symm (QuadPoly.norm_mul rationalRingLaws
        (denominatorProduct n l) (highest n l)))
      (rationalRingLaws.trans
        (QuadPoly.norm_congr rationalRingLaws (highest_cleared n l))
        (cleared_rhs_norm n)))

private theorem num_zero_iff (x : FiniteRatio) :
    Iff (x.Equivalent FiniteRatio.zero) (Eq x.num Int.zero) :=
  Iff.intro
    (fun h => Eq.trans (Eq.symm (Int.mul_one x.num))
      (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred))))
    (fun h => Eq.trans (Int.mul_one x.num)
      (Eq.trans h (Eq.symm (Int.zero_mul (IntRatio.denominator x.denPred)))))

private theorem num_ne_zero_congr {a b : FiniteRatio}
    (h : a.Equivalent b) (ha : Not (Eq a.num Int.zero)) :
    Not (Eq b.num Int.zero) :=
  fun hb => ha ((num_zero_iff a).mp
    (rationalRingLaws.trans h ((num_zero_iff b).mpr hb)))

/-- All actual denominator factors are nonzero before inverse cancellation. -/
theorem norm_denominator_num_ne_zero (n l : Nat) :
    Not (Eq (normDenominator n l).num Int.zero) :=
  Nat.rec (motive := fun count =>
    Not (Eq (sumRange rationalRing.one rationalRing.mul
      (fun j => RationalCayleyIdentifications.denominator (l.add j)) count).num Int.zero))
    (Int.ofNat_succ_ne_zero Nat.zero)
    (fun j ih => Int.mul_ne_zero ih
      (num_ne_zero_congr (RationalCayleyIdentifications.norm_u_integer (l.add j))
        (denominator_norm_num_ne_zero (l.add j)))) n.succ

/-- Full quotient formula for the actual highest conjugate moment, at every offset. -/
theorem highest_norm_closed (n l : Nat) :
    (QuadPoly.norm rationalRing (highest n l)).Equivalent
      ((normNumerator n).mul (normDenominator n l).inv) :=
  let d := normDenominator n l
  let h := QuadPoly.norm rationalRing (highest n l)
  have cancellation : (d.mul d.inv).Equivalent FiniteRatio.one :=
    FiniteRatio.mul_inv_cancel d (norm_denominator_num_ne_zero n l)
  have regroup : ((d.mul d.inv).mul h).Equivalent ((d.mul h).mul d.inv) :=
    let vars := Variables.cons d (.cons d.inv (.cons h (Variables.nil rationalRing)))
    prove rationalRing rationalRingLaws vars (.mul (.mul e0 e1) e2)
      (.mul (.mul e0 e2) e1) rfl
  rationalRingLaws.trans (rationalRingLaws.symm (rationalRingLaws.one_mul h))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.symm cancellation)
        (rationalRingLaws.refl h))
      (rationalRingLaws.trans regroup
        (rationalRingLaws.mul_congr (highest_norm_cleared n l)
          (rationalRingLaws.refl d.inv))))

/-- Actual zero-offset integer-weight highest moment equals H_(2m+1)(0). -/
theorem integer_highest_eq (m : Nat) :
    QuadPoly.Equivalent rationalRing
      (RationalCayleyIntegerMoments.moment (m.add m).succ m m.succ)
      (highest (m.add m).succ Nat.zero) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg)
      (QuadPoly.Equivalent rationalRing) := QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  gl.trans (RationalCayleyIntegerMoments.moment_eq_norm_B (m.add m).succ m m.succ)
    (SignedPascal.B_congr gr gl (coefficient gr) (m.add m).succ _ _
      (fun j => gl.trans
        (gl.mul_congr
          (power_congr gr gl (gl.symm (weight_is_norm_scalar j)) m)
          (gl.refl (QuadPoly.pow rationalRing (RationalCayleyIdentifications.node j) m.succ)))
        (CayleyMomentWeights.weighted_power gr gl
          (u j) (v j) (q j) (hq j) m)) Nat.zero)

/-- Exact norm of the conventional signed integer witness; no nonzero substitute. -/
theorem integer_highest_norm_closed (m : Nat) :
    (QuadPoly.norm rationalRing
      (RationalCayleyIntegerMoments.moment (m.add m).succ m m.succ)).Equivalent
        ((normNumerator (m.add m).succ).mul (normDenominator (m.add m).succ Nat.zero).inv) :=
  rationalRingLaws.trans
    (QuadPoly.norm_congr rationalRingLaws (integer_highest_eq m))
    (highest_norm_closed (m.add m).succ Nat.zero)

end Omega.LagrangeSchur.RationalCayleyHighestClosedValue
