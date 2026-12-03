/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyEnergyClosedFraction
public import OmegaMath.Algebra.FiniteRatioDenominatorClear

/-!
Omega original.

The actual k=2 energy is -72/125. Evaluation uses proved ring congruences,
Pascal and factorial recurrences, and cancellation of explicit nonzero
denominators. It does not require equality of an unreduced rational
representative or reduction of the implementation of inverse.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyKTwoClosedValue

open Polynomial RationalCayleyHighestClosedValue RationalCayleyEnergyClosedFraction
open FiniteRatioDenominatorClear

def value : FiniteRatio :=
  ⟨(Int.ofNat
      (Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.mul
        Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ)).neg,
    (Nat.zero.succ.succ.succ.succ.succ.mul
      Nat.zero.succ.succ.succ.succ.succ.succ).succ.mul
        Nat.zero.succ.succ.succ.succ⟩

private abbrev n1 := Nat.zero.succ
private abbrev n2 := n1.succ
private abbrev n3 := n2.succ
private abbrev n4 := n3.succ
private abbrev n5 := n4.succ
private abbrev n6 := n5.succ
private abbrev n8 := n6.succ.succ
private abbrev n9 := n8.succ
private abbrev num72 := n8.mul n9
private abbrev denPred := (n5.mul n6).succ.mul n4
private abbrev scalar (n : Nat) : FiniteRatio := FiniteRatio.ofInt (Int.ofNat n)
private abbrev t : FiniteRatio := rationalRing.two
private abbrev g : FiniteRatio := t.add FiniteRatio.one
private abbrev b : FiniteRatio := t.square.add FiniteRatio.one
private abbrev positiveValue : FiniteRatio := ⟨Int.ofNat num72, denPred⟩

private theorem ofInt_congr {a b : Int} (h : Eq a b) :
    (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt b) :=
  IntRatio.ofInt_congr h

private theorem ofInt_add (a b : Int) :
    (FiniteRatio.ofInt (a.add b)).Equivalent
      ((FiniteRatio.ofInt a).add (FiniteRatio.ofInt b)) :=
  IntRatio.Equivalent.symm (IntRatio.value_add_same a b n1)

private theorem ofInt_mul (a b : Int) :
    ((FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)).Equivalent
      (FiniteRatio.ofInt (a.mul b)) :=
  let x := (FiniteRatio.ofInt a).mul (FiniteRatio.ofInt b)
  have multiplication : Eq x.toRatio (FiniteRatio.ofInt (a.mul b)).toRatio :=
    (IntRatio.value_mul a b n1 n1).trans
      (congrArg (IntRatio.value (a.mul b)) (Nat.one_mul n1))
  Eq.subst (motive := fun y => IntRatio.Equivalent x.toRatio y)
    multiplication (IntRatio.equivalent_refl x.toRatio)

private theorem scalar_mul (m n : Nat) :
    (scalar (m.mul n)).Equivalent ((scalar m).mul (scalar n)) :=
  rationalRingLaws.trans
    (ofInt_congr (Int.ofNat_mul_ofNat m n).symm)
    (rationalRingLaws.symm (ofInt_mul (Int.ofNat m) (Int.ofNat n)))

private theorem scalar_succ (n : Nat) :
    (scalar n.succ).Equivalent ((scalar n).add FiniteRatio.one) :=
  have cast : Eq (Int.ofNat n.succ) ((Int.ofNat n).add Int.one) :=
    (congrArg Int.ofNat (Nat.add_one n).symm).trans (Int.natCast_add_one n)
  rationalRingLaws.trans (ofInt_congr cast) (ofInt_add (Int.ofNat n) Int.one)

private def numeralExpr : Nat → Expr := Nat.rec .zero (fun _ e => .add e .one)
private def powerExpr (e : Expr) : Nat → Expr := Nat.rec .one (fun _ p => .mul e p)

private theorem scalar_nsmul (n : Nat) :
    (scalar n).Equivalent (SignedBinomial.nsmul rationalRing n FiniteRatio.one) :=
  Nat.rec (motive := fun n =>
    (scalar n).Equivalent (SignedBinomial.nsmul rationalRing n FiniteRatio.one))
    (rationalRingLaws.refl FiniteRatio.zero)
    (fun n ih => rationalRingLaws.trans (scalar_succ n)
      (rationalRingLaws.add_congr ih (rationalRingLaws.refl FiniteRatio.one))) n

private theorem scalar_two : (scalar n2).Equivalent t :=
  rationalRingLaws.trans (scalar_nsmul n2)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n2) .two rfl)

private theorem scalar_three : (scalar n3).Equivalent g :=
  rationalRingLaws.trans (scalar_nsmul n3)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n3) (.add .two .one) rfl)

private theorem scalar_four : (scalar n4).Equivalent t.square :=
  rationalRingLaws.trans (scalar_nsmul n4)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n4) (Expr.two).square rfl)

private theorem scalar_five : (scalar n5).Equivalent b :=
  rationalRingLaws.trans (scalar_nsmul n5)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n5) (.add (Expr.two).square .one) rfl)

private theorem scalar_six : (scalar n6).Equivalent (t.mul g) :=
  rationalRingLaws.trans (scalar_nsmul n6)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n6) (.mul .two (.add .two .one)) rfl)

private theorem scalar_eight : (scalar n8).Equivalent (rationalRing.powNat t n3) :=
  rationalRingLaws.trans (scalar_nsmul n8)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n8) (powerExpr .two n3) rfl)

private theorem scalar_nine : (scalar n9).Equivalent g.square :=
  rationalRingLaws.trans (scalar_nsmul n9)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (numeralExpr n9) (Expr.add .two .one).square rfl)

private theorem choose_one_one : Eq (Nat.choose n1 n1) n1 :=
  (Nat.choose_succ_succ Nat.zero Nat.zero).trans
    ((Eq.map₂ Nat.add (Nat.choose_zero_right Nat.zero) (Nat.choose_zero_succ Nat.zero)).trans
      (Nat.add_zero n1))

private theorem choose_two_one : Eq (Nat.choose n2 n1) n2 :=
  (Nat.choose_succ_succ n1 Nat.zero).trans
    ((Eq.map₂ Nat.add (Nat.choose_zero_right n1) choose_one_one).trans (Nat.add_one n1))

private theorem coefficient_two :
    (RationalLaurentPositivity.coefficientBound n2).Equivalent b :=
  let i := Int.ofNat n2
  have first : Eq (BinomialSquareSum.c n2 Nat.zero) Int.one :=
    congrArg Int.ofNat (Nat.choose_zero_right n2)
  have second : Eq (BinomialSquareSum.c n2 n1) i :=
    congrArg Int.ofNat choose_two_one
  have actual : Eq (RationalLaurentPositivity.coefficientBound n2).num
      ((Int.zero.add (Int.square Int.one)).add (Int.square i)) :=
    (BinomialSquareSum.sum_square_drop_last n2).symm.trans
      (Eq.map₂ Int.add (congrArg (fun x : Int => Int.zero.add (Int.square x)) first)
        (congrArg Int.square second))
  have lift :
      (FiniteRatio.ofInt ((Int.zero.add (Int.square Int.one)).add (Int.square i))).Equivalent
        ((FiniteRatio.zero.add FiniteRatio.one.square).add t.square) :=
    rationalRingLaws.trans (ofInt_add (Int.zero.add (Int.square Int.one)) (Int.square i))
      (rationalRingLaws.add_congr
        (rationalRingLaws.trans (ofInt_add Int.zero (Int.square Int.one))
          (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.zero)
            (rationalRingLaws.symm (ofInt_mul Int.one Int.one))))
        (rationalRingLaws.trans (rationalRingLaws.symm (ofInt_mul i i))
          (rationalRingLaws.mul_congr scalar_two scalar_two)))
  rationalRingLaws.trans (ofInt_congr actual)
    (rationalRingLaws.trans lift
      (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
        (.add (.add .zero (Expr.one).square) (Expr.two).square)
        (.add (Expr.two).square .one) rfl))

private theorem factorial_step (n : Nat) :
    (scalar (JetSeq.factorial n.succ)).Equivalent
      ((scalar n.succ).mul (scalar (JetSeq.factorial n))) :=
  rationalRingLaws.trans
    (ofInt_congr (congrArg Int.ofNat (JetSeq.factorial_succ n)))
    (scalar_mul n.succ (JetSeq.factorial n))

private theorem factorial_three : (scalar (JetSeq.factorial n3)).Equivalent (t.mul g) :=
  have f1 : (scalar (JetSeq.factorial n1)).Equivalent FiniteRatio.one :=
    rationalRingLaws.trans (factorial_step Nat.zero) (rationalRingLaws.one_mul FiniteRatio.one)
  have f2 : (scalar (JetSeq.factorial n2)).Equivalent t :=
    rationalRingLaws.trans (factorial_step n1)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr scalar_two f1) (rationalRingLaws.mul_one t))
  rationalRingLaws.trans (factorial_step n2)
    (rationalRingLaws.trans (rationalRingLaws.mul_congr scalar_three f2)
      (rationalRingLaws.mul_comm g t))

private theorem add_three (n : Nat) : Eq (n.add n3) n.succ.succ.succ :=
  (Nat.add_succ n n2).trans
    (congrArg Nat.succ ((Nat.add_succ n n1).trans
      (congrArg Nat.succ ((Nat.add_succ n Nat.zero).trans
        (congrArg Nat.succ (Nat.add_zero n))))))

private theorem order_three : Eq (n1.add n1).succ n3 :=
  congrArg Nat.succ (Nat.add_one n1)

private theorem numerator_three :
    (normNumerator (n1.add n1).succ).Equivalent
      ((rationalRing.powNat t n6).mul (t.mul g).square) :=
  have powers : (rationalRing.powNat t (n3.add n3)).Equivalent (rationalRing.powNat t n6) :=
    Eq.subst (motive := fun q => (rationalRing.powNat t q).Equivalent (rationalRing.powNat t n6))
      (Eq.symm (add_three n3)) (rationalRingLaws.refl (rationalRing.powNat t n6))
  have fact : (FiniteRatio.ofInt (Int.square (Int.ofNat (JetSeq.factorial n3)))).Equivalent
      (t.mul g).square :=
    rationalRingLaws.trans
      (rationalRingLaws.symm (ofInt_mul (Int.ofNat (JetSeq.factorial n3)) (Int.ofNat (JetSeq.factorial n3))))
      (rationalRingLaws.mul_congr factorial_three factorial_three)
  Eq.subst (motive := fun q => (normNumerator q).Equivalent
    ((rationalRing.powNat t n6).mul (t.mul g).square))
    (Eq.symm order_three) (rationalRingLaws.mul_congr powers fact)

private theorem denominator_as_square (j : Nat) :
    (RationalCayleyIdentifications.denominator j).Equivalent
      (FiniteRatio.one.add (scalar j).square) :=
  rationalRingLaws.trans (ofInt_add Int.one (Int.square (Int.ofNat j)))
    (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
      (rationalRingLaws.symm (ofInt_mul (Int.ofNat j) (Int.ofNat j))))

private theorem denominator_zero :
    (RationalCayleyIdentifications.denominator Nat.zero).Equivalent FiniteRatio.one :=
  rationalRingLaws.trans (denominator_as_square Nat.zero)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add .one (Expr.zero).square) .one rfl)

private theorem denominator_one :
    (RationalCayleyIdentifications.denominator n1).Equivalent t :=
  rationalRingLaws.trans (denominator_as_square n1)
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add .one (Expr.one).square) .two rfl)

private theorem denominator_two :
    (RationalCayleyIdentifications.denominator n2).Equivalent b :=
  rationalRingLaws.trans (denominator_as_square n2)
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
        (rationalRingLaws.mul_congr scalar_two scalar_two))
      (rationalRingLaws.add_comm FiniteRatio.one t.square))

private theorem denominator_three :
    (RationalCayleyIdentifications.denominator n3).Equivalent (t.mul b) :=
  rationalRingLaws.trans (denominator_as_square n3)
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl FiniteRatio.one)
        (rationalRingLaws.mul_congr scalar_three scalar_three))
      (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
        (.add .one (Expr.add .two .one).square)
        (.mul .two (.add (Expr.two).square .one)) rfl))

private theorem norm_denominator_three :
    (normDenominator n3 Nat.zero).Equivalent (t.square.mul b.square) :=
  have removeShift : (normDenominator n3 Nat.zero).Equivalent
      (sumRange FiniteRatio.one FiniteRatio.mul RationalCayleyIdentifications.denominator n3.succ) :=
    RangeProduct.prod_congr rationalRing rationalRingLaws _ _
      (fun j => Eq.subst (motive := fun q =>
        (RationalCayleyIdentifications.denominator q).Equivalent
          (RationalCayleyIdentifications.denominator j))
        (Eq.symm (Nat.zero_add j))
        (rationalRingLaws.refl (RationalCayleyIdentifications.denominator j))) n3.succ
  have factors :
      (sumRange FiniteRatio.one FiniteRatio.mul RationalCayleyIdentifications.denominator n3.succ).Equivalent
        ((((FiniteRatio.one.mul FiniteRatio.one).mul t).mul b).mul (t.mul b)) :=
    rationalRingLaws.mul_congr
      (rationalRingLaws.mul_congr
        (rationalRingLaws.mul_congr
          (rationalRingLaws.mul_congr (rationalRingLaws.refl FiniteRatio.one) denominator_zero)
          denominator_one) denominator_two) denominator_three
  let vars := Variables.cons t (.cons b (Variables.nil rationalRing))
  rationalRingLaws.trans removeShift
    (rationalRingLaws.trans factors
      (prove rationalRing rationalRingLaws vars
        (.mul (.mul (.mul (.mul .one .one) e0) e1) (.mul e0 e1))
        (.mul e0.square e1.square) rfl))

private theorem combined_zero :
    (combinedDenominator Nat.zero).Equivalent ((rationalRing.powNat t n3).mul b.square) :=
  have normD : (normDenominator (n1.add n1).succ Nat.zero).Equivalent (t.square.mul b.square) :=
    Eq.subst (motive := fun q => (normDenominator q Nat.zero).Equivalent (t.square.mul b.square))
      (Eq.symm order_three) norm_denominator_three
  let vars := Variables.cons t (.cons b (Variables.nil rationalRing))
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.mul_one t) normD)
    (prove rationalRing rationalRingLaws vars (.mul e0 (.mul e0.square e1.square))
      (.mul (powerExpr e0 n3) e1.square) rfl)

private theorem old_numerator :
    (scalar num72).Equivalent ((rationalRing.powNat t n3).mul g.square) :=
  rationalRingLaws.trans (scalar_mul n8 n9)
    (rationalRingLaws.mul_congr scalar_eight scalar_nine)

private theorem old_denominator :
    (scalar denPred.succ).Equivalent (rationalRing.powNat b n3) :=
  have inner : (scalar (n5.mul n6).succ).Equivalent ((b.mul (t.mul g)).add FiniteRatio.one) :=
    rationalRingLaws.trans (scalar_succ (n5.mul n6))
      (rationalRingLaws.add_congr
        (rationalRingLaws.trans (scalar_mul n5 n6)
          (rationalRingLaws.mul_congr scalar_five scalar_six))
        (rationalRingLaws.refl FiniteRatio.one))
  have whole : (scalar denPred.succ).Equivalent
      ((((b.mul (t.mul g)).add FiniteRatio.one).mul t.square).add FiniteRatio.one) :=
    rationalRingLaws.trans (scalar_succ denPred)
      (rationalRingLaws.add_congr
        (rationalRingLaws.trans (scalar_mul (n5.mul n6).succ n4)
          (rationalRingLaws.mul_congr inner scalar_four))
        (rationalRingLaws.refl FiniteRatio.one))
  rationalRingLaws.trans whole
    (prove rationalRing rationalRingLaws (Variables.nil rationalRing)
      (.add (.mul
        (.add (.mul (.add (Expr.two).square .one) (.mul .two (.add .two .one))) .one)
        (Expr.two).square) .one)
      (powerExpr (.add (Expr.two).square .one) n3) rfl)

private theorem num_zero_iff (x : FiniteRatio) :
    Iff (x.Equivalent FiniteRatio.zero) (Eq x.num Int.zero) :=
  Iff.intro
    (fun h => Eq.trans (Eq.symm (Int.mul_one x.num))
      (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred))))
    (fun h => Eq.trans (Int.mul_one x.num)
      (Eq.trans h (Eq.symm (Int.zero_mul (IntRatio.denominator x.denPred)))))

private theorem num_ne_zero_congr {a b : FiniteRatio}
    (h : a.Equivalent b) (ha : Not (Eq a.num Int.zero)) : Not (Eq b.num Int.zero) :=
  fun hb => ha ((num_zero_iff a).mp (rationalRingLaws.trans h ((num_zero_iff b).mpr hb)))

private theorem combined_nonzero : Not (Eq (combinedDenominator Nat.zero).num Int.zero) :=
  have ht : Not (Eq t.num Int.zero) :=
    num_ne_zero_congr scalar_two (Int.ofNat_succ_ne_zero n1)
  have hh : Not (Eq (halfNormalization Nat.zero).num Int.zero) :=
    num_ne_zero_congr (rationalRingLaws.symm (rationalRingLaws.mul_one t)) ht
  Int.mul_ne_zero hh (norm_denominator_num_ne_zero (n1.add n1).succ Nat.zero)

private theorem epsilon_scaled :
    (t.square.mul ((RationalLaurentParameters.epsilon Nat.zero).mul b)).Equivalent FiniteRatio.one :=
  let e := RationalLaurentParameters.epsilon Nat.zero
  let quarter : FiniteRatio := ⟨Int.one, n3⟩
  have product : (e.mul b).Equivalent quarter :=
    rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl e) (rationalRingLaws.symm coefficient_two))
      (RationalLaurentParameters.epsilon_mul_coefficient_bound Nat.zero)
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr (rationalRingLaws.refl t.square) product)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.symm scalar_four) (rationalRingLaws.refl quarter))
      (denominator_mul quarter))

private theorem cleared_magnitude :
    (((RationalLaurentParameters.epsilon Nat.zero).mul
      (normNumerator (n1.add n1).succ)).mul (scalar denPred.succ)).Equivalent
      ((scalar num72).mul (combinedDenominator Nat.zero)) :=
  let e := RationalLaurentParameters.epsilon Nat.zero
  let result := ((rationalRing.powNat t n3).mul g.square).mul
    ((rationalRing.powNat t n3).mul b.square)
  have factor :
      ((e.mul ((rationalRing.powNat t n6).mul (t.mul g).square)).mul
        (rationalRing.powNat b n3)).Equivalent ((t.square.mul (e.mul b)).mul result) :=
    let vars := Variables.cons t (.cons g (.cons b (.cons e (Variables.nil rationalRing))))
    prove rationalRing rationalRingLaws vars
      (.mul (.mul e3 (.mul (powerExpr e0 n6) (Expr.mul e0 e1).square)) (powerExpr e2 n3))
      (.mul (.mul e0.square (.mul e3 e2))
        (.mul (.mul (powerExpr e0 n3) e1.square) (.mul (powerExpr e0 n3) e2.square))) rfl
  rationalRingLaws.trans
    (rationalRingLaws.mul_congr
      (rationalRingLaws.mul_congr (rationalRingLaws.refl e) numerator_three) old_denominator)
    (rationalRingLaws.trans factor
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr epsilon_scaled (rationalRingLaws.refl result))
        (rationalRingLaws.trans (rationalRingLaws.one_mul result)
          (rationalRingLaws.symm (rationalRingLaws.mul_congr old_numerator combined_zero)))))

private theorem magnitude_value :
    (((RationalLaurentParameters.epsilon Nat.zero).mul
      (normNumerator (n1.add n1).succ)).mul (combinedDenominator Nat.zero).inv).Equivalent positiveValue :=
  let e := RationalLaurentParameters.epsilon Nat.zero
  let p := normNumerator (n1.add n1).succ
  let d := combinedDenominator Nat.zero
  let w := scalar denPred.succ
  let a := (e.mul p).mul d.inv
  have undo : (a.mul d).Equivalent (e.mul p) :=
    rationalRingLaws.trans (rationalRingLaws.mul_assoc (e.mul p) d.inv d)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr (rationalRingLaws.refl (e.mul p))
          (rationalRingLaws.trans (rationalRingLaws.mul_comm d.inv d)
            (FiniteRatio.mul_inv_cancel d combined_nonzero)))
        (rationalRingLaws.mul_one (e.mul p)))
  have displayed : (positiveValue.mul w).Equivalent (scalar num72) :=
    rationalRingLaws.trans (rationalRingLaws.mul_comm positiveValue w) (denominator_mul positiveValue)
  have joint : ((a.mul w).mul d).Equivalent ((positiveValue.mul w).mul d) :=
    let vars := Variables.cons a (.cons w (.cons d (Variables.nil rationalRing)))
    rationalRingLaws.trans
      (prove rationalRing rationalRingLaws vars
        (.mul (.mul e0 e1) e2) (.mul (.mul e0 e2) e1) rfl)
      (rationalRingLaws.trans
        (rationalRingLaws.mul_congr undo (rationalRingLaws.refl w))
        (rationalRingLaws.trans cleared_magnitude
          (rationalRingLaws.symm
            (rationalRingLaws.mul_congr displayed (rationalRingLaws.refl d)))))
  mul_right_cancel a positiveValue w (denominator_num_ne_zero positiveValue)
    (mul_right_cancel (a.mul w) (positiveValue.mul w) d combined_nonzero joint)

set_option maxRecDepth 10000 in
/-- Exact actual k=2 energy, using only proved fraction equivalences and nonzero cancellation. -/
theorem normalized_energy_k_two :
    (RationalFiniteGramEnergy.energy
      (RationalCayleyLaurentWitness.weights Nat.zero.succ)
      (RationalLaurentNormalizedKernel.kernel Nat.zero RationalCayleyIdentifications.node)
      (RationalCayleyLaurentWitness.sampleCount Nat.zero.succ)).Equivalent value :=
  rationalRingLaws.trans (normalized_energy_single_fraction Nat.zero)
    (rationalRingLaws.neg_congr magnitude_value)

end Omega.LagrangeSchur.RationalCayleyKTwoClosedValue
