/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Arctangent.Addition
public import OmegaMath.Calculus.Functions.IrrationalValues.LinearForms
public import OmegaMath.Calculus.Functions.Pi.Basic

/-!
Omega original.

Machin's formula `pi = 16 arctan(1/5) - 4 arctan(1/239)`. Doubling twice gives
`2 arctan(1/5) = arctan(5/12)` and `2 arctan(5/12) = arctan(120/119)`, and
`arctan(1/239) + arctan 1 = arctan(120/119)`. By the bounds of the arctangent the number `pi` then
lies strictly inside every interval of the rational enclosure `machinEnclosure`, and the sequence of
these intervals represents `pi`.
-/

noncomputable section

@[expose] public section

namespace Omega.Pi

open Omega.Polynomial (Variables Expr prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered Overlap point inside_trans inside_refl)
open RatioInterval.Sequence (ConvergentSequence convergentRing convergentRingLaws constantSequence)
open RatioInterval.Sequence (const Convergent convergent_const overlap_trans_of_convergent)
open RatioInterval.Sequence (AtMost Precedes)
open Integral (StreamExtension)
open Integral.StreamExtension (natural_succ)
open Arctangent (arctan)
open Arithmetic.Machin (natural natural_mul natural_pos four sixteen machinEnclosure)
open Arithmetic.MachinNumerals (two five seven n12 n119 n120 n239)

variable {D E : RatioInterval}

/-! ### The numerals -/

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_first : Eq (five.mul five) (n12.mul two).succ := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_second : Eq (n12.mul n12) (n119.add (five.mul five)) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_third : Eq n120 ((five.mul n12).mul two) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_fourth : Eq n120 n119.succ := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_fifth : Eq n239 (n120.add n119) := Omega.rfl

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem nat_sixth : Eq n12 (five.add seven) := Omega.rfl

private theorem natural_add (a b : Nat) :
    Equivalent (natural (a.add b)) ((natural a).add (natural b)) :=
  IntRatio.Equivalent.symm
    (IntRatio.value_add_same (Int.ofNat a) (Int.ofNat b) Nat.zero.succ)

private theorem natural_eq {a b : Nat} (h : Eq a b) : Equivalent (natural a) (natural b) :=
  Eq.subst (motive := fun c => Equivalent (natural a) (natural c)) h (equivalent_refl _)

private theorem natural_double (n : Nat) :
    Equivalent (natural (n.mul two)) ((natural n).add (natural n)) :=
  equivalent_trans (natural_mul n two) (proveOf rationalRingLaws
    (.cons (natural n) (.cons (natural two) (.nil rationalRing))) (e0.mul e1) (e0.add e0) e0 e1
    (Expr.one.add .one) natural_two rfl)

private theorem natural_inv (n : Nat) :
    Equivalent ((natural n.succ).mul (natural n.succ).inv) one :=
  FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos
    (natural_pos (Nat.succ_ne_zero n)))

/-- `5² = 2 · 12 + 1`. -/
private theorem first_relation : Equivalent ((natural five).mul (natural five))
    (((natural n12).add (natural n12)).add one) :=
  equivalent_trans (equivalent_symm (natural_mul five five)) (equivalent_trans
    (natural_eq nat_first) (equivalent_trans (natural_succ _) (FiniteRatio.add_congr
      (natural_double n12) (equivalent_refl one))))

/-- `12² = 119 + 5²`. -/
private theorem second_relation : Equivalent ((natural n12).mul (natural n12))
    ((natural n119).add ((natural five).mul (natural five))) :=
  equivalent_trans (equivalent_symm (natural_mul n12 n12)) (equivalent_trans
    (natural_eq nat_second) (equivalent_trans (natural_add _ _) (FiniteRatio.add_congr
      (equivalent_refl _) (natural_mul five five))))

/-- `120 = 2 · 5 · 12`. -/
private theorem third_relation : Equivalent (natural n120)
    (((natural five).mul (natural n12)).add ((natural five).mul (natural n12))) :=
  equivalent_trans (natural_eq nat_third) (equivalent_trans (natural_double _)
    (FiniteRatio.add_congr (natural_mul five n12) (natural_mul five n12)))

/-- `120 = 119 + 1`. -/
private theorem fourth_relation : Equivalent (natural n120) ((natural n119).add one) :=
  equivalent_trans (natural_eq nat_fourth) (natural_succ n119)

/-- `239 = 120 + 119`. -/
private theorem fifth_relation : Equivalent (natural n239)
    ((natural n120).add (natural n119)) :=
  equivalent_trans (natural_eq nat_fifth) (natural_add _ _)

/-! ### The three rational sums -/

/-- The number `1 / 5`. -/
def fifth : FiniteRatio := (natural five).inv

/-- The number `1 / 239`. -/
def correction : FiniteRatio := (natural n239).inv

/-- The number `5 / 12`. -/
def twofold : FiniteRatio := (natural five).mul (natural n12).inv

/-- The number `120 / 119`. -/
def fourfold : FiniteRatio := (natural n120).mul (natural n119).inv

private theorem twofold_eq : Equivalent (twofold.mul (one.sub (fifth.mul fifth)))
    (fifth.add fifth) :=
  LinearForms.proveOf₄ rationalRingLaws
    (.cons (natural five) (.cons (natural n12) (.cons fifth (.cons (natural n12).inv
      (.nil rationalRing)))))
    ((e0.mul e3).mul (Expr.one.sub (e2.mul e2))) (e2.add e2)
    ((e3.mul e2).add (e3.mul e0)).neg (e0.mul e2) .one
    (e2.mul e3) (e0.mul e0) ((e1.add e1).add .one)
    (e2.add e2) (e1.mul e3) .one
    .zero .zero .zero
    (natural_inv _) first_relation (natural_inv _) (equivalent_refl zero) rfl

private theorem fourfold_eq : Equivalent (fourfold.mul (one.sub (twofold.mul twofold)))
    (twofold.add twofold) :=
  let z2 : Expr := e3.mul e5
  LinearForms.proveOf₄ rationalRingLaws
    (.cons (natural five) (.cons (natural n12) (.cons (natural n119) (.cons (natural n120)
      (.cons (natural n12).inv (.cons (natural n119).inv (.nil rationalRing)))))))
    (z2.mul (Expr.one.sub ((e0.mul e4).mul (e0.mul e4)))) ((e0.mul e4).add (e0.mul e4))
    (z2.mul (e4.mul e4)) (e1.mul e1) (e2.add (e0.mul e0))
    ((z2.mul ((e1.mul e4).add .one)).neg.add ((e0.mul e4).add (e0.mul e4))) (e1.mul e4) .one
    (e3.mul (e4.mul e4)) (e2.mul e5) .one
    (e4.mul e4) e3 ((e0.mul e1).add (e0.mul e1))
    second_relation (natural_inv _) (natural_inv _) third_relation rfl

private theorem correction_eq : Equivalent (fourfold.mul (one.sub (correction.mul one)))
    (correction.add one) :=
  let z2 : Expr := e1.mul e3
  LinearForms.proveOf₄ rationalRingLaws
    (.cons (natural n119) (.cons (natural n120) (.cons (natural n239) (.cons (natural n119).inv
      (.cons correction (.nil rationalRing))))))
    (z2.mul (Expr.one.sub (e4.mul .one))) (e4.add .one)
    (Expr.one.sub z2) (e2.mul e4) .one
    ((z2.mul e4).sub e4) e2 (e1.add e0)
    ((z2.mul e4).add e4) e1 (e0.add .one)
    ((e1.mul e4).add (e1.mul e4)) (e0.mul e3) .one
    (natural_inv _) fifth_relation fourth_relation (natural_inv _) rfl

/-! ### Machin's formula -/

/-- The arctangent of a rational number as an element of the ring of convergent sequences. -/
def arctanAt (x : FiniteRatio) : ConvergentSequence :=
  (arctan (point x)).element (inside_refl (point x))

private theorem add_at {x y z : FiniteRatio} (h : Lt (x.mul y) one)
    (e : Equivalent (z.mul (one.sub (x.mul y))) (x.add y)) :
    convergentRing.eqv (convergentRing.add (arctanAt x) (arctanAt y)) (arctanAt z) :=
  Arctangent.arctan_add_rational h e (inside_refl _) (inside_refl _) (inside_refl _)

private theorem inv_lt_one (n : Nat) : Lt (natural n.succ.succ).inv one :=
  have larger : Lt one (natural n.succ.succ) :=
    FiniteRatio.lt_congr (equivalent_refl one) (equivalent_trans (rationalRingLaws.add_comm _ _)
      (equivalent_symm (natural_succ n.succ)))
      (FiniteRatio.lt_add_of_pos (natural_pos (Nat.succ_ne_zero n)) one)
  FiniteRatio.lt_congr (equivalent_refl _) FiniteRatio.inv_one
    (FiniteRatio.inv_lt_inv FiniteRatio.zero_lt_one larger)

private theorem square_lt_one {x : FiniteRatio} (h0 : Le zero x) (h : Lt x one) :
    Lt (x.mul x) one :=
  FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_congr (equivalent_refl _)
    (rationalRingLaws.mul_one x) (FiniteRatio.mul_le_mul_of_nonneg_left h0 h.left)) h

private theorem twofold_lt_one : Lt twofold one :=
  have less : Lt (natural five) (natural n12) :=
    FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm
      (equivalent_trans (natural_eq nat_sixth) (natural_add five seven)))
      (FiniteRatio.lt_add_of_pos (natural_pos (Nat.succ_ne_zero _)) (natural five))
  have pi12 : Lt zero (natural n12).inv := FiniteRatio.inv_pos_iff.mpr
    (natural_pos (Nat.succ_ne_zero _))
  FiniteRatio.lt_congr (rationalRingLaws.mul_comm _ _)
    (equivalent_trans (rationalRingLaws.mul_comm _ _) (natural_inv _))
    (FiniteRatio.mul_lt_mul_of_pos_left pi12 less)

private theorem nonneg_inv (n : Nat) : Le zero (natural n.succ).inv :=
  FiniteRatio.le_of_lt (FiniteRatio.inv_pos_iff.mpr (natural_pos (Nat.succ_ne_zero n)))

/-- `2 arctan(1/5) = arctan(5/12)`. -/
theorem two_arctan_fifth : convergentRing.eqv
    (convergentRing.add (arctanAt fifth) (arctanAt fifth)) (arctanAt twofold) :=
  add_at (square_lt_one (nonneg_inv _) (inv_lt_one _)) twofold_eq

/-- `2 arctan(5/12) = arctan(120/119)`. -/
theorem two_arctan_twofold : convergentRing.eqv
    (convergentRing.add (arctanAt twofold) (arctanAt twofold)) (arctanAt fourfold) :=
  add_at (square_lt_one (FiniteRatio.mul_nonneg
    (FiniteRatio.le_of_lt (natural_pos (Nat.succ_ne_zero _))) (nonneg_inv _)) twofold_lt_one)
    fourfold_eq

/-- `arctan(1/239) + arctan 1 = arctan(120/119)`. -/
theorem arctan_correction_add_one : convergentRing.eqv
    (convergentRing.add (arctanAt correction) (arctanAt one)) (arctanAt fourfold) :=
  add_at (FiniteRatio.lt_congr (equivalent_symm (rationalRingLaws.mul_one _)) (equivalent_refl one)
    (inv_lt_one _)) correction_eq

private theorem constant_eq {a b : FiniteRatio} (h : Equivalent a b) :
    convergentRing.eqv (constantSequence a) (constantSequence b) :=
  RatioInterval.Sequence.overlap_const h

/-- Machin's formula on the point domains. -/
private theorem machin_at : convergentRing.eqv piElement (convergentRing.add
    (convergentRing.mul (constantSequence (natural sixteen)) (arctanAt fifth))
    (convergentRing.neg (convergentRing.mul (constantSequence (natural four))
      (arctanAt correction)))) :=
  let N := constantSequence (natural four)
  let S := constantSequence (natural sixteen)
  let q := arctanAt one
  let A := arctanAt fifth
  let B := arctanAt correction
  let C := arctanAt twofold
  let E := arctanAt fourfold
  have n4 : convergentRing.eqv N (convergentRing.add
      (convergentRing.add convergentRing.one convergentRing.one)
      (convergentRing.add convergentRing.one convergentRing.one)) :=
    constant_eq natural_four
  have s16 : convergentRing.eqv S (convergentRing.mul N N) :=
    convergentRingLaws.trans (b := constantSequence ((natural four).mul (natural four)))
      (constant_eq (natural_mul four four)) (RatioInterval.Sequence.overlap_const_mul _ _)
  have pq : convergentRing.eqv piElement (convergentRing.mul N q) :=
    overlap_pi (inside_refl (point one))
  have cd : convergentRing.eqv C (convergentRing.add A A) :=
    convergentRingLaws.symm two_arctan_fifth
  have quarter : convergentRing.eqv q (convergentRing.add
      (convergentRing.add (convergentRing.add A A) (convergentRing.add A A))
      (convergentRing.neg B)) :=
    LinearForms.proveOf₄ convergentRingLaws
      (.cons A (.cons B (.cons C (.cons E (.cons q (.nil convergentRing))))))
      e4 (((e0.add e0).add (e0.add e0)).add e1.neg)
      .one (e1.add e4) e3 Expr.one.neg (e2.add e2) e3
      (Expr.one.add .one) e2 (e0.add e0) .zero .zero .zero
      arctan_correction_add_one two_arctan_twofold cd (convergentRingLaws.refl _) rfl
  convergentRingLaws.trans pq (LinearForms.proveOf₄ convergentRingLaws
    (.cons A (.cons B (.cons N (.cons S (.cons q (.nil convergentRing))))))
    (e2.mul e4) ((e3.mul e0).add (e2.mul e1).neg)
    e2 e4 (((e0.add e0).add (e0.add e0)).add e1.neg)
    e0.neg e3 (e2.mul e2)
    (e2.mul e0).neg e2 ((Expr.one.add .one).add (Expr.one.add .one)) .zero .zero .zero
    quarter s16 n4 (convergentRingLaws.refl _) rfl)

/-- Machin's formula `pi = 16 arctan(1/5) - 4 arctan(1/239)`. The two arctangents may be computed on
any intervals that contain the arguments. -/
theorem machin_formula (hD : Inside (point fifth) D) (hE : Inside (point correction) E) :
    RatioInterval.Sequence.Overlap pi (RatioInterval.Sequence.add
      (RatioInterval.Sequence.mul (const (natural sixteen)) ((arctan D).value fifth))
      (RatioInterval.Sequence.neg (RatioInterval.Sequence.mul (const (natural four))
        ((arctan E).value correction)))) :=
  let A : ConvergentSequence := (arctan D).element hD
  let B : ConvergentSequence := (arctan E).element hE
  have a : convergentRing.eqv (arctanAt fifth) A :=
    Arctangent.overlap_arctan_value (inside_refl _) hD
  have b : convergentRing.eqv (arctanAt correction) B :=
    Arctangent.overlap_arctan_value (inside_refl _) hE
  convergentRingLaws.trans machin_at (convergentRingLaws.add_congr
    (convergentRingLaws.mul_congr (convergentRingLaws.refl _) a)
    (convergentRingLaws.neg_congr (convergentRingLaws.mul_congr (convergentRingLaws.refl _) b)))

/-! ### The rational enclosure -/

private theorem scale_const {c a : FiniteRatio} {y : Nat → RatioInterval} (cy : Convergent y)
    (hc : Le zero c) (h : AtMost (const a) y) :
    AtMost (const (c.mul a)) (RatioInterval.Sequence.mul (const c) y) :=
  (AtMost.of_overlap (RatioInterval.Sequence.overlap_const_mul c a)).trans
    (convergent_const _).nested ((convergent_const c).mul (convergent_const a))
    ((convergent_const c).mul cy).nested (h.scale hc)

private theorem scale_const' {c a : FiniteRatio} {y : Nat → RatioInterval} (cy : Convergent y)
    (hc : Le zero c) (h : AtMost y (const a)) :
    AtMost (RatioInterval.Sequence.mul (const c) y) (const (c.mul a)) :=
  (h.scale hc).trans ((convergent_const c).mul cy).nested
    ((convergent_const c).mul (convergent_const a)) (convergent_const _).nested
    (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm
      (RatioInterval.Sequence.overlap_const_mul c a)))

private theorem weak_bounds (M : Nat) : And (AtMost (const (machinEnclosure M).lower) pi)
    (AtMost pi (const (machinEnclosure M).upper)) :=
  let A := arctanAt fifth
  let B := arctanAt correction
  have a := Arctangent.arctan_bounds (inside_refl (point fifth)) M
  have b := Arctangent.arctan_bounds (inside_refl (point correction)) M
  have p16 : Le zero (natural sixteen) := FiniteRatio.le_of_lt (natural_pos (Nat.succ_ne_zero _))
  have p4 : Le zero (natural four) := FiniteRatio.le_of_lt (natural_pos (Nat.succ_ne_zero _))
  let R := convergentRing.add
    (convergentRing.mul (constantSequence (natural sixteen)) A)
    (convergentRing.neg (convergentRing.mul (constantSequence (natural four)) B))
  have cp := isDyadic_pi.convergent
  And.intro
    (((scale_const A.property p16 a.left).add (scale_const' B.property p4 b.right).neg).trans
      (convergent_const _).nested R.property cp.nested
      (AtMost.of_overlap (RatioInterval.Sequence.overlap_symm machin_at)))
    ((AtMost.of_overlap machin_at).trans cp.nested R.property (convergent_const _).nested
      ((scale_const' A.property p16 a.right).add (scale_const B.property p4 b.left).neg))

/-- Machin's enclosure is strict: for every `M` the number `pi` lies strictly between the endpoints
of the interval `machinEnclosure M`. -/
theorem machinEnclosure_lt_pi (M : Nat) : And (Precedes (const (machinEnclosure M).lower) pi)
    (Precedes pi (const (machinEnclosure M).upper)) :=
  have step := Arithmetic.Machin.machinEnclosure_strict M
  have later := weak_bounds M.succ
  have cp := isDyadic_pi.convergent
  And.intro
    ((RatioInterval.Sequence.precedes_const_iff.mpr step.left).trans_atMost (convergent_const _)
      (convergent_const _).nested cp later.left)
    (later.right.trans_precedes cp (convergent_const _).nested (convergent_const _)
      (RatioInterval.Sequence.precedes_const_iff.mpr step.right.right))

/-- Every interval of Machin's rational enclosure meets every computed interval of `pi`. -/
theorem overlap_machinEnclosure (M n : Nat) : Overlap (machinEnclosure M) (pi n) :=
  have b := weak_bounds M
  And.intro (b.left n) (b.right n)

/-- Machin's enclosure is a convergent sequence of intervals. -/
theorem convergent_machinEnclosure : Convergent machinEnclosure :=
  RatioInterval.Sequence.convergent_of_modulus
    (fun M =>
      have step := Arithmetic.Machin.machinEnclosure_strict M
      FiniteRatio.le_trans (FiniteRatio.le_of_lt step.left)
        (FiniteRatio.le_trans (FiniteRatio.le_of_lt step.right.left)
          (FiniteRatio.le_of_lt step.right.right)))
    Arithmetic.Machin.machinEnclosure_nested Arithmetic.Machin.machinEnclosure_modulus

/-- Machin's enclosure represents the number `pi`: a convergent sequence `y` of intervals equals
`pi` exactly when it meets every interval of the enclosure at every level. -/
theorem overlap_pi_iff_machinEnclosure {y : Nat → RatioInterval} (cy : Convergent y) :
    Iff (RatioInterval.Sequence.Overlap y pi) (∀ M n, Overlap (machinEnclosure M) (y n)) :=
  have cp := isDyadic_pi.convergent
  have cm := convergent_machinEnclosure
  have same : RatioInterval.Sequence.Overlap machinEnclosure pi :=
    fun n => overlap_machinEnclosure n n
  Iff.intro
    (fun h M n => RatioInterval.Sequence.overlap_levels cm.nested cy.nested
      (overlap_trans_of_convergent cm.nested cp cy.nested same
        (RatioInterval.Sequence.overlap_symm h)) M n)
    (fun h => overlap_trans_of_convergent cy.nested cm cp.nested
      (fun n => RatioInterval.overlap_symm (h n n)) same)

end Omega.Pi
