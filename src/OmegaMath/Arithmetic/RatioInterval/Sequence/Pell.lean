/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticPowers

/-!
Omega original.

The intervals between consecutive fractions of the powers of `1 + √2`: their exact widths, the
level at which each fraction has left, and the square of the sequence, which meets the constant 2.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Pell

open Omega.Arithmetic.QuadraticPowers (approximant)
open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans natDiv_le_iff
  natDiv_equivalent_iff)
open Sequence (IsDyadic DyadicRate sample shift shrinking)

private abbrev two : Nat := Nat.one.succ
private abbrev three : Nat := Nat.one.succ.succ
private abbrev five : Nat := three.succ.succ
private abbrev six : Nat := five.succ

/-- The intervals between consecutive fractions of the powers of `1 + √2`. -/
def pell : Nat → RatioInterval := QuadraticPowers.interval Nat.one.succ Nat.one Nat.one

/-- The denominators `1, 2, 5, 12, …` of the powers of `1 + √2`. -/
def denominator (k : Nat) : Nat := (approximant Nat.one.succ Nat.one Nat.one k).denominator

private def numerator (k : Nat) : Nat := (approximant Nat.one.succ Nat.one Nat.one k).numerator

private theorem unit : Eq ((Nat.one.mul Nat.one).add Nat.one) (two.mul (Nat.one.mul Nat.one)) := rfl

private theorem pos : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one

/-- The denominators are positive. -/
theorem denominator_pos (k : Nat) : Nat.lt Nat.zero (denominator k) :=
  Arithmetic.QuadraticPowers.denominator_pos two Nat.one Nat.one pos pos k

private theorem step (k : Nat) :
    And (Eq (numerator k.succ) ((numerator k).add (two.mul (denominator k))))
      (Eq (denominator k.succ) ((numerator k).add (denominator k))) :=
  And.intro
    (congrArg (fun x : Nat => x.add (two.mul (denominator k))) (Nat.one_mul (numerator k)))
    (Eq.map₂ Nat.add (Nat.one_mul (numerator k)) (Nat.one_mul (denominator k)))

/-- `q_k ≤ p_k` and `2 p_k ≤ 3 q_k`. -/
private theorem ratio_bounds (k : Nat) : And (Nat.le (denominator k) (numerator k))
    (Nat.le ((numerator k).add (numerator k))
      ((denominator k).add ((denominator k).add (denominator k)))) :=
  Nat.rec (motive := fun k => And (Nat.le (denominator k) (numerator k))
      (Nat.le ((numerator k).add (numerator k))
        ((denominator k).add ((denominator k).add (denominator k)))))
    (And.intro (Nat.le_refl _) (Nat.le_succ two))
    (fun k ih =>
      let p := numerator k
      let q := denominator k
      let d := q.add q
      have hp : Eq (numerator k.succ) (p.add d) :=
        (step k).left.trans (congrArg p.add (Nat.two_mul q))
      have hq : Eq (denominator k.succ) (p.add q) := (step k).right
      have low : Nat.le (p.add q) (p.add d) := Nat.add_le_add_left (Nat.le_add_left q q) p
      have high : Nat.le ((p.add d).add (p.add d))
          ((p.add q).add ((p.add q).add (p.add q))) :=
        have left : Eq ((p.add d).add (p.add d)) ((p.add p).add (d.add d)) :=
          Nat.add_add_add_comm p d p d
        have right : Eq ((p.add q).add ((p.add q).add (p.add q)))
            ((p.add p).add (d.add (p.add q))) :=
          (Nat.add_assoc (p.add q) (p.add q) (p.add q)).symm.trans
            ((congrArg (fun x : Nat => x.add (p.add q)) (Nat.add_add_add_comm p q p q)).trans
              (Nat.add_assoc (p.add p) d (p.add q)))
        Eq.subst (motive := fun x => Nat.le x _) left.symm
          (Eq.subst (motive := Nat.le _) right.symm
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right ih.left q) d)
              (p.add p)))
      And.intro
        (Eq.subst (motive := fun x => Nat.le x (numerator k.succ)) hq.symm
          (Eq.subst (motive := Nat.le (p.add q)) hp.symm low))
        (Eq.subst (motive := fun x : Nat => Nat.le ((numerator k.succ).add (numerator k.succ))
            (x.add (x.add x))) hq.symm
          (Eq.subst (motive := fun x : Nat => Nat.le (x.add x)
            ((p.add q).add ((p.add q).add (p.add q)))) hp.symm high)))
    k

/-- `k < q_k`. -/
private theorem lt_denominator (k : Nat) : Nat.lt k (denominator k) :=
  Nat.rec (motive := fun k => Nat.lt k (denominator k)) pos
    (fun k ih => Eq.subst (motive := Nat.lt k.succ) (step k).right.symm
      (Eq.subst (motive := fun x => Nat.le x ((numerator k).add (denominator k)))
        (Nat.succ_add Nat.zero k.succ |>.trans (congrArg Nat.succ (Nat.zero_add k.succ)))
        (Nat.add_le_add (Nat.le_trans (denominator_pos k) (ratio_bounds k).left) ih))) k

/-! ### Widths -/

/-- The sequence is ordered, nested and at the dyadic rate. -/
theorem isDyadic_pell : IsDyadic pell :=
  (QuadraticPowers.isDyadic_interval_iff unit pos pos (Nat.le_refl two)).mpr (Nat.le_succ Nat.one)

/-- The width at level `k` is `1 / (q_k q_(k+1))`. -/
theorem width_pell (k : Nat) : Equivalent (pell k).width
    (natDiv Nat.one ((denominator k).mul (denominator k.succ))) :=
  Eq.subst (motive := fun x => Equivalent (pell k).width
      (natDiv x ((denominator k).mul (denominator k.succ))))
    ((Nat.one_mul _).trans (Nat.one_pow k.succ))
    (QuadraticPowers.width_interval unit pos pos k)

private theorem power_bound {n v : Nat} (k : Nat) (hn : Nat.lt Nat.zero n)
    (hv : Nat.lt Nat.zero v) : Equivalent ((natDiv Nat.one n).mul ((natDiv Nat.one v).pow k))
      (natDiv Nat.one (n.mul (v.pow k))) :=
  Eq.subst (motive := fun x => Equivalent ((natDiv Nat.one n).mul ((natDiv Nat.one v).pow k))
      (natDiv x (n.mul (v.pow k)))) ((Nat.one_mul _).trans (Nat.one_pow k))
    (FiniteRatio.natDiv_mul_pow Nat.one Nat.one k hn hv)

/-- The width at level `k` is at most `1 / (2 * 5^k)`, with equality exactly for `k ≤ 1`. -/
theorem width_pell_le (k : Nat) :
    let bound := natDiv Nat.one (Nat.one.succ.mul (Nat.one.succ.succ.succ.succ.pow k))
    And (Le (pell k).width bound) (Iff (Equivalent (pell k).width bound) (Nat.le k Nat.one)) :=
  have e := power_bound (n := two) (v := five) k (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have w := QuadraticPowers.width_interval_le unit pos pos k
  And.intro (FiniteRatio.le_trans w.left (FiniteRatio.le_of_equivalent e))
    ((Iff.intro (fun g => equivalent_trans g (equivalent_symm e))
      (fun g => equivalent_trans g e)).trans w.right)

/-- The width at level `k + 1` is at least `1 / (10 * 6^k)`, with equality exactly for
`k ≤ 1`. -/
theorem le_width_pell (k : Nat) :
    let bound := natDiv Nat.one ((Nat.one.succ.mul Nat.one.succ.succ.succ.succ).mul
      (Nat.one.succ.succ.succ.succ.succ.pow k))
    And (Le bound (pell k.succ).width)
      (Iff (Equivalent bound (pell k.succ).width) (Nat.le k Nat.one)) :=
  have e := power_bound (n := two.mul five) (v := six) k (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
  have w := QuadraticPowers.le_width_interval unit pos pos k
  And.intro (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent e) w.left)
    ((Iff.intro (fun g => equivalent_trans e g)
      (fun g => equivalent_trans (equivalent_symm e) g)).trans w.right)

/-! ### Fractions leave the intervals -/

/-- A fraction whose denominator is less than `q_k` is outside the interval at level `k`. The
endpoint `p_k / q_k` shows that `q_k` cannot be replaced by a larger number. -/
theorem not_mem_pell {k : Nat} {r : FiniteRatio} (l : Nat.lt r.denPred.succ (denominator k)) :
    Not (Mem r (pell k)) := fun m =>
  Nat.not_le_of_lt l (QuadraticPowers.denominator_le_of_mem unit pos m)

/-- A fraction with denominator `n` is outside the interval at every level `k ≥ n`. -/
theorem not_mem_pell_of_le {k : Nat} {r : FiniteRatio} (l : Nat.le r.denPred.succ k) :
    Not (Mem r (pell k)) :=
  not_mem_pell (Arithmetic.lt_of_le_of_lt l (lt_denominator k))

/-- A fraction with denominator `n` is outside the interval at level `k` once
`3 n² < 2 * 5^k`. -/
theorem not_mem_pell_of_power {k : Nat} {r : FiniteRatio}
    (l : Nat.lt (Nat.one.succ.succ.mul (r.denPred.succ.mul r.denPred.succ))
      (Nat.one.succ.mul (Nat.one.succ.succ.succ.succ.pow k))) : Not (Mem r (pell k)) := fun m =>
  let q := denominator k
  let n := r.denPred.succ
  have hq : Nat.le q n := QuadraticPowers.denominator_le_of_mem unit pos m
  have product : Nat.le (two.mul (five.pow k)) (q.mul (denominator k.succ)) :=
    (Arithmetic.QuadraticPowers.sharp_denominator_modulus two Nat.one Nat.one Nat.one unit k).left
  have half : Nat.le (numerator k) (q.add q) :=
    (Arithmetic.le_or_lt (numerator k) (q.add q)).elim (fun g => g) (fun g =>
      have p_ge : Nat.le (q.add q) (numerator k) := Arithmetic.le_of_lt g
      have big : Nat.lt ((q.add q).add q) ((numerator k).add (numerator k)) :=
        Arithmetic.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left q q) p_ge) (q.add q))
          (Nat.add_lt_add_right g (numerator k))
      False.elim (Nat.not_le_of_lt big (Eq.subst (motive := Nat.le _) (Nat.add_assoc q q q).symm
        (ratio_bounds k).right)))
  have next : Nat.le (denominator k.succ) (three.mul q) :=
    Eq.subst (motive := fun x => Nat.le x (three.mul q)) (step k).right.symm
      (Eq.subst (motive := Nat.le ((numerator k).add q))
        ((congrArg (fun x : Nat => x.add q) (Nat.two_mul q).symm).trans (Nat.succ_mul two q).symm)
        (Nat.add_le_add_right half q))
  have small : Nat.le (two.mul (five.pow k)) (three.mul (n.mul n)) :=
    Nat.le_trans product (Nat.le_trans (Nat.mul_le_mul_left q next)
      (Eq.subst (motive := fun x => Nat.le x (three.mul (n.mul n))) (Nat.mul_left_comm three q q)
        (Nat.mul_le_mul_left three (Nat.mul_le_mul hq hq))))
  Nat.not_le_of_lt l small

/-! ### The square meets two -/

/-- The products of the intervals with themselves, from level one on. -/
def square : Nat → RatioInterval := sample (shift Nat.one) (Sequence.mul pell pell)

private theorem nonneg (k : Nat) : Le zero (pell k).lower := QuadraticPowers.lower_nonneg k

private theorem fraction_le (k : Nat) :
    Le (QuadraticPowers.fraction two Nat.one Nat.one k) (natDiv three two) :=
  (natDiv_le_iff (denominator_pos k) (Nat.zero_lt_succ _)).mpr
    (Eq.subst (motive := fun x => Nat.le x (three.mul (denominator k)))
      (Nat.mul_two (numerator k)).symm
      (Eq.subst (motive := Nat.le _) (((Nat.add_assoc _ _ _).symm.trans
        (congrArg (fun x : Nat => x.add (denominator k)) (Nat.two_mul (denominator k)).symm)).trans
          (Nat.succ_mul two (denominator k)).symm) (ratio_bounds k).right))

private theorem magnitude_le (k : Nat) : Le (pell k).magnitude (natDiv three two) :=
  have up : Le (pell k).upper (natDiv three two) :=
    FiniteRatio.max_le (fraction_le k) (fraction_le k.succ)
  have o : Le (pell k).lower (pell k).upper := QuadraticPowers.ordered_interval k
  FiniteRatio.max_le
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg (nonneg k)))
      (FiniteRatio.le_trans o up))
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
      (FiniteRatio.abs_of_nonneg (FiniteRatio.le_trans (nonneg k) o))) up)

/-- The square at level `k` runs from the square of the lower endpoint at level `k + 1` to the
square of the upper one. -/
theorem square_same (k : Nat) : Same (square k)
    ⟨(pell k.succ).lower.mul (pell k.succ).lower, (pell k.succ).upper.mul (pell k.succ).upper⟩ :=
  mul_same_of_nonneg (nonneg _) (nonneg _) (QuadraticPowers.ordered_interval _)
    (QuadraticPowers.ordered_interval _)

/-- The square at level `k` has width at most `3 / (10 * 5^k)`. -/
theorem abs_width_square_le (k : Nat) : Le (square k).width.abs
    (natDiv Nat.one.succ.succ ((Nat.one.succ.mul Nat.one.succ.succ.succ.succ).mul
      (Nat.one.succ.succ.succ.succ.pow k))) :=
  let R := rationalRingLaws
  let I := pell k.succ
  let h := natDiv three two
  let w := natDiv Nat.one (two.mul (five.pow k.succ))
  have hp := (FiniteRatio.natDiv_pow Nat.one (n := five) (Nat.zero_lt_succ _) k.succ).left
  have hw : Le I.width.abs w := FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (QuadraticPowers.abs_width_interval k.succ))
    (width_pell_le k.succ).left
  have part : Le (I.magnitude.mul I.width.abs) (h.mul w) :=
    FiniteRatio.mul_le_mul (magnitude_le k.succ) hw (FiniteRatio.abs_nonneg _)
      (FiniteRatio.natDiv_nonneg _ _)
  have sum : Equivalent (h.add h) (natDiv three Nat.one) := rfl
  have order : Eq (Nat.one.mul (two.mul (five.pow k.succ))) ((two.mul five).mul (five.pow k)) :=
    (Nat.one_mul _).trans ((congrArg two.mul (Nat.mul_comm (five.pow k) five)).trans
      (Nat.mul_assoc two five (five.pow k)).symm)
  have value : Equivalent ((h.mul w).add (h.mul w))
      (natDiv three ((two.mul five).mul (five.pow k))) :=
    R.trans (R.symm (R.add_mul h h w)) (R.trans (R.mul_congr sum (R.refl w))
      (Eq.subst (motive := fun x => Equivalent ((natDiv three Nat.one).mul w) (natDiv three x))
        order (FiniteRatio.natDiv_mul three Nat.one pos
          (Arithmetic.mul_pos (Nat.zero_lt_succ _) hp))))
  FiniteRatio.le_trans (abs_width_mul_le I I)
    (FiniteRatio.le_trans (FiniteRatio.add_le_add part part) (FiniteRatio.le_of_equivalent value))

/-- The square is ordered, nested and at the dyadic rate. -/
theorem isDyadic_square : IsDyadic square :=
  IsDyadic.mk (fun _ => ordered_mul _ _)
    (fun _ _ l => mul_inside (isDyadic_pell.ordered _) (isDyadic_pell.ordered _)
      (isDyadic_pell.nested _ _ (Nat.succ_le_succ l))
      (isDyadic_pell.nested _ _ (Nat.succ_le_succ l)))
    (fun k => FiniteRatio.le_trans (abs_width_square_le k)
      ((natDiv_le_iff (Arithmetic.mul_pos (Nat.zero_lt_succ _)
          (FiniteRatio.natDiv_pow Nat.one (n := five) (Nat.zero_lt_succ _) k).left)
        (Nat.two_pow_pos k)).mpr
        (Eq.subst (motive := Nat.le _) (Nat.one_mul _).symm
          (Nat.mul_le_mul (Nat.le_add_right three (five.add two))
            (Nat.pow_le_pow_left (Nat.le_add_right two three) k)))))

/-- The square contains the constant 2 at every level. -/
theorem overlap_square :
    Sequence.Overlap square (Sequence.const (FiniteRatio.ofInt (Int.ofNat Nat.one.succ))) :=
  fun k => QuadraticPowers.overlap_square unit pos pos k.succ

/-- Without the shift by one level the products are too wide: at level zero the width is `5/4`. -/
theorem square_needs_shift : Not (DyadicRate (Sequence.mul pell pell)) := fun h =>
  let I := pell Nat.zero
  have e : Equivalent (mul I I).width (natDiv five (two.mul two)) :=
    QuadraticPowers.width_square unit pos pos Nat.zero
  Arithmetic.lt_irrefl (two.mul two) ((natDiv_le_iff (Nat.zero_lt_succ _) pos).mp
    (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent e)
      (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (h Nat.zero))))

/-! ### A sum and a product computed -/

/-- The sum of the levels `k + 1` of `pell` and of `[0, 2^-k]` is at the dyadic rate, and its first
interval is `[7/5, 2]`. -/
theorem sum_example :
    let S := Sequence.add (sample (shift Nat.one) pell) (sample (shift Nat.one) shrinking)
    And (IsDyadic S) (Same (S Nat.zero)
      ⟨natDiv Nat.one.succ.succ.succ.succ.succ.succ Nat.one.succ.succ.succ.succ,
        natDiv Nat.one.succ Nat.one⟩) :=
  And.intro (Sequence.isDyadic_add isDyadic_pell Sequence.isDyadic_shrinking)
    (And.intro rfl rfl)

/-- The product of level `k + 1` of `pell` and level `k + 2` of `[0, 2^-k]` is at the dyadic rate,
and its first interval is `[0, 3/8]`. -/
theorem product_example :
    let P := Sequence.mul (sample (shift Nat.one) pell) (sample (shift Nat.one.succ) shrinking)
    And (IsDyadic P) (Same (P Nat.zero)
      ⟨zero, natDiv Nat.one.succ.succ (Nat.one.succ.mul (Nat.one.succ.mul Nat.one.succ))⟩) :=
  And.intro
    (Sequence.isDyadic_mul (s := Nat.one) (t := Nat.zero) isDyadic_pell
      Sequence.isDyadic_shrinking
      (FiniteRatio.le_trans (magnitude_le Nat.one)
        ((natDiv_le_iff (Nat.zero_lt_succ _) pos).mpr (Nat.le_succ three)))
      (FiniteRatio.max_le
        ((natDiv_le_iff (m := Nat.zero) (n := Nat.one) pos pos).mpr (Nat.zero_le _))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
            (FiniteRatio.abs_of_nonneg (FiniteRatio.dyadic_pos two).left))
          (FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le two)))))
    (And.intro rfl rfl)

end Omega.RatioInterval.Pell
