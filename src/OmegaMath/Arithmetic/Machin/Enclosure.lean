/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaMath.Algebra.QuadraticExt.Polynomial
import OmegaMath.Algebra.FiniteRatioDenominatorClear
public import OmegaMath.Arithmetic.ContinuedFraction.Tangent
public import OmegaMath.Arithmetic.Machin.AlternatingSum

/-!
Omega original.

The interval between consecutive partial sums of `16 arctan(1/5) - 4 arctan(1/239)`, stated with
exact ratios only. Its width has a closed form, the intervals are strictly nested, each step
divides the width by more than twenty-five, and an explicit index reaches any positive precision.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.Machin

open FiniteRatio (Le Lt Equivalent zero one)
open MachinNumerals (two five n239)
open Polynomial (Variables Expr e0 e1 e2 e3 e4 e5)

/-! ### Natural numbers as ratios -/

/-- A natural number as a ratio. -/
def natural (n : Nat) : FiniteRatio := FiniteRatio.ofInt (Int.ofNat n)

private theorem natural_add (a b : Nat) :
    Equivalent (natural (a.add b)) ((natural a).add (natural b)) :=
  IntRatio.Equivalent.symm
    (IntRatio.value_add_same (Int.ofNat a) (Int.ofNat b) Nat.zero.succ)

/-- The ratio of a product of natural numbers is the product of their ratios. -/
theorem natural_mul (a b : Nat) :
    Equivalent (natural (a.mul b)) ((natural a).mul (natural b)) :=
  Eq.subst (motive := fun r => IntRatio.Equivalent (natural (a.mul b)).toRatio r)
    (IntRatio.value_mul (Int.ofNat a) (Int.ofNat b) Nat.zero.succ Nat.zero.succ).symm
    (IntRatio.equivalent_refl (natural (a.mul b)).toRatio)

/-- A nonzero natural number is a positive ratio. -/
theorem natural_pos {n : Nat} (h : Not (Eq n Nat.zero)) : Lt zero (natural n) :=
  And.intro (FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.NonNeg.mk n))
    (fun e => h (Int.ofNat_inj.mp
      (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp (FiniteRatio.equivalent_symm e))))

private theorem natural_lt {a b : Nat} (h : Nat.lt a b) : Lt (natural a) (natural b) :=
  (Nat.le.dest h).elim (fun k hk =>
    have sum : Eq (a.add k.succ) b := (Nat.succ_add a k).symm.trans hk
    Eq.subst (motive := fun n => Lt (natural a) (natural n)) sum
      (FiniteRatio.lt_congr (FiniteRatio.equivalent_refl _)
        (FiniteRatio.equivalent_symm (natural_add a k.succ))
        (FiniteRatio.lt_add_of_pos (natural_pos (Nat.succ_ne_zero k)) (natural a))))

private theorem natural_le {a b : Nat} (h : Nat.le a b) : Le (natural a) (natural b) :=
  (Nat.lt_or_eq_of_le h).elim (fun g => (natural_lt g).left)
    (fun e => FiniteRatio.le_of_eq (congrArg natural e))

private theorem inv_lt_inv {a b : FiniteRatio} (ha : Lt zero a) (h : Lt a b) :
    Lt b.inv a.inv :=
  And.intro (FiniteRatio.inv_le_inv_of_pos ha h.left)
    (fun e => h.right (FiniteRatio.equivalent_symm
      (FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm (FiniteRatio.inv_inv b))
        (FiniteRatio.equivalent_trans (FiniteRatio.inv_congr e) (FiniteRatio.inv_inv a)))))

private theorem inv_one : Equivalent one.inv one :=
  FiniteRatio.equivalent_symm (FiniteRatio.equivalent_inv_of_mul_eq_one (FiniteRatio.one_mul one))

/-! ### The terms `x^(2k+1) / (2k+1)` -/

/-- The power of a ratio with a natural exponent. -/
def power (x : FiniteRatio) (n : Nat) : FiniteRatio := Nat.rec one (fun _ y => y.mul x) n

/-- The odd number `2k + 1`. -/
def oddNumber (k : Nat) : Nat := (k.add k).succ

/-- The term `x^(2k+1) / (2k+1)`. -/
def oddTerm (x : FiniteRatio) (k : Nat) : FiniteRatio :=
  (power x (oddNumber k)).mul (natural (oddNumber k)).inv

private theorem oddNumber_succ (k : Nat) : Eq (oddNumber k.succ) (oddNumber k).succ.succ :=
  congrArg (fun n : Nat => n.succ.succ) (Nat.succ_add k k)

private theorem power_pos {x : FiniteRatio} (hx : Lt zero x) (n : Nat) : Lt zero (power x n) :=
  Nat.rec (motive := fun n => Lt zero (power x n)) FiniteRatio.zero_lt_one
    (fun _ ih => FiniteRatio.mul_pos ih hx) n

/-- For positive `x` every term is positive. -/
theorem oddTerm_pos {x : FiniteRatio} (hx : Lt zero x) (k : Nat) : Lt zero (oddTerm x k) :=
  FiniteRatio.mul_pos (power_pos hx (oddNumber k))
    (FiniteRatio.inv_pos_iff.mpr (natural_pos (Nat.succ_ne_zero (k.add k))))

/-- For positive `x`, each term is less than `x²` times the one before it. -/
theorem oddTerm_succ_lt {x : FiniteRatio} (hx : Lt zero x) (k : Nat) :
    Lt (oddTerm x k.succ) ((x.mul x).mul (oddTerm x k)) :=
  let law := rationalRingLaws
  let n := oddNumber k
  let y := power x n
  let u := (natural n).inv
  let v := (natural n.succ.succ).inv
  have hy : Lt zero ((y.mul x).mul x) :=
    FiniteRatio.mul_pos (FiniteRatio.mul_pos (power_pos hx n) hx) hx
  have small : Lt v u := inv_lt_inv (natural_pos (Nat.succ_ne_zero (k.add k)))
    (natural_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n)))
  let vars := Variables.cons y (Variables.cons x (Variables.cons u (Variables.nil rationalRing)))
  Eq.subst (motive := fun m => Lt ((power x m).mul (natural m).inv) ((x.mul x).mul (y.mul u)))
    (oddNumber_succ k).symm
    (FiniteRatio.lt_congr (law.refl (((y.mul x).mul x).mul v))
      (Polynomial.prove rationalRing law vars (((e0.mul e1).mul e1).mul e2)
        ((e1.mul e1).mul (e0.mul e2)) rfl)
      (FiniteRatio.mul_lt_mul_of_pos_left hy small))

private theorem square_le_one {x : FiniteRatio} (hx : Lt zero x) (h : Le x one) :
    Le (x.mul x) one :=
  FiniteRatio.le_congr (rationalRingLaws.refl _) (FiniteRatio.one_mul one)
    (FiniteRatio.mul_le_mul h h hx.left FiniteRatio.zero_le_one)

/-- For `0 < x ≤ 1` the terms are positive and strictly decreasing. -/
theorem oddTerm_drops {x : FiniteRatio} (hx : Lt zero x) (h : Le x one) (k : Nat) :
    Drops (oddTerm x) k :=
  And.intro (oddTerm_pos hx k.succ)
    (FiniteRatio.lt_of_lt_of_le (oddTerm_succ_lt hx k)
      (FiniteRatio.le_congr (rationalRingLaws.refl _) (FiniteRatio.one_mul (oddTerm x k))
        (FiniteRatio.mul_le_mul_of_nonneg_right (oddTerm_pos hx k).left (square_le_one hx h))))

/-! ### Combinations of two arcs -/

/-- The bracket of `p arctan x - q arctan y` by consecutive partial sums. -/
def arcEnclosure (p q x y : FiniteRatio) (M : Nat) : RatioInterval :=
  envelope p q (oddTerm x) (oddTerm y) M

variable {p q x y : FiniteRatio}

/-- The width is `p x^(2M+1) / (2M+1) + q y^(2M+1) / (2M+1)`. -/
theorem arcEnclosure_width (hx : Lt zero x) (hy : Lt zero y) (M : Nat) :
    Equivalent (arcEnclosure p q x y M).width
      ((p.mul (oddTerm x M)).add (q.mul (oddTerm y M))) :=
  envelope_width (oddTerm_pos hx M).left (oddTerm_pos hy M).left

/-- For positive weights and `0 < y ≤ x`, each step multiplies the width by less than `x²`. -/
theorem arcEnclosure_width_succ_lt (hp : Lt zero p) (hq : Lt zero q) (hy : Lt zero y)
    (hyx : Le y x) (M : Nat) :
    Lt (arcEnclosure p q x y M.succ).width ((x.mul x).mul (arcEnclosure p q x y M).width) :=
  let law := rationalRingLaws
  let s := oddTerm x M
  let t := oddTerm y M
  let k := x.mul x
  have hx : Lt zero x := FiniteRatio.lt_of_lt_of_le hy hyx
  have ht := oddTerm_pos hy M
  have second : Le (oddTerm y M.succ) (k.mul t) :=
    FiniteRatio.le_trans (oddTerm_succ_lt hy M).left
      (FiniteRatio.mul_le_mul_of_nonneg_right ht.left
        (FiniteRatio.mul_le_mul hyx hyx hy.left hx.left))
  let vars := Variables.cons p (Variables.cons q (Variables.cons k (Variables.cons s
    (Variables.cons t (Variables.nil rationalRing)))))
  FiniteRatio.lt_congr (law.symm (arcEnclosure_width hx hy M.succ))
    (law.trans (Polynomial.prove rationalRing law vars
        ((e0.mul (e2.mul e3)).add (e1.mul (e2.mul e4)))
        (e2.mul ((e0.mul e3).add (e1.mul e4))) rfl)
      (law.mul_congr (law.refl k) (law.symm (arcEnclosure_width hx hy M))))
    (FiniteRatio.add_lt_add_of_lt_of_le
      (FiniteRatio.mul_lt_mul_of_pos_left hp (oddTerm_succ_lt hx M))
      (FiniteRatio.mul_le_mul_of_nonneg_left hq.left second))

/-- For positive weights and `0 < y ≤ x`, the width at `M` is at most `(p + q) x · x^(2M)`. -/
theorem arcEnclosure_width_le (hp : Lt zero p) (hq : Lt zero q) (hy : Lt zero y)
    (hyx : Le y x) (M : Nat) :
    Le (arcEnclosure p q x y M).width (((p.add q).mul x).mul (power (x.mul x) M)) :=
  let law := rationalRingLaws
  let k := x.mul x
  let c := (p.add q).mul x
  have hx : Lt zero x := FiniteRatio.lt_of_lt_of_le hy hyx
  have first (z : FiniteRatio) : Equivalent (oddTerm z Nat.zero) z :=
    law.trans (law.mul_congr (FiniteRatio.one_mul z) inv_one) (law.mul_one z)
  have start : Le (arcEnclosure p q x y Nat.zero).width (c.mul one) :=
    FiniteRatio.le_congr
      (law.symm (law.trans (arcEnclosure_width hx hy Nat.zero)
        (law.add_congr (law.mul_congr (law.refl p) (first x))
          (law.mul_congr (law.refl q) (first y)))))
      (law.trans (law.symm (law.add_mul p q x)) (law.symm (law.mul_one c)))
      (FiniteRatio.add_le_add_left (FiniteRatio.mul_le_mul_of_nonneg_left hq.left hyx) (p.mul x))
  Nat.rec (motive := fun M => Le (arcEnclosure p q x y M).width (c.mul (power k M))) start
    (fun M ih =>
      let vars := Variables.cons k (Variables.cons c (Variables.cons (power k M)
        (Variables.nil rationalRing)))
      FiniteRatio.le_trans (arcEnclosure_width_succ_lt hp hq hy hyx M).left
        (FiniteRatio.le_congr (law.refl _)
          (Polynomial.prove rationalRing law vars (e0.mul (e1.mul e2)) (e1.mul (e2.mul e0)) rfl)
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.mul_pos hx hx).left ih))) M

/-! ### The Machin combination -/

/-- The number sixteen. -/
def sixteen : Nat := (two.mul two).mul (two.mul two)

/-- The number four. -/
def four : Nat := two.mul two

/-- The interval `[L_M, U_M]` between the two combinations of consecutive partial sums of
`16 arctan(1/5) - 4 arctan(1/239)`. -/
def machinEnclosure : Nat → RatioInterval :=
  arcEnclosure (natural sixteen) (natural four) (natural five).inv (natural n239).inv

/-- The endpoints written out with `A M`, the alternating sum of the first `M` terms. -/
theorem machinEnclosure_endpoints (M : Nat) :
    let A := partialSum (oddTerm (natural five).inv)
    let B := partialSum (oddTerm (natural n239).inv)
    let p := natural sixteen
    let q := natural four
    And
      (Eq (machinEnclosure M).lower
        ((p.mul (FiniteRatio.min (A M) (A M.succ))).sub
          (q.mul (FiniteRatio.max (B M) (B M.succ)))))
      (Eq (machinEnclosure M).upper
        ((p.mul (FiniteRatio.max (A M) (A M.succ))).sub
          (q.mul (FiniteRatio.min (B M) (B M.succ))))) :=
  And.intro rfl rfl

private theorem sixteen_pos : Lt zero (natural sixteen) := natural_pos (Nat.succ_ne_zero _)
private theorem four_pos : Lt zero (natural four) := natural_pos (Nat.succ_ne_zero _)
private theorem five_pos : Lt zero (natural five).inv :=
  FiniteRatio.inv_pos_iff.mpr (natural_pos (Nat.succ_ne_zero _))
private theorem n239_pos : Lt zero (natural n239).inv :=
  FiniteRatio.inv_pos_iff.mpr (natural_pos (Nat.succ_ne_zero _))

private theorem five_le_n239 : Nat.le five n239 :=
  Nat.le_trans (Nat.le_add_left five five)
    (Nat.le_trans (Nat.le_refl MachinNumerals.ten)
      (Nat.le_trans (Nat.le_mul_of_pos_left MachinNumerals.ten
        (Nat.zero_lt_succ (((two.mul MachinNumerals.ten).add two))))
        (Nat.le_add_right _ MachinNumerals.nine)))

private theorem arc_order : Le (natural n239).inv (natural five).inv :=
  FiniteRatio.inv_le_inv_of_pos (natural_pos (Nat.succ_ne_zero _)) (natural_le five_le_n239)

private theorem inv_le_one {n : Nat} (h : Not (Eq n Nat.zero)) : Le (natural n).inv one :=
  FiniteRatio.le_congr (FiniteRatio.equivalent_refl _) inv_one
    (FiniteRatio.inv_le_inv_of_pos FiniteRatio.zero_lt_one
      (natural_le (Nat.pos_of_ne_zero h)))

/-- The lower endpoints strictly increase, the upper endpoints strictly decrease, and every lower
endpoint is strictly below its upper one: `L_M < L_(M+1) < U_(M+1) < U_M`. -/
theorem machinEnclosure_strict (M : Nat) :
    And (Lt (machinEnclosure M).lower (machinEnclosure M.succ).lower)
      (And (Lt (machinEnclosure M.succ).lower (machinEnclosure M.succ).upper)
        (Lt (machinEnclosure M.succ).upper (machinEnclosure M).upper)) :=
  envelope_strict sixteen_pos four_pos
    (oddTerm_drops five_pos (inv_le_one (Nat.succ_ne_zero _)) M)
    (oddTerm_drops n239_pos (inv_le_one (Nat.succ_ne_zero _)) M)

/-- Every later interval lies inside every earlier one. -/
theorem machinEnclosure_nested : RatioInterval.Sequence.Nested machinEnclosure :=
  envelope_nested sixteen_pos four_pos
    (oddTerm_drops five_pos (inv_le_one (Nat.succ_ne_zero _)))
    (oddTerm_drops n239_pos (inv_le_one (Nat.succ_ne_zero _)))

private theorem power_inv (n k : Nat) :
    Equivalent (power (natural n).inv k) (natural (n.pow k)).inv :=
  let law := rationalRingLaws
  Nat.rec (motive := fun k => Equivalent (power (natural n).inv k) (natural (n.pow k)).inv)
    (law.symm inv_one)
    (fun k ih => law.trans (law.mul_congr ih (law.refl (natural n).inv))
      (law.trans (law.symm (FiniteRatio.inv_mul (natural (n.pow k)) (natural n)))
        (FiniteRatio.inv_congr (law.symm (natural_mul (n.pow k) n))))) k

private theorem oddTerm_inv (n k : Nat) :
    Equivalent (oddTerm (natural n).inv k)
      (natural ((n.pow (oddNumber k)).mul (oddNumber k))).inv :=
  let law := rationalRingLaws
  let o := oddNumber k
  law.trans (law.mul_congr (power_inv n o) (law.refl (natural o).inv))
    (law.trans (law.symm (FiniteRatio.inv_mul (natural (n.pow o)) (natural o)))
      (FiniteRatio.inv_congr (law.symm (natural_mul (n.pow o) o))))

/-- The width is `16 / (5^(2M+1) (2M+1)) + 4 / (239^(2M+1) (2M+1))`. -/
theorem machinEnclosure_width (M : Nat) :
    let o := oddNumber M
    Equivalent (machinEnclosure M).width
      (((natural sixteen).mul (natural ((five.pow o).mul o)).inv).add
        ((natural four).mul (natural ((n239.pow o).mul o)).inv)) :=
  let law := rationalRingLaws
  law.trans (arcEnclosure_width five_pos n239_pos M)
    (law.add_congr (law.mul_congr (law.refl _) (oddTerm_inv five M))
      (law.mul_congr (law.refl _) (oddTerm_inv n239 M)))

private theorem square_five :
    Equivalent ((natural five).inv.mul (natural five).inv) (natural (five.mul five)).inv :=
  let law := rationalRingLaws
  law.trans (law.symm (FiniteRatio.inv_mul (natural five) (natural five)))
    (FiniteRatio.inv_congr (law.symm (natural_mul five five)))

/-- Each step makes the width less than one twenty-fifth of what it was. -/
theorem machinEnclosure_width_succ_lt (M : Nat) :
    Lt (machinEnclosure M.succ).width
      ((natural (five.mul five)).inv.mul (machinEnclosure M).width) :=
  let law := rationalRingLaws
  FiniteRatio.lt_congr (law.refl _) (law.mul_congr square_five (law.refl _))
    (arcEnclosure_width_succ_lt sixteen_pos four_pos n239_pos arc_order M)

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
private theorem weight_sum :
    Equivalent ((natural sixteen).add (natural four)) ((natural four).mul (natural five)) :=
  FiniteRatio.equivalent_trans (FiniteRatio.equivalent_symm (natural_add sixteen four))
    (natural_mul four five)

/-- The width is at most `4 / 25^M`. -/
theorem machinEnclosure_width_le (M : Nat) :
    Le (machinEnclosure M).width
      ((natural four).mul (natural ((five.mul five).pow M)).inv) :=
  let law := rationalRingLaws
  let u := (natural five).inv
  let c := natural four
  have front : Equivalent (((natural sixteen).add c).mul u) c :=
    law.trans (law.mul_congr weight_sum (law.refl u))
      (law.trans (law.mul_assoc c (natural five) u)
        (law.trans (law.mul_congr (law.refl c) (FiniteRatio.mul_inv_cancel_of_ne
          (FiniteRatio.ne_zero_of_pos (natural_pos (Nat.succ_ne_zero _))))) (law.mul_one c)))
  have powers : Equivalent (power (u.mul u) M) (natural ((five.mul five).pow M)).inv :=
    law.trans (Nat.rec (motive := fun M => Equivalent (power (u.mul u) M)
        (power (natural (five.mul five)).inv M)) (law.refl one)
      (fun _ ih => law.mul_congr ih square_five) M) (power_inv (five.mul five) M)
  FiniteRatio.le_congr (law.refl _) (law.mul_congr front powers)
    (arcEnclosure_width_le sixteen_pos four_pos n239_pos arc_order M)

/-! ### Reaching a given precision -/

/-- For `ε = a / b`, the index `log₂(4b / a) / 4 + 1`, computed with natural division. -/
def machinPrecision (ε : FiniteRatio) : Nat :=
  ((((four.mul ε.denPred.succ).div ε.num.natAbs).log2).div four).succ

private theorem precision_bound (a b : Nat) (ha : Not (Eq a Nat.zero)) :
    Nat.lt b (a.mul ((five.mul five).pow ((((b.div a).log2).div four).succ))) :=
  let n := b.div a
  let l := n.log2
  let M := (l.div four).succ
  have below : Nat.lt b (a.mul n.succ) := Nat.lt_mul_div_succ b (Nat.pos_of_ne_zero ha)
  have index : Nat.lt l (four.mul M) :=
    Nat.lt_mul_div_succ l (Nat.pos_of_ne_zero (Nat.succ_ne_zero _))
  have small : Nat.le n.succ (two.pow l.succ) := Nat.lt_log2_self
  have base : Nat.le (two.pow four) (five.mul five) := Nat.le_of_ble_eq_true rfl
  have grow : Nat.le (two.pow l.succ) ((five.mul five).pow M) :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (Nat.succ_ne_zero _)) index)
      (Eq.subst (motive := fun k => Nat.le k ((five.mul five).pow M)) (Nat.pow_mul two four M).symm
        (Nat.pow_le_pow_left base M))
  Nat.lt_of_lt_of_le below (Nat.mul_le_mul_left a (Nat.le_trans small grow))

private theorem positive_num {ε : FiniteRatio} (h : Lt zero ε) :
    And (Eq ε.num (Int.ofNat ε.num.natAbs)) (Not (Eq ε.num.natAbs Nat.zero)) :=
  And.intro
    (Int.NonNeg.rec (motive := fun a _ => Eq a (Int.ofNat a.natAbs)) (fun _ => rfl)
      (FiniteRatio.zero_le_iff_num_nonneg.mp h.left))
    (fun e => FiniteRatio.ne_zero_of_pos h
      (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr (Int.natAbs_eq_zero.mp e)))

/-- For every positive `ε`, all widths from index `log₂(4b / a) / 4 + 1` on are below
`ε = a / b`. -/
theorem machinEnclosure_precision (ε : FiniteRatio) (h : Lt zero ε) (N : Nat)
    (bound : Nat.le (machinPrecision ε) N) : Lt (machinEnclosure N).width ε :=
  let law := rationalRingLaws
  let a := ε.num.natAbs
  let b := ε.denPred.succ
  let K := (five.mul five).pow N
  have num := positive_num h
  have base : Not (Eq (five.mul five) Nat.zero) := Nat.succ_ne_zero _
  have count : Nat.lt (four.mul b) (a.mul K) :=
    Nat.lt_of_lt_of_le (precision_bound a (four.mul b) num.right)
      (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (Nat.pos_of_ne_zero base) bound))
  have hK : Not (Eq K Nat.zero) := fun e => Nat.not_lt_zero (four.mul b)
    (Eq.subst (motive := fun k => Nat.lt (four.mul b) k)
      ((congrArg a.mul e).trans (Nat.mul_zero a)) count)
  have value : Equivalent ((natural b).mul ε) (natural a) :=
    law.trans (FiniteRatioDenominatorClear.denominator_mul ε)
      (Eq.subst (motive := fun n => Equivalent (FiniteRatio.ofInt ε.num) (FiniteRatio.ofInt n))
        num.left (law.refl (FiniteRatio.ofInt ε.num)))
  have hKpos := natural_pos hK
  have hb := natural_pos (Nat.succ_ne_zero ε.denPred)
  let c := natural four
  let k := natural K
  let d := natural b
  let vars := Variables.cons d (Variables.cons k (Variables.cons ε (Variables.cons c
    (Variables.cons k.inv (Variables.nil rationalRing)))))
  have cancel : Equivalent ((d.mul k).mul (c.mul k.inv)) (c.mul d) :=
    law.trans (Polynomial.prove rationalRing law vars ((e0.mul e1).mul (e3.mul e4))
        ((e3.mul e0).mul (e1.mul e4)) rfl)
      (law.trans (law.mul_congr (law.refl (c.mul d))
        (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hKpos)))
        (law.mul_one (c.mul d)))
  have scaled : Lt ((d.mul k).mul (c.mul k.inv)) ((d.mul k).mul ε) :=
    FiniteRatio.lt_congr (law.trans (natural_mul four b) (law.symm cancel))
      (law.trans (natural_mul a K) (law.trans (law.mul_congr (law.symm value) (law.refl k))
        (Polynomial.prove rationalRing law vars ((e0.mul e2).mul e1) ((e0.mul e1).mul e2) rfl)))
      (natural_lt count)
  have target : Lt (c.mul k.inv) ε :=
    FiniteRatio.lt_iff_not_le.mpr (fun g => FiniteRatio.lt_iff_not_le.mp scaled
      (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.mul_pos hb hKpos).left g))
  FiniteRatio.lt_of_le_of_lt (machinEnclosure_width_le N) target

/-- The computed index is a modulus: from it on, the width is at most `ε` in absolute value. -/
theorem machinEnclosure_modulus : RatioInterval.Sequence.Modulus machinPrecision machinEnclosure :=
  fun ε h N bound =>
    let law := rationalRingLaws
    have nonneg : Le zero (machinEnclosure N).width :=
      FiniteRatio.le_congr (law.add_zero zero) (law.symm (arcEnclosure_width five_pos n239_pos N))
        (FiniteRatio.add_le_add (FiniteRatio.mul_pos sixteen_pos (oddTerm_pos five_pos N)).left
          (FiniteRatio.mul_pos four_pos (oddTerm_pos n239_pos N)).left)
    FiniteRatio.le_congr (law.symm (FiniteRatio.abs_of_nonneg nonneg)) (law.refl ε)
      (machinEnclosure_precision ε h N bound).left

end Omega.Arithmetic.Machin
