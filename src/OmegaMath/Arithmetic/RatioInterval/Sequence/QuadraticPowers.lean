/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.QuadraticPowers
public import OmegaMath.Arithmetic.Euclidean.NonsquareObstruction
public import OmegaMath.Arithmetic.RatioInterval.Nonnegative
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

The intervals between consecutive fractions `p_k / q_k`, where `(a + b√D)^(k+1) = p_k + q_k √D`.
For `a > 0` and `c = D b² - a² > 0` they are nested around `√D`. Their widths, the widths of their
squares, and the levels at which a given fraction has left are computed exactly or bounded by
powers.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.QuadraticPowers

open Omega.Arithmetic.QuadraticPowers (approximant Ascending Descending ascending_or_descending)
open FiniteRatio (Le Lt Equivalent zero one min max abs natDiv dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans natDiv_le_iff
  natDiv_equivalent_iff)
open Sequence (IsDyadic DyadicRate)

/-- The fraction `p_k / q_k` of `(a + b√D)^(k+1) = p_k + q_k √D`. -/
def fraction (D a b k : Nat) : FiniteRatio :=
  natDiv (approximant D a b k).numerator (approximant D a b k).denominator

/-- The interval between the fractions at `k` and `k + 1`. -/
def interval (D a b : Nat) : Nat → RatioInterval := fun k =>
  ⟨FiniteRatio.min (fraction D a b k) (fraction D a b k.succ),
    FiniteRatio.max (fraction D a b k) (fraction D a b k.succ)⟩

private theorem pow_pos {c : Nat} (hc : Nat.lt Nat.zero c) (k : Nat) :
    Nat.lt Nat.zero (c.pow k) := (FiniteRatio.natDiv_pow Nat.one hc k).left

private theorem lt_of_gap {x w y : Nat} (hw : Nat.lt Nat.zero w) (h : Eq (x.add w) y) :
    Nat.lt x y := Eq.subst (motive := Nat.lt x) h (Nat.add_le_add_left hw x)

/-- The two indices `lo` and `hi` among `k` and `k + 1` that hold the lower and the upper endpoint,
with the exact gaps. -/
private structure Ends (D a b c k lo hi : Nat) : Prop where
  place : Or (And (Eq lo k) (Eq hi k.succ)) (And (Eq lo k.succ) (Eq hi k))
  lower : Eq (interval D a b k).lower (fraction D a b lo)
  upper : Eq (interval D a b k).upper (fraction D a b hi)
  gap : Eq (((approximant D a b lo).numerator.mul (approximant D a b hi).denominator).add
      (b.mul (c.pow k.succ)))
    ((approximant D a b hi).numerator.mul (approximant D a b lo).denominator)
  below : Eq (((approximant D a b lo).numerator.mul (approximant D a b lo).numerator).add
      (c.pow lo.succ))
    (D.mul ((approximant D a b lo).denominator.mul (approximant D a b lo).denominator))
  above : Eq ((D.mul ((approximant D a b hi).denominator.mul
      (approximant D a b hi).denominator)).add (c.pow hi.succ))
    ((approximant D a b hi).numerator.mul (approximant D a b hi).numerator)

section

variable {D a b c : Nat} (h : Eq ((a.mul a).add c) (D.mul (b.mul b)))
  (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c)
include h ha hc

private theorem q_pos (k : Nat) : Nat.lt Nat.zero (approximant D a b k).denominator :=
  Arithmetic.QuadraticPowers.denominator_pos D a b ha
    (Arithmetic.QuadraticPowers.second_pos D a b c h hc) k

omit ha in
private theorem w_pos (k : Nat) : Nat.lt Nat.zero (b.mul (c.pow k)) :=
  Arithmetic.mul_pos (Arithmetic.QuadraticPowers.second_pos D a b c h hc) (pow_pos hc k)

private theorem ends (k : Nat) :
    Exists (fun lo => Exists (fun hi => Ends D a b c k lo hi)) :=
  let x := fraction D a b k
  let y := fraction D a b k.succ
  have qk := q_pos h ha hc k
  have qk' := q_pos h ha hc k.succ
  (ascending_or_descending D a b c h k).elim
    (fun e =>
      have l : Lt x y :=
        (FiniteRatio.natDiv_lt_iff qk qk').mpr (lt_of_gap (w_pos h hc k.succ) e.gap)
      have no : ∀ {P : Prop}, Le y x → P := fun g =>
        False.elim (FiniteRatio.lt_iff_not_le.mp l g)
      Exists.intro k (Exists.intro k.succ (Ends.mk (Or.inl (And.intro rfl rfl))
        ((FiniteRatio.min_cases x y).elim (fun g => g.left) (fun g => no g.right))
        ((FiniteRatio.max_cases x y).elim (fun g => g.left) (fun g => no g.right))
        e.gap e.below e.above)))
    (fun e =>
      have l : Lt y x :=
        (FiniteRatio.natDiv_lt_iff qk' qk).mpr (lt_of_gap (w_pos h hc k.succ) e.gap)
      have no : ∀ {P : Prop}, Le x y → P := fun g =>
        False.elim (FiniteRatio.lt_iff_not_le.mp l g)
      Exists.intro k.succ (Exists.intro k (Ends.mk (Or.inr (And.intro rfl rfl))
        ((FiniteRatio.min_cases x y).elim (fun g => no g.right) (fun g => g.left))
        ((FiniteRatio.max_cases x y).elim (fun g => no g.right) (fun g => g.left))
        e.gap e.below e.above)))

/-! ### Order and nesting -/

omit h ha hc in
/-- The endpoints are in order. -/
theorem ordered_interval : Sequence.Ordered (interval D a b) := fun _ =>
  FiniteRatio.min_le_max _ _

omit h ha hc in
/-- The lower endpoints are nonnegative. -/
theorem lower_nonneg (k : Nat) : Le zero (interval D a b k).lower :=
  FiniteRatio.le_min (FiniteRatio.natDiv_nonneg _ _) (FiniteRatio.natDiv_nonneg _ _)

omit h ha hc in
/-- The fraction at `k` is the endpoint of the interval at level `k` with denominator `q_k`. -/
theorem fraction_mem (k : Nat) : Mem (fraction D a b k) (interval D a b k) :=
  (mem_iff_of_ordered (ordered_interval k)).mpr
    (And.intro (FiniteRatio.min_le_left _ _) (FiniteRatio.le_max_left _ _))

/-- Every interval lies inside the previous ones. -/
theorem nested_interval : Sequence.Nested (interval D a b) :=
  Sequence.nested_of_step (fun k =>
    let f := fraction D a b
    have hq := q_pos h ha hc
    have left : Le (interval D a b k).lower (f k.succ) := FiniteRatio.min_le_right _ _
    have right : Le (f k.succ) (interval D a b k).upper := FiniteRatio.le_max_right _ _
    (ascending_or_descending D a b c h k).elim
      (fun e =>
        have up : Le (f k) (f k.succ.succ) := (natDiv_le_iff (hq _) (hq _)).mpr
          (Arithmetic.le_of_lt (Ascending.two_steps D a b c h ha hc e))
        have down : Le (f k.succ.succ) (f k.succ) := (natDiv_le_iff (hq _) (hq _)).mpr
          (Nat.le.intro (Ascending.next D a b c h e).gap)
        And.intro
          (FiniteRatio.le_min left (FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) up))
          (FiniteRatio.max_le right (FiniteRatio.le_trans down right)))
      (fun e =>
        have down : Le (f k.succ.succ) (f k) := (natDiv_le_iff (hq _) (hq _)).mpr
          (Arithmetic.le_of_lt (Descending.two_steps D a b c h ha hc e))
        have up : Le (f k.succ) (f k.succ.succ) := (natDiv_le_iff (hq _) (hq _)).mpr
          (Nat.le.intro (Descending.next D a b c h e).gap)
        And.intro
          (FiniteRatio.le_min left (FiniteRatio.le_trans left up))
          (FiniteRatio.max_le right (FiniteRatio.le_trans down (FiniteRatio.le_max_left _ _)))))

/-! ### Widths -/

/-- The width at level `k` is `b c^(k+1) / (q_k q_(k+1))`. -/
theorem width_interval (k : Nat) :
    Equivalent (interval D a b k).width
      (natDiv (b.mul (c.pow k.succ))
        ((approximant D a b k).denominator.mul (approximant D a b k.succ).denominator)) :=
  let w := b.mul (c.pow k.succ)
  let q := fun j => (approximant D a b j).denominator
  (ends h ha hc k).elim (fun lo e => e.elim (fun hi e =>
    have value : Equivalent (interval D a b k).width (natDiv w ((q hi).mul (q lo))) :=
      Eq.subst (motive := fun x => Equivalent (x.sub (interval D a b k).lower) _) e.upper.symm
        (Eq.subst (motive := fun x => Equivalent ((fraction D a b hi).sub x) _) e.lower.symm
          (FiniteRatio.natDiv_sub (q_pos h ha hc hi) (q_pos h ha hc lo) e.gap))
    have order : Eq ((q hi).mul (q lo)) ((q k).mul (q k.succ)) := e.place.elim
      (fun g => (Eq.map₂ (fun i j => (q i).mul (q j)) g.right g.left).trans (Nat.mul_comm _ _))
      (fun g => Eq.map₂ (fun i j => (q i).mul (q j)) g.right g.left)
    Eq.subst (motive := fun x => Equivalent (interval D a b k).width (natDiv w x)) order value))

omit h ha hc in
private theorem rearrange (s C X : Nat) :
    Eq ((b.mul C).mul ((s.mul b).mul X)) (C.mul ((s.mul (b.mul b)).mul X)) :=
  (Nat.mul_assoc b C _).trans ((Nat.mul_left_comm b C _).trans (congrArg C.mul
    ((Nat.mul_assoc b (s.mul b) X).symm.trans
      (congrArg (fun x : Nat => x.mul X) (Nat.mul_left_comm b s b)))))

omit h ha hc in
private theorem cancel_le {C x y : Nat} (hC : Nat.lt Nat.zero C) :
    Iff (Nat.le (C.mul x) (C.mul y)) (Nat.le x y) :=
  Iff.intro (fun g => Nat.le_of_mul_le_mul_left g hC) (fun g => Nat.mul_le_mul_left C g)

omit ha in
/-- `b C / Q` against `C / (s b X)` is `s b² X` against `Q`. -/
private theorem compare {s C X Q : Nat} (hs : Nat.lt Nat.zero s) (hC : Nat.lt Nat.zero C)
    (hX : Nat.lt Nat.zero X) (hQ : Nat.lt Nat.zero Q) :
    And (Iff (Le (natDiv (b.mul C) Q) (natDiv C ((s.mul b).mul X)))
        (Nat.le ((s.mul (b.mul b)).mul X) Q))
      (Iff (Le (natDiv C ((s.mul b).mul X)) (natDiv (b.mul C) Q))
        (Nat.le Q ((s.mul (b.mul b)).mul X))) :=
  have hd : Nat.lt Nat.zero ((s.mul b).mul X) :=
    Arithmetic.mul_pos (Arithmetic.mul_pos hs
      (Arithmetic.QuadraticPowers.second_pos D a b c h hc)) hX
  let Y := (s.mul (b.mul b)).mul X
  And.intro
    ((natDiv_le_iff hQ hd).trans
      (Eq.subst (motive := fun x => Iff (Nat.le x (C.mul Q)) (Nat.le Y Q))
        (rearrange (b := b) s C X).symm (cancel_le hC)))
    ((natDiv_le_iff hd hQ).trans
      (Eq.subst (motive := fun x => Iff (Nat.le (C.mul Q) x) (Nat.le Q Y))
        (rearrange (b := b) s C X).symm (cancel_le hC)))

omit h ha hc in
private theorem equivalent_iff {x y : FiniteRatio} {m n : Nat} (h₁ : Iff (Le x y) (Nat.le m n))
    (h₂ : Iff (Le y x) (Nat.le n m)) : Iff (Equivalent x y) (Eq m n) :=
  Iff.intro
    (fun e => Nat.le_antisymm (h₁.mp (FiniteRatio.le_of_equivalent e))
      (h₂.mp (FiniteRatio.ge_of_equivalent e)))
    (fun e => FiniteRatio.le_antisymm (h₁.mpr (Nat.le_of_eq e)) (h₂.mpr (Nat.le_of_eq e.symm)))

omit h hc in
private theorem double_pos : Nat.lt Nat.zero (a.add a) := Nat.le_trans ha (Nat.le_add_right a a)

omit h ha hc in
private theorem only_index {k : Nat} (z : Nat.lt Nat.zero a) (z' : Nat.lt Nat.zero c) :
    Iff (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero)))
      (Nat.le k Nat.one) :=
  Iff.intro (fun o => o.elim (fun l => l) (fun o => False.elim (o.elim
    (fun e => Arithmetic.ne_of_lt z e.symm) (fun e => Arithmetic.ne_of_lt z' e.symm)))) Or.inl

/-- With `c = D b² - a²`, the width at level `k` is at most `(c / (2ab)) * (c / (4a² + c))^k`, with
equality exactly for `k ≤ 1`. -/
theorem width_interval_le (k : Nat) :
    let s := a.add a
    let bound := (natDiv c (s.mul b)).mul ((natDiv c ((s.mul s).add c)).pow k)
    And (Le (interval D a b k).width bound)
      (Iff (Equivalent (interval D a b k).width bound) (Nat.le k Nat.one)) :=
  let s := a.add a
  let R := (s.mul s).add c
  have hs := double_pos ha
  have hb := Arithmetic.QuadraticPowers.second_pos D a b c h hc
  have hR : Nat.lt Nat.zero R := Nat.le_trans hc (Nat.le_add_left c (s.mul s))
  have e := width_interval h ha hc k
  have g : Equivalent ((natDiv c (s.mul b)).mul ((natDiv c R).pow k))
      (natDiv (c.pow k.succ) ((s.mul b).mul (R.pow k))) :=
    Eq.subst (motive := fun x => Equivalent _ (natDiv x ((s.mul b).mul (R.pow k))))
      (Nat.mul_comm c (c.pow k)) (FiniteRatio.natDiv_mul_pow c c k (Arithmetic.mul_pos hs hb) hR)
  have order := compare h hc (X := R.pow k) hs (pow_pos hc k.succ) (pow_pos hR k)
    (Arithmetic.mul_pos (q_pos h ha hc k) (q_pos h ha hc k.succ))
  have sharp := Arithmetic.QuadraticPowers.sharp_denominator_modulus D a b c h k
  And.intro
    (FiniteRatio.le_congr (equivalent_symm e) (equivalent_symm g) (order.left.mpr sharp.left))
    ((Iff.intro (fun x => equivalent_trans (equivalent_symm e) (equivalent_trans x g))
      (fun x => equivalent_trans e (equivalent_trans x (equivalent_symm g)))).trans
      ((equivalent_iff order.left order.right).trans (sharp.right.trans (only_index ha hc))))

/-- With `c = D b² - a²`, the width at level `k + 1` is at least
`(c² / (2ab (4a² + c))) * (c / (4a² + 2c))^k`, with equality exactly for `k ≤ 1`. -/
theorem le_width_interval (k : Nat) :
    let s := a.add a
    let bound := (natDiv (c.mul c) ((s.mul b).mul ((s.mul s).add c))).mul
      ((natDiv c ((s.mul s).add (c.add c))).pow k)
    And (Le bound (interval D a b k.succ).width)
      (Iff (Equivalent bound (interval D a b k.succ).width) (Nat.le k Nat.one)) :=
  let s := a.add a
  let R := (s.mul s).add c
  let U := (s.mul s).add (c.add c)
  let X := R.mul (U.pow k)
  have hs := double_pos ha
  have hb := Arithmetic.QuadraticPowers.second_pos D a b c h hc
  have hR : Nat.lt Nat.zero R := Nat.le_trans hc (Nat.le_add_left c (s.mul s))
  have hU : Nat.lt Nat.zero U := Nat.le_trans (Nat.le_trans hc (Nat.le_add_left c c))
    (Nat.le_add_left (c.add c) (s.mul s))
  have e := width_interval h ha hc k.succ
  have num : Eq ((c.mul c).mul (c.pow k)) (c.pow k.succ.succ) :=
    (Nat.mul_comm (c.mul c) (c.pow k)).trans (Nat.mul_assoc (c.pow k) c c).symm
  have g : Equivalent ((natDiv (c.mul c) ((s.mul b).mul R)).mul ((natDiv c U).pow k))
      (natDiv (c.pow k.succ.succ) ((s.mul b).mul X)) :=
    Eq.subst (motive := fun x => Equivalent _ (natDiv x ((s.mul b).mul X))) num
      (Eq.subst (motive := fun x => Equivalent _ (natDiv ((c.mul c).mul (c.pow k)) x))
        (Nat.mul_assoc (s.mul b) R (U.pow k))
        (FiniteRatio.natDiv_mul_pow (c.mul c) c k
          (Arithmetic.mul_pos (Arithmetic.mul_pos hs hb) hR) hU))
  have order := compare h hc (X := X) hs (pow_pos hc k.succ.succ)
    (Arithmetic.mul_pos hR (pow_pos hU k))
    (Arithmetic.mul_pos (q_pos h ha hc k.succ) (q_pos h ha hc k.succ.succ))
  have assoc : Eq (((s.mul (b.mul b)).mul R).mul (U.pow k)) ((s.mul (b.mul b)).mul X) :=
    Nat.mul_assoc _ R (U.pow k)
  have sharp := Eq.subst (motive := fun x => And
      (Nat.le ((approximant D a b k.succ).denominator.mul
        (approximant D a b k.succ.succ).denominator) x)
      (Iff (Eq ((approximant D a b k.succ).denominator.mul
        (approximant D a b k.succ.succ).denominator) x)
        (Or (Nat.le k Nat.zero.succ) (Or (Eq a Nat.zero) (Eq c Nat.zero))))) assoc
    (Arithmetic.QuadraticPowers.denominator_product_upper_bound D a b c h k)
  And.intro
    (FiniteRatio.le_congr (equivalent_symm g) (equivalent_symm e) (order.right.mpr sharp.left))
    ((Iff.intro (fun x => equivalent_trans (equivalent_symm g) (equivalent_trans x e))
      (fun x => equivalent_trans g (equivalent_trans x (equivalent_symm e)))).trans
      ((equivalent_iff order.right order.left).trans (sharp.right.trans (only_index ha hc))))

omit h ha hc in
/-- The width equals its absolute value. -/
theorem abs_width_interval (k : Nat) :
    Equivalent (interval D a b k).width.abs (interval D a b k).width :=
  FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr (ordered_interval k))

/-- With `a > 0` and `c = D b² - a² > 0`, the intervals reach the dyadic rate exactly when `c ≤ 2ab`
and `c² ≤ ab (4a² + c)`, which are the bounds for the first two widths. -/
theorem isDyadic_interval_iff_bounds : Iff (IsDyadic (interval D a b))
    (And (Nat.le c ((a.add a).mul b))
      (Nat.le (c.mul c) ((a.mul b).mul (((a.add a).mul (a.add a)).add c)))) :=
  let two := Nat.one.succ
  let Q := fun k : Nat =>
    (approximant D a b k).denominator.mul (approximant D a b k.succ).denominator
  have level : ∀ k : Nat, Iff (Le (interval D a b k).width.abs (dyadic k))
      (Nat.le ((b.mul (c.pow k.succ)).mul (two.pow k)) (Q k)) := fun k =>
    have e := equivalent_trans (abs_width_interval k) (width_interval h ha hc k)
    have cross : Iff (Le (natDiv (b.mul (c.pow k.succ)) (Q k)) (dyadic k))
        (Nat.le ((b.mul (c.pow k.succ)).mul (two.pow k)) (Q k)) :=
      Eq.subst (motive := fun x => Iff (Le (natDiv (b.mul (c.pow k.succ)) (Q k)) (dyadic k))
          (Nat.le ((b.mul (c.pow k.succ)).mul (two.pow k)) x)) (Nat.one_mul (Q k))
        (natDiv_le_iff (Arithmetic.mul_pos (q_pos h ha hc k) (q_pos h ha hc k.succ))
          (Nat.two_pow_pos k))
    (Iff.intro (fun g => FiniteRatio.le_congr e (equivalent_refl _) g)
      (fun g => FiniteRatio.le_congr (equivalent_symm e) (equivalent_refl _) g)).trans cross
  have all := Arithmetic.QuadraticPowers.halving_iff D a b c h ha hc
  Iff.intro (fun g => all.mp (fun k => (level k).mp (g.rate k)))
    (fun g => IsDyadic.mk ordered_interval (nested_interval h ha hc)
      (fun k => (level k).mpr (all.mpr g k)))

omit hc in
/-- For `D ≥ 2` the bound `D b² - a² ≤ 2ab` gives `b ≤ 2a`. -/
private theorem le_double (hD : Nat.le Nat.one.succ D) (hab : Nat.le c ((a.add a).mul b)) :
    Nat.le b (a.add a) :=
  let s := a.add a
  (Arithmetic.le_or_lt b s).elim (fun g => g) (fun g =>
    have ab : Nat.le a b := Nat.le_trans (Nat.le_add_right a a) (Arithmetic.le_of_lt g)
    have hb : Nat.lt Nat.zero b := Nat.le_trans ha ab
    have big : Nat.lt ((a.mul a).add c) ((b.mul b).add (b.mul b)) :=
      Arithmetic.lt_of_le_of_lt
        (Nat.add_le_add (Nat.mul_le_mul ab ab) hab)
        (Nat.add_le_add_left (Nat.mul_lt_mul_of_pos_right g hb) (b.mul b))
    have two : Nat.le ((b.mul b).add (b.mul b)) (D.mul (b.mul b)) :=
      Eq.subst (motive := fun x => Nat.le x (D.mul (b.mul b))) (Nat.two_mul (b.mul b))
        (Nat.mul_le_mul_right (b.mul b) hD)
    False.elim (Nat.not_le_of_lt big (Eq.subst (motive := Nat.le _) h.symm two)))

/-- For `D ≥ 2`, `a > 0` and `c = D b² - a² > 0`, the intervals reach the dyadic rate exactly when
`c ≤ 2ab`. -/
theorem isDyadic_interval_iff (hD : Nat.le Nat.one.succ D) :
    Iff (IsDyadic (interval D a b)) (Nat.le c ((a.add a).mul b)) :=
  let s := a.add a
  have bounds := isDyadic_interval_iff_bounds h ha hc
  Iff.intro (fun g => (bounds.mp g).left) (fun hab => bounds.mpr (And.intro hab
    (have square : Nat.le c (s.mul s) :=
      Nat.le_trans hab (Nat.mul_le_mul_left s (le_double h ha hD hab))
    have twice : Eq (c.mul (s.mul b)) (((a.mul b).mul c).add ((a.mul b).mul c)) :=
      (Nat.mul_comm c (s.mul b)).trans ((congrArg (fun x : Nat => x.mul c)
        (Nat.add_mul a a b)).trans (Nat.add_mul (a.mul b) (a.mul b) c))
    Nat.le_trans (Nat.mul_le_mul_left c hab)
      (Eq.subst (motive := fun x => Nat.le x _) twice.symm
        (Eq.subst (motive := Nat.le _) (Nat.mul_add (a.mul b) (s.mul s) c).symm
          (Nat.add_le_add_right (Nat.mul_le_mul_left (a.mul b) square) _))))))

/-! ### Squares -/

/-- At every level the square of the interval contains `D`. -/
theorem overlap_square (k : Nat) :
    RatioInterval.Overlap (mul (interval D a b k) (interval D a b k))
      (point (FiniteRatio.ofInt (Int.ofNat D))) :=
  let I := interval D a b k
  (ends h ha hc k).elim (fun lo e => e.elim (fun hi e =>
    let p := fun j => (approximant D a b j).numerator
    let q := fun j => (approximant D a b j).denominator
    have hq := fun j => q_pos h ha hc j
    have low : Le (I.lower.mul I.lower) (natDiv D Nat.one) :=
      Eq.subst (motive := fun x => Le (x.mul x) (natDiv D Nat.one)) e.lower.symm
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
            (FiniteRatio.natDiv_mul (p lo) (p lo) (hq lo) (hq lo)))
          ((natDiv_le_iff (Arithmetic.mul_pos (hq lo) (hq lo)) Nat.zero_lt_one).mpr
            (Eq.subst (motive := fun x => Nat.le x (D.mul ((q lo).mul (q lo))))
              (Nat.mul_one _).symm (Nat.le.intro e.below))))
    have high : Le (natDiv D Nat.one) (I.upper.mul I.upper) :=
      Eq.subst (motive := fun x => Le (natDiv D Nat.one) (x.mul x)) e.upper.symm
        (FiniteRatio.le_trans
          ((natDiv_le_iff Nat.zero_lt_one (Arithmetic.mul_pos (hq hi) (hq hi))).mpr
            (Eq.subst (motive := Nat.le (D.mul ((q hi).mul (q hi))))
              (Nat.mul_one _).symm (Nat.le.intro e.above)))
          (FiniteRatio.ge_of_equivalent
            (FiniteRatio.natDiv_mul (p hi) (p hi) (hq hi) (hq hi))))
    And.intro (FiniteRatio.le_trans (mul_lower_le_corners I I).left.left low)
      (FiniteRatio.le_trans high (corners_le_mul_upper I I).right.right)))

/-- The square of the interval at level `k` has width `c^(k+1) / q_k² + c^(k+2) / q_(k+1)²`. -/
theorem width_square (k : Nat) :
    let gap := fun j => natDiv (c.pow (Nat.succ j))
      ((approximant D a b j).denominator.mul (approximant D a b j).denominator)
    Equivalent (mul (interval D a b k) (interval D a b k)).width ((gap k).add (gap k.succ)) :=
  let I := interval D a b k
  let R := rationalRingLaws
  let gap := fun j => natDiv (c.pow (Nat.succ j))
    ((approximant D a b j).denominator.mul (approximant D a b j).denominator)
  (ends h ha hc k).elim (fun lo e => e.elim (fun hi e =>
    let p := fun j => (approximant D a b j).numerator
    let q := fun j => (approximant D a b j).denominator
    have hq := fun j => q_pos h ha hc j
    have hqq := fun j => Arithmetic.mul_pos (hq j) (hq j)
    let d := natDiv D Nat.one
    have low : Equivalent (d.sub (natDiv ((p lo).mul (p lo)) ((q lo).mul (q lo)))) (gap lo) :=
      Eq.subst (motive := fun x => Equivalent _ (natDiv (c.pow lo.succ) x)) (Nat.one_mul _)
        (FiniteRatio.natDiv_sub Nat.zero_lt_one (hqq lo)
          ((congrArg (fun x : Nat => x.add (c.pow lo.succ)) (Nat.mul_one _)).trans e.below))
    have high : Equivalent ((natDiv ((p hi).mul (p hi)) ((q hi).mul (q hi))).sub d) (gap hi) :=
      Eq.subst (motive := fun x => Equivalent _ (natDiv (c.pow hi.succ) x)) (Nat.mul_one _)
        (FiniteRatio.natDiv_sub (hqq hi) Nat.zero_lt_one (e.above.trans (Nat.mul_one _).symm))
    have square : ∀ {x j}, Eq x (fraction D a b j) →
        Equivalent (x.mul x) (natDiv ((p j).mul (p j)) ((q j).mul (q j))) := fun {_ j} g =>
      Eq.subst (motive := fun x => Equivalent (x.mul x) _) g.symm
        (FiniteRatio.natDiv_mul (p j) (p j) (hq j) (hq j))
    have same := mul_same_of_nonneg (I := I) (J := I) (lower_nonneg k) (lower_nonneg k)
      (ordered_interval k) (ordered_interval k)
    have total : Equivalent (mul I I).width ((gap hi).add (gap lo)) :=
      R.trans (R.sub_congr (R.trans same.right (square e.upper))
          (R.trans same.left (square e.lower)))
        (R.trans (R.symm (FiniteRatio.sub_add_sub_cancel _ d _)) (R.add_congr high low))
    e.place.elim
      (fun g => Eq.subst (motive := Equivalent (mul I I).width)
        (Eq.map₂ (fun i j => (gap i).add (gap j)) g.left g.right)
        (R.trans total (R.add_comm _ _)))
      (fun g => Eq.subst (motive := Equivalent (mul I I).width)
        (Eq.map₂ (fun i j => (gap i).add (gap j)) g.right g.left) total)))

/-! ### Fractions leave the intervals -/

omit h ha hc in
/-- If `x² n² ≤ y² z²`, and `y²` is less than `N`, then with `N z² = (x² + C) n²` also
`z² ≤ C n²`. -/
private theorem square_room {x n y z N C : Nat} (l : Nat.le (x.mul n) (y.mul z))
    (g : Nat.lt (y.mul y) N) (e : Eq (N.mul (z.mul z)) (((x.mul x).add C).mul (n.mul n))) :
    Nat.le (z.mul z) (C.mul (n.mul n)) :=
  have squares : Nat.le ((x.mul x).mul (n.mul n)) ((y.mul y).mul (z.mul z)) :=
    Eq.subst (motive := fun t => Nat.le t ((y.mul y).mul (z.mul z))) (Nat.square_mul x n)
      (Eq.subst (motive := Nat.le _) (Nat.square_mul y z) (Nat.mul_self_le_mul_self l))
  have step : Nat.le (((y.mul y).mul (z.mul z)).add (z.mul z))
      (((x.mul x).mul (n.mul n)).add (C.mul (n.mul n))) :=
    Eq.subst (motive := fun t => Nat.le t _) (Nat.succ_mul (y.mul y) (z.mul z))
      (Eq.subst (motive := Nat.le _) (e.trans (Nat.add_mul (x.mul x) C (n.mul n)))
        (Nat.mul_le_mul_right (z.mul z) g))
  Nat.le_of_add_le_add_left (Nat.le_trans (Nat.add_le_add_right squares (z.mul z)) step)

omit h ha hc in
private theorem square_room_above {p q m n C : Nat} (l : Nat.le (m.mul q) (p.mul n))
    (g : Nat.lt (D.mul (n.mul n)) (m.mul m))
    (e : Eq ((D.mul (q.mul q)).add C) (p.mul p)) : Nat.le (q.mul q) (C.mul (n.mul n)) :=
  have squares : Nat.le ((m.mul m).mul (q.mul q)) ((p.mul p).mul (n.mul n)) :=
    Eq.subst (motive := fun t => Nat.le t ((p.mul p).mul (n.mul n))) (Nat.square_mul m q)
      (Eq.subst (motive := Nat.le _) (Nat.square_mul p n) (Nat.mul_self_le_mul_self l))
  have step : Nat.le (((D.mul (n.mul n)).mul (q.mul q)).add (q.mul q))
      (((D.mul (q.mul q)).mul (n.mul n)).add (C.mul (n.mul n))) :=
    Eq.subst (motive := fun t => Nat.le t _) (Nat.succ_mul (D.mul (n.mul n)) (q.mul q))
      (Eq.subst (motive := Nat.le _)
        ((congrArg (fun t : Nat => t.mul (n.mul n)) e.symm).trans
          (Nat.add_mul (D.mul (q.mul q)) C (n.mul n)))
        (Nat.le_trans (Nat.mul_le_mul_right (q.mul q) g) squares))
  Nat.le_of_add_le_add_left (Eq.subst (motive := fun t => Nat.le (t.add (q.mul q)) _)
    (Nat.mul_right_comm D (n.mul n) (q.mul q)) step)

/-- Let `D` not be a square. If a fraction with denominator `n` lies in the interval at level `k`,
then `q_j² ≤ c^(j+1) n²` for `j = k` or for `j = k + 1`. -/
theorem square_denominator_le_of_mem (hD : ∀ q : Nat, Not (Eq (q.mul q) D)) {k : Nat}
    {r : FiniteRatio} (m : Mem r (interval D a b k)) :
    let n := r.denPred.succ
    let small := fun j => Nat.le
      ((approximant D a b j).denominator.mul (approximant D a b j).denominator)
      ((c.pow (Nat.succ j)).mul (n.mul n))
    Or (small k) (small k.succ) :=
  let n := r.denPred.succ
  let small := fun j => Nat.le
    ((approximant D a b j).denominator.mul (approximant D a b j).denominator)
    ((c.pow (Nat.succ j)).mul (n.mul n))
  have hn : Nat.lt Nat.zero n := Nat.succ_le_succ (Nat.zero_le _)
  have inside := (mem_iff_of_ordered (ordered_interval k)).mp m
  (Int.nonneg_def.mp (FiniteRatio.zero_le_iff_num_nonneg.mp
    (FiniteRatio.le_trans (lower_nonneg k) inside.left))).elim (fun t ht =>
  (ends h ha hc k).elim (fun lo e => e.elim (fun hi e =>
    have hq := fun j => q_pos h ha hc j
    have same : Eq r (natDiv t n) := congrArg (fun x => FiniteRatio.mk x r.denPred) ht
    have low : Le (fraction D a b lo) (natDiv t n) :=
      Eq.subst (motive := Le _) same (Eq.subst (motive := fun x => Le x r) e.lower inside.left)
    have high : Le (natDiv t n) (fraction D a b hi) :=
      Eq.subst (motive := fun x => Le x _) same (Eq.subst (motive := Le r) e.upper inside.right)
    have place : Or (small lo) (small hi) → Or (small k) (small k.succ) := fun o =>
      have move : ∀ {i j}, Eq i j → small i → small j := fun g => Eq.subst (motive := small) g
      e.place.elim (fun g => o.elim (fun x => Or.inl (move g.left x))
          (fun x => Or.inr (move g.right x)))
        (fun g => o.elim (fun x => Or.inr (move g.left x)) (fun x => Or.inl (move g.right x)))
    have away : Not (Eq (t.mul t) (D.mul (n.mul n))) := fun g =>
      Nat.succ_ne_zero _ (Arithmetic.nonsquare_iff.mp hD t n g)
    place ((Arithmetic.le_or_lt (t.mul t) (D.mul (n.mul n))).elim
      (fun g => Or.inl (square_room ((natDiv_le_iff (hq lo) hn).mp low)
        (Arithmetic.lt_of_le_of_ne g away)
        ((Nat.mul_right_comm D (n.mul n) _).trans
          (congrArg (fun x : Nat => x.mul (n.mul n)) e.below.symm))))
      (fun g => Or.inr (square_room_above ((natDiv_le_iff hn (hq hi)).mp high) g e.above))))))

end

/-- `z (x + c) < c²` when `z = y + u`, `c = y + z = x + v` and `u x < y v`. -/
private theorem product_lt {x y z c u v : Nat} (hz : Eq (y.add u) z) (hc : Eq (y.add z) c)
    (hx : Eq (x.add v) c) (small : Nat.lt (u.mul x) (y.mul v)) :
    Nat.lt (z.mul (x.add c)) (c.mul c) :=
  have inner : Nat.lt (z.mul x) (y.mul c) :=
    Eq.subst (motive := fun t => Nat.lt t (y.mul c))
      ((Nat.add_mul y u x).symm.trans (congrArg (fun t : Nat => t.mul x) hz))
      (Eq.subst (motive := Nat.lt ((y.mul x).add (u.mul x)))
        ((Nat.mul_add y x v).symm.trans (congrArg y.mul hx))
        (Nat.add_lt_add_left small (y.mul x)))
  Eq.subst (motive := fun t => Nat.lt t (c.mul c)) (Nat.mul_add z x c).symm
    (Eq.subst (motive := Nat.lt ((z.mul x).add (z.mul c)))
      ((Nat.add_mul y z c).symm.trans (congrArg (fun t : Nat => t.mul c) hc))
      (Nat.add_lt_add_right inner (z.mul c)))

private abbrev three : Nat := Nat.one.succ.succ
private abbrev four : Nat := three.succ
private abbrev seven : Nat := four.succ.succ.succ
private abbrev forty : Nat := four.mul (seven.add three)

private theorem residue_sum : Eq ((three.mul three).add forty) (Nat.one.mul (seven.mul seven)) :=
  rfl

private theorem residue_first : Nat.le forty ((three.add three).mul seven) :=
  Nat.le.intro (k := Nat.one.succ) rfl

private theorem residue_second : Nat.lt
    ((three.mul seven).mul (((three.add three).mul (three.add three)).add forty))
    (forty.mul forty) :=
  product_lt (x := (three.add three).mul (three.add three)) (y := (four.mul four).add three)
    (z := three.mul seven) (c := forty) (u := Nat.one.succ) (v := four)
    rfl rfl rfl (Nat.le.intro (k := three) rfl)

/-- The hypothesis `D ≥ 2` of `isDyadic_interval_iff` cannot be dropped: for `D = 1`, `a = 3`,
`b = 7` the residue `c = 40` is at most `2ab = 42`, but the width at level one exceeds `1/2`. -/
theorem residue_bound_not_enough :
    let three := Nat.one.succ.succ
    let four := three.succ
    let seven := four.succ.succ.succ
    let c := four.mul (seven.add three)
    And (Eq ((three.mul three).add c) (Nat.one.mul (seven.mul seven)))
      (And (Nat.le c ((three.add three).mul seven))
        (Not (IsDyadic (interval Nat.one three seven)))) :=
  And.intro residue_sum (And.intro residue_first (fun g =>
    Nat.not_le_of_lt residue_second ((isDyadic_interval_iff_bounds (D := Nat.one) (a := three)
      (b := seven) (c := forty) residue_sum (Nat.zero_lt_succ _)
      (Nat.zero_lt_succ _)).mp g).right))

/-- One more than a positive square is not a multiple `D b²` with `D` a square. -/
private theorem nonsquare_of_unit {D a b : Nat} (ha : Nat.lt Nat.zero a)
    (h : Eq ((a.mul a).add Nat.one) (D.mul (b.mul b))) (q : Nat) : Not (Eq (q.mul q) D) :=
  fun e =>
    let t := q.mul b
    have square : Eq (t.mul t) ((a.mul a).add Nat.one) := (Nat.square_mul q b).trans
      ((congrArg (fun x : Nat => x.mul (b.mul b)) e).trans h.symm)
    have above : Nat.lt a t := Nat.mul_self_lt_mul_self_iff.mp
      (Eq.subst (motive := Nat.lt (a.mul a)) square.symm (Nat.le_refl _))
    have big : Nat.le ((a.mul a).add a.succ) ((a.mul a).add Nat.one) :=
      Eq.subst (motive := Nat.le _) square (Nat.le_trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right a (Nat.le.step (Nat.le_refl a))) a.succ)
        (Nat.mul_self_le_mul_self above))
    Nat.not_le_of_lt ha (Nat.le_of_succ_le_succ (Nat.le_of_add_le_add_left big))

/-- Let `a > 0` and `D b² - a² = 1`. A fraction in the interval at level `k` has denominator at
least `q_k`. The fraction `p_k / q_k` itself shows that this bound is sharp. -/
theorem denominator_le_of_mem {D a b : Nat} (h : Eq ((a.mul a).add Nat.one) (D.mul (b.mul b)))
    (ha : Nat.lt Nat.zero a) {k : Nat} {r : FiniteRatio} (m : Mem r (interval D a b k)) :
    Nat.le (approximant D a b k).denominator r.denPred.succ :=
  let q := fun j => (approximant D a b j).denominator
  have plain : ∀ {j}, Nat.le ((q j).mul (q j))
      ((Nat.one.pow (Nat.succ j)).mul (r.denPred.succ.mul r.denPred.succ)) →
      Nat.le (q j) r.denPred.succ := fun {j} g => Nat.mul_self_le_mul_self_iff.mp
    (Eq.subst (motive := Nat.le _) (Nat.one_mul _)
      (Eq.subst (motive := fun x => Nat.le ((q j).mul (q j)) (Nat.mul x _)) (Nat.one_pow _) g))
  have grow : Nat.le (q k) (q k.succ) := Nat.le_trans
    (Eq.subst (motive := fun x => Nat.le x (a.mul (q k))) (Nat.one_mul (q k))
      (Nat.mul_le_mul_right (q k) ha)) (Nat.le_add_left (a.mul (q k)) _)
  (square_denominator_le_of_mem h ha Nat.zero_lt_one (nonsquare_of_unit ha h) m).elim plain
    (fun g => Nat.le_trans grow (plain g))

end Omega.RatioInterval.QuadraticPowers
