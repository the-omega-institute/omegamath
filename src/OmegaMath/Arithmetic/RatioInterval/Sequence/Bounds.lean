/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Basic
public import OmegaMath.Arithmetic.RatioInterval.Sum
public import OmegaMath.Arithmetic.RatioInterval.Product
public import OmegaMath.Arithmetic.RatioInterval.Margin

/-!
Omega original.

Sequences of intervals that keep their bounds. Nested sequences do, negatives and sums inherit
the property, and so do products of ordered sequences, where the order cannot be dropped.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm lt_iff_not_le)

/-- Nested sequences keep their bounds. -/
theorem keeps_of_nested {I : Nat → RatioInterval} (h : Nested I) : Keeps I :=
  fun k _ => And.intro
    (fun hx => Exists.intro k (fun m hm g => hx (FiniteRatio.le_trans (h k m hm).left g)))
    (fun hx => Exists.intro k (fun m hm g => hx (FiniteRatio.le_trans g (h k m hm).right)))

/-! ### Negatives and sums -/

/-- A bound that a sequence of ratios exceeds at one index is exceeded from some later index on. -/
private def KeepsBelow (f : Nat → FiniteRatio) : Prop :=
  ∀ k x, Not (Le (f k) x) → Exists (fun N => ∀ m, Nat.le N m → Not (Le (f m) x))

/-- A sequence keeps its bounds exactly when its lower endpoints and the negatives of its upper
endpoints keep what lies strictly below them. -/
private theorem keeps_iff {I : Nat → RatioInterval} :
    Iff (Keeps I)
      (And (KeepsBelow (fun k => (I k).lower)) (KeepsBelow (fun k => (I k).upper.neg))) :=
  Iff.intro
    (fun h => And.intro (fun k x => (h k x).left) (fun k x hx =>
      ((h k x.neg).right (fun g => hx (FiniteRatio.neg_le_comm.mp g))).elim (fun N hN =>
        Exists.intro N (fun m hm g => hN m hm (FiniteRatio.neg_le_comm.mp g)))))
    (fun h k x => And.intro (h.left k x) (fun hx =>
      (h.right k x.neg (fun g => hx (FiniteRatio.le_of_neg_le_neg g))).elim (fun N hN =>
        Exists.intro N (fun m hm g => hN m hm (FiniteRatio.neg_le_neg g)))))

private theorem keepsBelow_congr {f g : Nat → FiniteRatio}
    (h : ∀ k, Equivalent (f k) (g k)) (hf : KeepsBelow f) : KeepsBelow g :=
  fun k x hx =>
    (hf k x (fun l => hx (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (h k)) l))).elim
      (fun N hN => Exists.intro N (fun m hm l =>
        hN m hm (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (h m)) l)))

private theorem keepsBelow_add {f g : Nat → FiniteRatio} (hf : KeepsBelow f)
    (hg : KeepsBelow g) : KeepsBelow (fun k => (f k).add (g k)) :=
  fun k _ h => (FiniteRatio.split_lt_add (lt_iff_not_le.mpr h)).elim (fun p hp =>
    hp.elim (fun q hq =>
      (hf k p (lt_iff_not_le.mp hq.right.left)).elim (fun N hN =>
        (hg k q (lt_iff_not_le.mp hq.right.right)).elim (fun M hM =>
          Exists.intro (N.add M) (fun m hm hle =>
            have hp : Lt p (f m) :=
              lt_iff_not_le.mpr (hN m (Nat.le_trans (Nat.le_add_right N M) hm))
            have hq' : Lt q (g m) :=
              lt_iff_not_le.mpr (hM m (Nat.le_trans (Nat.le_add_left M N) hm))
            lt_iff_not_le.mp (FiniteRatio.add_lt_add_of_lt_of_le hp hq'.left)
              (FiniteRatio.le_trans hle (FiniteRatio.ge_of_equivalent hq.left)))))))

/-- Keeping bounds depends only on the values of the endpoints. -/
theorem keeps_congr {I J : Nat → RatioInterval} (e : Same I J) (h : Keeps I) : Keeps J :=
  have g := keeps_iff.mp h
  keeps_iff.mpr (And.intro (keepsBelow_congr (fun k => (e k).left) g.left)
    (keepsBelow_congr (fun k => FiniteRatio.neg_congr (e k).right) g.right))

/-- A sequence keeps its bounds exactly when the reflected sequence does. -/
theorem keeps_neg_iff {I : Nat → RatioInterval} : Iff (Keeps (neg I)) (Keeps I) :=
  have reflect : ∀ {J : Nat → RatioInterval}, Keeps J → Keeps (neg J) := fun {J} h =>
    have g := keeps_iff.mp h
    keeps_iff.mpr (And.intro g.right (keepsBelow_congr
      (fun k => equivalent_symm (FiniteRatio.neg_neg (J k).lower)) g.left))
  Iff.intro
    (fun h => keeps_congr (I := neg (neg I)) (fun k => RatioInterval.neg_neg (I k)) (reflect h))
    reflect

/-- The sum of two sequences that keep their bounds keeps its bounds. -/
theorem keeps_add {I J : Nat → RatioInterval} (hI : Keeps I) (hJ : Keeps J) :
    Keeps (add I J) :=
  have hI' := keeps_iff.mp hI
  have hJ' := keeps_iff.mp hJ
  keeps_iff.mpr (And.intro (keepsBelow_add hI'.left hJ'.left)
    (keepsBelow_congr
      (fun k => equivalent_symm (rationalRingLaws.neg_add (I k).upper (J k).upper))
      (keepsBelow_add hI'.right hJ'.right)))

/-! ### Products -/

/-- From some index on, the intervals of a sequence that keeps its bounds lie inside the interval
at a given index widened by any positive `ε`, in the sense of `Inside`. -/
theorem eventually_inside {I : Nat → RatioInterval} (h : Keeps I) (k : Nat) {ε : FiniteRatio}
    (he : Lt zero ε) :
    Exists (fun N => ∀ m, Nat.le N m → Inside (I m) ((I k).widen ε)) :=
  ((h k _).left (lt_iff_not_le.mp (FiniteRatio.sub_lt_of_pos he (I k).lower))).elim
    (fun N hN => ((h k _).right
        (lt_iff_not_le.mp (FiniteRatio.lt_add_of_pos he (I k).upper))).elim (fun M hM =>
      Exists.intro (N.add M) (fun m hm => And.intro
        (FiniteRatio.le_of_not_le (hN m (Nat.le_trans (Nat.le_add_right N M) hm)))
        (FiniteRatio.le_of_not_le (hM m (Nat.le_trans (Nat.le_add_left M N) hm))))))

/-- From some index on, the products of two ordered sequences that keep their bounds lie in the
product of any enlargements of the intervals at a given index. -/
theorem eventually_mul_inside {I J : Nat → RatioInterval} (hI : Keeps I) (oI : Ordered I)
    (hJ : Keeps J) (oJ : Ordered J) (k : Nat) {ε : FiniteRatio} (he : Lt zero ε) :
    Exists (fun N => ∀ m, Nat.le N m →
      Inside (mul I J m) (((I k).widen ε).mul ((J k).widen ε))) :=
  (eventually_inside hI k he).elim (fun N hN => (eventually_inside hJ k he).elim (fun M hM =>
    Exists.intro (N.add M) (fun m hm => mul_inside (oI m) (oJ m)
      (hN m (Nat.le_trans (Nat.le_add_right N M) hm))
      (hM m (Nat.le_trans (Nat.le_add_left M N) hm)))))

/-- The product of ordered sequences that keep their bounds keeps its bounds. -/
theorem keeps_mul {I J : Nat → RatioInterval} (hI : Keeps I) (oI : Ordered I) (hJ : Keeps J)
    (oJ : Ordered J) : Keeps (mul I J) :=
  fun k _ => And.intro
    (fun hx => (mul_lower_margin (I k) (J k) (lt_iff_not_le.mpr hx)).elim
      (fun _ w => (eventually_mul_inside hI oI hJ oJ k w.left).elim (fun N hN =>
        Exists.intro N (fun m hm => lt_iff_not_le.mp
          (FiniteRatio.lt_of_lt_of_le w.right (hN m hm).left)))))
    (fun hx => (mul_upper_margin (I k) (J k) (lt_iff_not_le.mpr hx)).elim
      (fun _ w => (eventually_mul_inside hI oI hJ oJ k w.left).elim (fun N hN =>
        Exists.intro N (fun m hm => lt_iff_not_le.mp
          (FiniteRatio.lt_of_le_of_lt (hN m hm).right w.right)))))

/-! ### Reversed endpoints -/

/-- The interval `[y, x]` at index `0` and `[y + 1, x - 1]` at every later index. -/
private def reversed (x y : FiniteRatio) : Nat → RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) ⟨y, x⟩ (fun _ _ => ⟨y.add one, x.sub one⟩)

private theorem inside_refl (I : RatioInterval) : Inside I I :=
  And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)

private theorem reversed_nested (x y : FiniteRatio) : Nested (reversed x y) :=
  let P := fun k m => Nat.le k m → Inside (reversed x y m) (reversed x y k)
  fun k m => Nat.rec (motive := fun k => P k m)
    (Nat.rec (motive := P Nat.zero) (fun _ => inside_refl _)
      (fun _ _ _ => And.intro (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one y).left
        (FiniteRatio.sub_lt_of_pos FiniteRatio.zero_lt_one x).left) m)
    (fun k _ => Nat.rec (motive := P k.succ)
      (fun h => False.elim (Nat.not_succ_le_zero k h)) (fun _ _ _ => inside_refl _) m) k

/-- The product with `1` has `x` as a lower bound at index `0`, but `x - 1` lies in the product at
every later index. -/
private theorem one_mul_reversed_not_keeps {x y : FiniteRatio} (hxy : Lt x y) :
    Not (Keeps (mul (const one) (reversed x y))) := fun h =>
  have ex : Le x (one.mul x) := FiniteRatio.ge_of_equivalent (FiniteRatio.one_mul x)
  have ey : Le x (one.mul y) := FiniteRatio.le_trans hxy.left
    (FiniteRatio.ge_of_equivalent (FiniteRatio.one_mul y))
  have start : Le x (mul (const one) (reversed x y) Nat.zero).lower :=
    mul_lower_elim (I := point one) (J := ⟨y, x⟩) (Le x) ey ex ey ex
  ((h Nat.zero (x.sub one)).left (lt_iff_not_le.mp (FiniteRatio.lt_of_lt_of_le
    (FiniteRatio.sub_lt_of_pos FiniteRatio.zero_lt_one x) start))).elim (fun N hN =>
      hN N.succ (Nat.le_succ N) (FiniteRatio.le_congr (equivalent_refl _)
        (FiniteRatio.one_mul (x.sub one))
        (mul_lower_le_corners (point one) ⟨y.add one, x.sub one⟩).left.right))

/-- Products need ordered factors. Every interval with its endpoints in the wrong order begins a
nested sequence, which keeps its bounds, whose product with `1` is not nested and does not keep its
bounds. -/
theorem exists_nested_mul_not_keeps {x y : FiniteRatio} (hxy : Lt x y) :
    Exists (fun I : Nat → RatioInterval =>
      And (Eq (I Nat.zero).lower y) (And (Eq (I Nat.zero).upper x) (And (Nested I)
        (And (Keeps I) (And (Not (Nested (mul (const one) I)))
          (Not (Keeps (mul (const one) I)))))))) :=
  have nested := reversed_nested x y
  have fails := one_mul_reversed_not_keeps hxy
  Exists.intro (reversed x y) (And.intro rfl (And.intro rfl (And.intro nested
    (And.intro (keeps_of_nested nested)
      (And.intro (fun h => fails (keeps_of_nested h)) fails)))))

end Omega.RatioInterval.Sequence
