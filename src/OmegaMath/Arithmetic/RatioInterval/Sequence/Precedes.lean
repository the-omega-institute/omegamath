/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Dyadic

/-!
Omega original.

The strict order of real numbers given by nested interval sequences. The number `x` precedes `y`
when at some level the whole interval of `x` lies to the left of the interval of `y`. This order is
transitive, it excludes equality and the reversed order, and it depends only on the real numbers and
not on the sequences chosen for them.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero dyadic equivalent_refl equivalent_symm equivalent_trans)

/-- At some level the interval of `x` lies strictly to the left of the interval of `y`. -/
def Precedes (x y : Nat → RatioInterval) : Prop := Exists (fun k => Lt (x k).upper (y k).lower)

/-- For nested sequences the intervals may be compared at different levels. -/
theorem precedes_of_levels {x y : Nat → RatioInterval} (hx : Nested x) (hy : Nested y) {j k : Nat}
    (h : Lt (x j).upper (y k).lower) : Precedes x y :=
  let m := Nat.max j k
  Exists.intro m (FiniteRatio.lt_of_le_of_lt (hx j m (Nat.le_max_left j k)).right
    (FiniteRatio.lt_of_lt_of_le h (hy k m (Nat.le_max_right j k)).left))

/-- If `x` precedes `y`, then the intervals are separated at all later levels. -/
theorem Precedes.later {x y : Nat → RatioInterval} (hx : Nested x) (hy : Nested y)
    (h : Precedes x y) : Exists (fun k => ∀ m, Nat.le k m → Lt (x m).upper (y m).lower) :=
  h.elim (fun k hk => Exists.intro k (fun m l => FiniteRatio.lt_of_le_of_lt (hx k m l).right
    (FiniteRatio.lt_of_lt_of_le hk (hy k m l).left)))

/-- The strict order of ordered nested sequences is transitive. -/
theorem Precedes.trans {x y z : Nat → RatioInterval} (hx : Nested x) (oy : Ordered y)
    (hy : Nested y) (hz : Nested z) (h : Precedes x y) (g : Precedes y z) : Precedes x z :=
  (h.later hx hy).elim (fun j hj => (g.later hy hz).elim (fun k hk =>
    let m := Nat.max j k
    Exists.intro m (FiniteRatio.lt_of_lt_of_le (hj m (Nat.le_max_left j k))
      (FiniteRatio.le_trans (oy m) (hk m (Nat.le_max_right j k)).left))))

/-- A number that precedes another one is not equal to it. -/
theorem Precedes.not_overlap {x y : Nat → RatioInterval} (h : Precedes x y) : Not (Overlap x y) :=
  fun o => h.elim (fun k hk => FiniteRatio.lt_iff_not_le.mp hk (o k).right)

/-- No number precedes itself. -/
theorem not_precedes_self {x : Nat → RatioInterval} (o : Ordered x) : Not (Precedes x x) :=
  fun h => h.elim (fun k hk => FiniteRatio.lt_iff_not_le.mp hk (o k))

/-- Of two numbers at most one precedes the other. -/
theorem Precedes.asymm {x y : Nat → RatioInterval} (ox : Ordered x) (hx : Nested x)
    (oy : Ordered y) (hy : Nested y) (h : Precedes x y) : Not (Precedes y x) :=
  fun g => not_precedes_self ox (h.trans hx oy hy hx g)

/-- At the dyadic rate the upper endpoint of `x'` exceeds the one of an equal number `x` by as
little as desired. -/
private theorem upper_near {x x' : Nat → RatioInterval} (hx : Nested x) (hx' : IsDyadic x')
    (o : Overlap x x') (k : Nat) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun m => And (Nat.le k m) (Le (x' m).upper ((x k).upper.add ε))) :=
  let m := Nat.max k ε.denPred
  Exists.intro m (And.intro (Nat.le_max_left _ _)
    (have width : Le ((x' m).upper.sub (x' m).lower) ε :=
      FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans (hx'.rate m)
        (FiniteRatio.le_trans (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right _ _))
          (FiniteRatio.dyadic_le_of_pos hε)))
    FiniteRatio.le_trans (FiniteRatio.sub_le_iff_le_add.mp width)
      (FiniteRatio.add_le_add_right (FiniteRatio.le_trans (o m).right
        (hx k m (Nat.le_max_left _ _)).right) ε)))

/-- The lower endpoint at the dyadic rate. -/
private theorem lower_near {y y' : Nat → RatioInterval} (hy : Nested y) (hy' : IsDyadic y')
    (o : Overlap y y') (k : Nat) {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun m => And (Nat.le k m) (Le (y k).lower ((y' m).lower.add ε))) :=
  let m := Nat.max k ε.denPred
  Exists.intro m (And.intro (Nat.le_max_left _ _)
    (have width : Le ((y' m).upper.sub (y' m).lower) ε :=
      FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans (hy'.rate m)
        (FiniteRatio.le_trans (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right _ _))
          (FiniteRatio.dyadic_le_of_pos hε)))
    FiniteRatio.le_trans (FiniteRatio.le_trans (hy k m (Nat.le_max_left _ _)).left (o m).left)
      (FiniteRatio.sub_le_iff_le_add.mp width)))

/-- The strict order depends only on the real numbers: sequences at the dyadic rate for the same two
numbers are in the same order. -/
theorem Precedes.congr {x x' y y' : Nat → RatioInterval} (hx : Nested x) (hx' : IsDyadic x')
    (hy : Nested y) (hy' : IsDyadic y') (ox : Overlap x x') (oy : Overlap y y')
    (h : Precedes x y) : Precedes x' y' :=
  h.elim (fun k hk =>
    let g := (y k).lower.sub (x k).upper
    have hg : Lt zero g := FiniteRatio.sub_pos_iff.mpr hk
    let ε := g.half.half
    have hε : Lt zero ε := FiniteRatio.half_pos (FiniteRatio.half_pos hg)
    have small : Lt g.half g := FiniteRatio.lt_congr (equivalent_refl _)
      (FiniteRatio.half_add_half g) (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos hg) g.half)
    (upper_near hx hx' ox k hε).elim (fun i hi => (lower_near hy hy' oy k hε).elim (fun j hj =>
      precedes_of_levels hx'.nested hy'.nested (j := i) (k := j)
        (FiniteRatio.lt_iff_not_le.mpr (fun l =>
          FiniteRatio.lt_iff_not_le.mp small (FiniteRatio.sub_le_iff_le_add.mpr
            (FiniteRatio.le_trans hj.right (FiniteRatio.le_trans
              (FiniteRatio.add_le_add_right (FiniteRatio.le_trans l hi.right) ε)
              (FiniteRatio.le_of_equivalent (equivalent_trans
                (rationalRingLaws.add_assoc (x k).upper ε ε)
                (FiniteRatio.add_congr (equivalent_refl _)
                  (FiniteRatio.half_add_half g.half))))))))))))

/-- If at all levels the upper endpoint of `y` is above the lower endpoint of `x` by at least some
fixed positive number, then `x` precedes `y`. -/
theorem precedes_of_gap {x y : Nat → RatioInterval} (hx : IsDyadic x) (hy : IsDyadic y)
    {g : FiniteRatio} (hg : Lt zero g) (h : ∀ k, Le ((x k).lower.add g) (y k).upper) :
    Precedes x y :=
  let ε := g.half.half
  have hε : Lt zero ε := FiniteRatio.half_pos (FiniteRatio.half_pos hg)
  have small : Lt g.half g := FiniteRatio.lt_congr (equivalent_refl _)
    (FiniteRatio.half_add_half g) (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos hg) g.half)
  let m := ε.denPred
  have narrow (z : Nat → RatioInterval) (hz : IsDyadic z) :
      Le (z m).upper ((z m).lower.add ε) :=
    FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      (FiniteRatio.le_trans (hz.rate m) (FiniteRatio.dyadic_le_of_pos hε)))
  Exists.intro m (FiniteRatio.lt_iff_not_le.mpr (fun l =>
    have first : Le (y m).upper (((x m).lower.add ε).add ε) := FiniteRatio.le_trans (narrow y hy)
      (FiniteRatio.add_le_add_right (FiniteRatio.le_trans l (narrow x hx)) ε)
    have both : Equivalent (((x m).lower.add ε).add ε) ((x m).lower.add g.half) :=
      equivalent_trans (rationalRingLaws.add_assoc (x m).lower ε ε)
        (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.half_add_half g.half))
    FiniteRatio.lt_iff_not_le.mp small (FiniteRatio.le_of_add_le_add_left
      (FiniteRatio.le_trans (h m)
        (FiniteRatio.le_trans first (FiniteRatio.le_of_equivalent both))))))

end Omega.RatioInterval.Sequence
