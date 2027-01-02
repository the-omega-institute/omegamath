/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Overlap
public import OmegaMath.Data.FiniteRatio.CeilLog
public import OmegaMath.Arithmetic.RatioInterval.FiniteSum
public import OmegaMath.Arithmetic.RatioInterval.Members
public import OmegaMath.Arithmetic.RatioInterval.Width

/-!
Omega original.

Ordered nested sequences of intervals whose widths become arbitrarily small. Such a sequence
determines one real number, and two of them determine the same number exactly when they overlap at
every level. No rate is asked for. Every sequence at the dyadic rate and every ordered nested
sequence with a modulus belongs to the class, and the class is closed under finite sums, negatives
and products.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm)

/-- The sequence has intervals whose width is at most any given positive number. -/
def Shrinks (I : Nat → RatioInterval) : Prop :=
  ∀ ε, Lt zero ε → Exists (fun m => Le (I m).width ε)

/-- An ordered nested sequence of intervals whose widths become arbitrarily small. -/
structure Convergent (I : Nat → RatioInterval) : Prop where
  ordered : Ordered I
  nested : Nested I
  shrinks : Shrinks I

/-! ### Single intervals -/

/-- Equal ratios `x` and `y` give equal intervals `[x, x]` and `[y, y]`. -/
theorem point_congr {x y : FiniteRatio} (e : Equivalent x y) :
    RatioInterval.Same (point x) (point y) := And.intro e e

/-- Subtracting the interval `[0, 0]` changes nothing. -/
theorem sub_zero_same (I : RatioInterval) :
    RatioInterval.Same (I.add (RatioInterval.neg (point zero))) I :=
  And.intro (FiniteRatio.sub_zero I.lower) (FiniteRatio.sub_zero I.upper)

/-- The left endpoint of `[a, b]` lies in `[a, b]` if `a ≤ b`. -/
theorem left_inside {a b : FiniteRatio} (h : Le a b) : Inside (point a) ⟨a, b⟩ :=
  And.intro (FiniteRatio.le_refl a) h

/-- The right endpoint of `[a, b]` lies in `[a, b]` if `a ≤ b`. -/
theorem right_inside {a b : FiniteRatio} (h : Le a b) : Inside (point b) ⟨a, b⟩ :=
  And.intro h (FiniteRatio.le_refl b)

/-- An interval inside another one is not wider. -/
theorem width_le_of_inside {I J : RatioInterval} (h : Inside I J) : Le I.width J.width :=
  FiniteRatio.add_le_add h.right (FiniteRatio.neg_le_neg h.left)

/-! ### Membership in the class -/

/-- The absolute width of an interval with its endpoints in order is its width. -/
theorem abs_width_of_ordered {I : RatioInterval} (o : RatioInterval.Ordered I) :
    Equivalent I.width.abs I.width :=
  FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr o)

/-- From the least `n` with `2 ^ -n ≤ ε` on, a sequence with widths at most `2 ^ -k` has widths at
most `ε`. No smaller level has this property for all such sequences. -/
theorem modulus_dyadicLevel {I : Nat → RatioInterval} (h : DyadicRate I) :
    Modulus FiniteRatio.dyadicLevel I :=
  modulus_of_dyadicRate_iff.mpr (fun _ hε => FiniteRatio.dyadic_dyadicLevel_le hε) I h

/-- An ordered nested sequence with a modulus is convergent. -/
theorem convergent_of_modulus {I : Nat → RatioInterval} {μ : FiniteRatio → Nat} (o : Ordered I)
    (n : Nested I) (h : Modulus μ I) : Convergent I :=
  Convergent.mk o n (fun ε hε => Exists.intro (μ ε)
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (h ε hε (μ ε) (Nat.le_refl _))))

/-- A sequence at the dyadic rate is convergent. -/
theorem IsDyadic.convergent {I : Nat → RatioInterval} (h : IsDyadic I) : Convergent I :=
  convergent_of_modulus h.ordered h.nested (modulus_of_dyadicRate h.rate)

/-- The constant sequence `[c, c]` is convergent. -/
theorem convergent_const (c : FiniteRatio) : Convergent (const c) := (isDyadic_const c).convergent

/-- Beyond every level a convergent sequence has an interval narrower than any given positive
number. -/
theorem Convergent.beyond {I : Nat → RatioInterval} (h : Convergent I) {ε : FiniteRatio}
    (hε : Lt zero ε) (k : Nat) : Exists (fun m => And (Nat.le k m) (Lt (I m).width ε)) :=
  have hh := FiniteRatio.half_pos hε
  have small : Lt ε.half ε := FiniteRatio.lt_congr (equivalent_refl _)
    (FiniteRatio.half_add_half ε) (FiniteRatio.lt_add_of_pos hh ε.half)
  (h.shrinks ε.half hh).elim (fun n hn =>
    Exists.intro (Nat.max k n) (And.intro (Nat.le_max_left k n)
      (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans
        (width_le_of_inside (h.nested n _ (Nat.le_max_right k n))) hn) small)))

/-- Reading a convergent sequence at levels that never go back and are at least `k` at step `k`
gives a convergent sequence. -/
theorem Convergent.sample {I : Nat → RatioInterval} (h : Convergent I) {f : Nat → Nat}
    (hf : Monotone f) (l : ∀ k, Nat.le k (f k)) : Convergent (sample f I) :=
  Convergent.mk (ordered_sample h.ordered f) (nested_sample h.nested hf) (fun ε hε =>
    (h.shrinks ε hε).elim (fun m hm => Exists.intro m (FiniteRatio.le_trans
      (width_le_of_inside (h.nested m (f m) (l m))) hm)))

/-! ### Sums, negatives and products -/

/-- The sum of two convergent sequences is convergent. -/
theorem Convergent.add {I J : Nat → RatioInterval} (hI : Convergent I) (hJ : Convergent J) :
    Convergent (add I J) :=
  Convergent.mk (fun k => ordered_add (hI.ordered k) (hJ.ordered k))
    (fun k m l => inside_add (hI.nested k m l) (hJ.nested k m l))
    (fun ε hε =>
      have hh := FiniteRatio.half_pos hε
      (hI.shrinks ε.half hh).elim (fun n hn => (hJ.shrinks ε.half hh).elim (fun m hm =>
        let N := Nat.max n m
        Exists.intro N (FiniteRatio.le_congr (equivalent_symm (width_add (I N) (J N)))
          (FiniteRatio.half_add_half ε) (FiniteRatio.add_le_add
            (FiniteRatio.le_trans (width_le_of_inside
              (hI.nested n N (Nat.le_max_left n m))) hn)
            (FiniteRatio.le_trans (width_le_of_inside
              (hJ.nested m N (Nat.le_max_right n m))) hm))))))

/-- The reflection of a convergent sequence is convergent. -/
theorem Convergent.neg {I : Nat → RatioInterval} (h : Convergent I) : Convergent (neg I) :=
  Convergent.mk (fun k => (ordered_neg_iff (I k)).mpr (h.ordered k))
    (fun k m l => inside_neg_iff.mpr (h.nested k m l))
    (fun ε hε => (h.shrinks ε hε).elim (fun m hm => Exists.intro m
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (width_neg (I m))) hm)))

/-- The product of two ordered nested sequences is nested. -/
theorem nested_mul {I J : Nat → RatioInterval} (oI : Ordered I) (oJ : Ordered J) (hI : Nested I)
    (hJ : Nested J) : Nested (mul I J) :=
  fun k m l => mul_inside (oI m) (oJ m) (hI k m l) (hJ k m l)

/-- The product of two convergent sequences is convergent. -/
theorem Convergent.mul {I J : Nat → RatioInterval} (hI : Convergent I) (hJ : Convergent J) :
    Convergent (mul I J) :=
  Convergent.mk (fun _ => ordered_mul _ _) (nested_mul hI.ordered hJ.ordered hI.nested hJ.nested)
    (fun ε hε =>
      have hh := FiniteRatio.half_pos hε
      let A := (I Nat.zero).magnitude
      let B := (J Nat.zero).magnitude
      let n := FiniteRatio.ceilLog2 (B.mul ε.half.inv)
      let m := FiniteRatio.ceilLog2 (A.mul ε.half.inv)
      (hI.shrinks _ (FiniteRatio.dyadic_pos n)).elim (fun i hi =>
        (hJ.shrinks _ (FiniteRatio.dyadic_pos m)).elim (fun j hj =>
          let N := Nat.max i j
          have part {K L : Nat → RatioInterval} (hK : Convergent K) (hL : Convergent L) {l : Nat}
              {δ : FiniteRatio} (e : Nat.le l N) (h : Le (L l).width δ) :
              Le ((K N).magnitude.mul (L N).width.abs) ((K Nat.zero).magnitude.mul δ) :=
            FiniteRatio.mul_le_mul
              (magnitude_le_of_inside (hK.ordered N) (hK.nested Nat.zero N (Nat.zero_le N)))
              (FiniteRatio.le_trans
                (FiniteRatio.le_of_equivalent (abs_width_of_ordered (hL.ordered N)))
                (FiniteRatio.le_trans (width_le_of_inside (hL.nested l N e)) h))
              (FiniteRatio.abs_nonneg _) (magnitude_nonneg _)
          Exists.intro N (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
            (FiniteRatio.le_trans (abs_width_mul_le (I N) (J N))
              (FiniteRatio.le_trans (FiniteRatio.add_le_add
                (FiniteRatio.le_trans (part hI hJ (Nat.le_max_right i j) hj)
                  (FiniteRatio.mul_dyadic_ceilLog2_le A hh))
                (FiniteRatio.le_trans (part hJ hI (Nat.le_max_left i j) hi)
                  (FiniteRatio.mul_dyadic_ceilLog2_le B hh)))
                (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))))))))

/-- The sum of finitely many convergent sequences is convergent. -/
theorem convergent_sum {f : Nat → Nat → RatioInterval} (N : Nat)
    (h : ∀ i, Nat.lt i N → Convergent (f i)) : Convergent (fun m => sum (fun i => f i m) N) :=
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Convergent (f i)) →
      Convergent (fun m => sum (fun i => f i m) N))
    (fun _ => convergent_const zero)
    (fun N ih h => (ih (fun i l => h i (Nat.le_succ_of_le l))).add (h N (Nat.lt_succ_self N))) N h

/-! ### Overlap -/

/-- Intervals that contain overlapping intervals overlap. -/
theorem overlap_mono {I I' J J' : RatioInterval} (h : RatioInterval.Overlap I J)
    (i : Inside I I') (j : Inside J J') : RatioInterval.Overlap I' J' :=
  And.intro (FiniteRatio.le_trans i.left (FiniteRatio.le_trans h.left j.right))
    (FiniteRatio.le_trans j.left (FiniteRatio.le_trans h.right i.right))

/-- Two ordered intervals that overlap have a common rational point. -/
theorem common_inside {I J : RatioInterval} (oI : RatioInterval.Ordered I)
    (oJ : RatioInterval.Ordered J) (h : RatioInterval.Overlap I J) :
    Exists (fun p => And (Inside (point p) I) (Inside (point p) J)) :=
  (RatioInterval.common_point h).elim (fun p hp => Exists.intro p (And.intro
    ((mem_iff_of_ordered oI).mp hp.left) ((mem_iff_of_ordered oJ).mp hp.right)))

/-- Nested sequences that overlap at every level overlap at all pairs of levels. -/
theorem overlap_levels {I J : Nat → RatioInterval} (hI : Nested I) (hJ : Nested J)
    (h : Overlap I J) (k m : Nat) : RatioInterval.Overlap (I k) (J m) :=
  overlap_sample hI hJ h (fun _ => k) (fun _ => m) Nat.zero

/-- The order between sequences, where `I` is at most `J` if at every level the lower endpoint of
`I` is at most the upper endpoint of `J`, passes through a convergent middle sequence. Only the
outer sequences have to be nested. -/
theorem order_trans_of_convergent {I J K : Nat → RatioInterval} (hI : Nested I)
    (hJ : Convergent J) (hK : Nested K) (h : ∀ n, Le (I n).lower (J n).upper)
    (g : ∀ n, Le (J n).lower (K n).upper) (n : Nat) : Le (I n).lower (K n).upper :=
  (FiniteRatio.lt_or_le (K n).upper (I n).lower).elim
    (fun l => (hJ.beyond (FiniteRatio.sub_pos_iff.mpr l) n).elim (fun m hm =>
      False.elim (FiniteRatio.lt_iff_not_le.mp hm.right (FiniteRatio.add_le_add
        (FiniteRatio.le_trans (hI n m hm.left).left (h m)) (FiniteRatio.neg_le_neg
          (FiniteRatio.le_trans (g m) (hK n m hm.left).right))))))
    (fun l => l)

/-- Overlap passes through a convergent middle sequence. Only the outer sequences have to be
nested. -/
theorem overlap_trans_of_convergent {I J K : Nat → RatioInterval} (hI : Nested I)
    (hJ : Convergent J) (hK : Nested K) (h : Overlap I J) (g : Overlap J K) : Overlap I K :=
  overlap_trans_of_narrow hI hK (fun _ hε k => hJ.beyond hε k) h g

/-- A sequence of ordered intervals overlaps every sequence that contains it level by level. -/
theorem overlap_of_contained {I J : Nat → RatioInterval} (o : Ordered I)
    (h : ∀ k, Inside (I k) (J k)) : Overlap I J :=
  fun k => overlap_of_inside (o k) (inside_refl (I k)) (h k)

/-- Overlap is kept by sums. -/
theorem overlap_add {I I' J J' : Nat → RatioInterval} (h : Overlap I I') (g : Overlap J J') :
    Overlap (add I J) (add I' J') := fun k => RatioInterval.overlap_add (h k) (g k)

/-- Overlap is kept by reflection. -/
theorem overlap_neg {I J : Nat → RatioInterval} (h : Overlap I J) : Overlap (neg I) (neg J) :=
  fun k => overlap_neg_iff.mpr (h k)

end Omega.RatioInterval.Sequence
