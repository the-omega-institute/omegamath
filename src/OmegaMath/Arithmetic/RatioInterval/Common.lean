/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Members

/-!
Omega original.

Common points and common parts of two intervals. Every point of a sum of two ordered intervals is
the sum of a point of each, so an interval that overlaps a sum or a difference contains the sum or
the difference of two points.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- Two ordered intervals with a common point overlap. -/
theorem overlap_of_mem {I J : RatioInterval} {x : FiniteRatio} (oI : Ordered I) (oJ : Ordered J)
    (h : Mem x I) (g : Mem x J) : Overlap I J :=
  have p := (mem_iff_of_ordered oI).mp h
  have q := (mem_iff_of_ordered oJ).mp g
  And.intro (FiniteRatio.le_trans p.left q.right) (FiniteRatio.le_trans q.left p.right)

/-- The common part of two intervals. It is ordered when two ordered intervals overlap. -/
def meet (I J : RatioInterval) : RatioInterval :=
  ⟨FiniteRatio.max I.lower J.lower, FiniteRatio.min I.upper J.upper⟩

/-- An interval lies inside the common part exactly when it lies inside both intervals. -/
theorem inside_meet_iff {I J K : RatioInterval} :
    Iff (Inside K (meet I J)) (And (Inside K I) (Inside K J)) :=
  Iff.intro
    (fun h => And.intro
      (And.intro (FiniteRatio.le_trans (FiniteRatio.le_max_left _ _) h.left)
        (FiniteRatio.le_trans h.right (FiniteRatio.min_le_left _ _)))
      (And.intro (FiniteRatio.le_trans (FiniteRatio.le_max_right _ _) h.left)
        (FiniteRatio.le_trans h.right (FiniteRatio.min_le_right _ _))))
    (fun h => And.intro (FiniteRatio.max_le h.left.left h.right.left)
      (FiniteRatio.le_min h.left.right h.right.right))

/-- Every point of a sum of two ordered intervals is the sum of a point of each. -/
theorem exists_add_of_mem {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    {z : FiniteRatio} (h : Mem z (I.add J)) :
    Exists (fun p => Exists (fun q => And (And (Mem p I) (Mem q J)) (Equivalent (p.add q) z))) :=
  have b := (mem_iff_of_ordered (ordered_add oI oJ)).mp h
  let p := FiniteRatio.max I.lower (z.sub J.upper)
  have low : Le (z.sub J.upper) I.upper := FiniteRatio.sub_le_iff_le_add.mpr
    (FiniteRatio.le_congr (equivalent_refl z) (rationalRingLaws.add_comm _ _) b.right)
  have high : Le I.lower (z.sub J.lower) := FiniteRatio.le_sub_iff_add_le.mpr
    (FiniteRatio.le_congr (rationalRingLaws.add_comm _ _) (equivalent_refl z) b.left)
  have swap {t u : FiniteRatio} (g : Le (z.sub t) u) : Le (z.sub u) t :=
    FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr (equivalent_refl z)
      (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_le_iff_le_add.mp g))
  have swap' {t u : FiniteRatio} (g : Le u (z.sub t)) : Le t (z.sub u) :=
    FiniteRatio.le_sub_iff_add_le.mpr (FiniteRatio.le_congr (rationalRingLaws.add_comm _ _)
      (equivalent_refl z) (FiniteRatio.le_sub_iff_add_le.mp g))
  Exists.intro p (Exists.intro (z.sub p) (And.intro
    (And.intro
      ((mem_iff_of_ordered oI).mpr (And.intro (FiniteRatio.le_max_left _ _)
        (FiniteRatio.max_le oI low)))
      ((mem_iff_of_ordered oJ).mpr (And.intro
        (swap' (FiniteRatio.max_le high
          (FiniteRatio.add_le_add_left (FiniteRatio.neg_le_neg oJ) z)))
        (swap (FiniteRatio.le_max_right _ _)))))
    (equivalent_trans (rationalRingLaws.add_comm _ _) (FiniteRatio.sub_add_cancel z p))))

/-- If `K` overlaps the sum of `I` and `J`, there are points `p` of `I` and `q` of `J` with `p + q`
in `K`. -/
theorem exists_add_of_overlap {I J K : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (oK : Ordered K) (h : Overlap K (I.add J)) : Exists (fun p => Exists (fun q =>
      And (And (Inside (point p) I) (Inside (point q) J)) (Inside (point (p.add q)) K))) :=
  (common_point h).elim (fun _ hz => (exists_add_of_mem oI oJ hz.right).elim (fun p hp =>
    hp.elim (fun q hq => Exists.intro p (Exists.intro q (And.intro
      (And.intro ((mem_iff_of_ordered oI).mp hq.left.left)
        ((mem_iff_of_ordered oJ).mp hq.left.right))
      ((mem_iff_of_ordered oK).mp (mem_congr (equivalent_symm hq.right) hz.left)))))))

/-- If `J - I` overlaps `K`, there are points `p` of `J` and `q` of `I` with `p - q` in `K`. -/
theorem exists_sub_of_overlap {I J K : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (h : Overlap (J.add I.neg) K) :
    Exists (fun p => Exists (fun q => And (And (Mem p J) (Mem q I)) (Mem (p.sub q) K))) :=
  (common_point h).elim (fun _ hz =>
    (exists_add_of_mem oJ ((ordered_neg_iff I).mpr oI) hz.left).elim (fun p hp =>
      hp.elim (fun q hq => Exists.intro p (Exists.intro q.neg (And.intro
        (And.intro hq.left.left (mem_of_neg hq.left.right))
        (mem_congr (equivalent_symm (equivalent_trans
          (FiniteRatio.add_congr (equivalent_refl p) (FiniteRatio.neg_neg q)) hq.right))
          hz.right))))))

/-- An interval minus itself contains zero. -/
theorem zero_mem_sub_self {I : RatioInterval} (o : Ordered I) : Mem zero (I.add I.neg) :=
  mem_congr (FiniteRatio.sub_self I.lower) (mem_add_of_ordered o ((ordered_neg_iff I).mpr o)
    (mem_lower I) (mem_neg_iff.mpr (mem_lower I)))

end Omega.RatioInterval
