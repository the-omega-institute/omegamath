/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Common
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent

/-!
Omega original.

Irrational numbers given by sequences of rational intervals. A sequence is irrational if for every
rational number some interval of the sequence does not contain it. This is stronger than the
statement that no rational number lies in all intervals: it gives a positive distance from every
rational number. Both forms pass between overlapping convergent sequences.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt)
open RatioInterval (Inside)

/-- Every rational number is missed by some interval of the sequence. For ordered nested intervals
this says that the number given by the sequence is irrational. -/
def Irrational (I : Nat → RatioInterval) : Prop :=
  ∀ r : FiniteRatio, Exists fun n : Nat => Not (RatioInterval.Overlap (I n) (point r))

/-- An irrational sequence overlaps no constant rational sequence. -/
theorem Irrational.not_overlap {I : Nat → RatioInterval} (h : Irrational I) (r : FiniteRatio) :
    Not (Overlap I (const r)) := fun g => (h r).elim (fun n hn => hn (g n))

/-- In a nested irrational sequence every rational number is missed by all intervals from some
level on. -/
theorem Irrational.eventually {I : Nat → RatioInterval} (h : Irrational I) (nI : Nested I)
    (r : FiniteRatio) : Exists fun N : Nat => ∀ n, Nat.le N n →
      Not (RatioInterval.Overlap (I n) (point r)) :=
  (h r).elim (fun N hN => Exists.intro N (fun n l g =>
    hN (overlap_mono g (nI N n l) (RatioInterval.inside_refl _))))

/-- If every rational number that lies in an interval of `J` has an image under `f` in the interval
of `I` of the same level and `I` is irrational, then `J` is irrational. -/
theorem Irrational.of_image {I J : Nat → RatioInterval} (h : Irrational I)
    (f : FiniteRatio → FiniteRatio) (g : ∀ r n, RatioInterval.Overlap (J n) (point r) →
      RatioInterval.Overlap (I n) (point (f r))) : Irrational J := fun r =>
  (h (f r)).elim (fun n hn => Exists.intro n (fun o => hn (g r n o)))

/-- If the interval `I` misses `r`, every interval `J` that overlaps `I` and is narrow enough misses
`r` as well. -/
theorem exists_gap {I : RatioInterval} {r : FiniteRatio}
    (h : Not (RatioInterval.Overlap I (point r))) : Exists fun δ : FiniteRatio =>
      And (Lt FiniteRatio.zero δ) (∀ J : RatioInterval, RatioInterval.Overlap I J →
        Lt J.width δ → Not (RatioInterval.Overlap J (point r))) :=
  (FiniteRatio.lt_or_le r I.lower).elim
    (fun l => Exists.intro (I.lower.sub r) (And.intro (FiniteRatio.sub_pos_iff.mpr l)
      (fun _ o w g => FiniteRatio.lt_iff_not_le.mp w
        (FiniteRatio.add_le_add o.left (FiniteRatio.neg_le_neg g.left)))))
    (fun l => (FiniteRatio.lt_or_le I.upper r).elim
      (fun u => Exists.intro (r.sub I.upper) (And.intro (FiniteRatio.sub_pos_iff.mpr u)
        (fun _ o w g => FiniteRatio.lt_iff_not_le.mp w
          (FiniteRatio.add_le_add g.right (FiniteRatio.neg_le_neg o.right)))))
      (fun u => (h (And.intro l u)).elim))

/-- A convergent sequence that overlaps a nested irrational sequence is irrational. -/
theorem Irrational.of_overlap {I J : Nat → RatioInterval} (h : Irrational I) (nI : Nested I)
    (cJ : Convergent J) (e : Overlap I J) : Irrational J := fun r =>
  (h r).elim (fun n hn => (exists_gap hn).elim (fun _ hδ =>
    (cJ.beyond hδ.left Nat.zero).elim (fun m hm => Exists.intro m
      (hδ.right (J m) (overlap_levels nI cJ.nested e n m) hm.right))))

/-- Two convergent sequences that overlap are both irrational or both not. -/
theorem irrational_iff_of_overlap {I J : Nat → RatioInterval} (cI : Convergent I)
    (cJ : Convergent J) (e : Overlap I J) : Iff (Irrational I) (Irrational J) :=
  Iff.intro (fun h => h.of_overlap cI.nested cJ e)
    (fun h => h.of_overlap cJ.nested cI (overlap_symm e))

end Omega.RatioInterval.Sequence
