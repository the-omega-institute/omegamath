/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.Threshold
import all OmegaMath.Computability.ArchivePeriod.GreatestGap
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The observation bound is symmetric. The first excess attaining it can change when
the clocks are exchanged. Each call returns its own threshold.
-/

public section

namespace Omega.Computability.ArchivePeriod
open Omega

/-- Both calls return the same bound. Their individual thresholds are exact, as is
their maximum for simultaneous attainment. The scaled bound need only be sufficient. -/
theorem observationRationalThreshold_both_exact (p q : Nat) (hp : Nat.lt Nat.zero p)
    (hq : Nat.lt Nat.zero q) (d : Nat) (hd : Nat.lt Nat.zero d) (pd : Arithmetic.Dvd d p)
    (qd : Arithmetic.Dvd d q) (obs : Nat → Nat) (tick : Nat) :
    Exists (fun bound => Exists (fun toLeft => Exists (fun toRight =>
      And (Eq (observationRationalThreshold p q hp hq d obs tick) (.some ⟨bound, toLeft⟩))
      (And (Eq (observationRationalThreshold q p hq hp d obs tick) (.some ⟨bound, toRight⟩))
      (∀ extra,
        let left := IsGreatestGap p q d (d.add extra) obs tick (Int.ofNat bound)
        let right := IsGreatestGap q p d (d.add extra) obs tick (Int.ofNat bound)
        And (Nat.le bound (((Nat.gcd p q).div d).mul extra) →
          Nat.le (Nat.max toLeft toRight) extra)
        (And (Iff (Nat.le toLeft extra) left)
        (And (Iff (Nat.le toRight extra) right)
          (Iff (Nat.le (Nat.max toLeft toRight) extra) (And left right))))))))) :=
  (observationRationalThreshold_exact p q hp hq d hd pd qd obs tick).elim fun bound l =>
    l.elim fun toLeft l =>
      (observationRationalThreshold_exact q p hq hp d hd qd pd obs tick).elim fun other r =>
        r.elim fun toRight r =>
          have same : Eq other bound := Nat.le_antisymm
            (r.right.right.left _ (exchange_walk hp hq obs l.right.left))
            (l.right.right.left _ (exchange_walk hq hp obs r.right.left))
          ⟨bound, toLeft, toRight, l.left,
            r.left.trans (congrArg (fun n => Option.some (Prod.mk n toRight)) same),
            fun extra =>
              have left := (l.right.right.right.right extra).left.trans
                (greatest_gap_iff hp hq hd (Nat.le_add_right d extra) pd qd obs tick bound).symm
              have right := Eq.subst (motive := fun n => Iff (Nat.le toRight extra)
                (IsGreatestGap q p d (d.add extra) obs tick (Int.ofNat n))) same
                ((r.right.right.right.right extra).left.trans
                  (greatest_gap_iff hq hp hd (Nat.le_add_right d extra) qd pd obs tick other).symm)
              ⟨fun enough => Nat.max_le.mpr
                 ⟨l.right.right.right.left _ enough,
                  r.right.right.right.left _ (Eq.mpr (Eq.map₂ (fun c m : Nat =>
                    Nat.le c ((m.div d).mul extra)) same (Nat.gcd_comm q p)) enough)⟩,
                left, right, Nat.max_le.trans (Iff.intro
                  (fun h => ⟨left.mp h.left, right.mp h.right⟩)
                  (fun h => ⟨left.mpr h.left, right.mpr h.right⟩))⟩⟩

end Omega.Computability.ArchivePeriod
