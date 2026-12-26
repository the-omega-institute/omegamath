/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.IntCast
public import OmegaMath.Algebra.OrderedRing.Basic

/-!
Omega original.

The map from the integers to a linearly ordered commutative ring preserves and reflects the order.
-/

noncomputable section

@[expose] public section

namespace Omega.OrderedRingOps.Laws

variable {A : Type} {relation : A → A → Prop} {o : OrderedRingOps A relation} (law : o.Laws)
include law


omit law in
private theorem int_lt_or_le (z w : Int) : Or (z.lt w) (w.le z) :=
  (Int.lt_trichotomy z w).elim Or.inl (fun h => Or.inr
    (h.elim (fun e => Int.le_of_eq e.symm) Int.le_of_lt))

private theorem natCast_nonneg (n : Nat) : o.le o.ring.zero (o.ring.natCast n) :=
  Nat.rec (motive := fun n => o.le o.ring.zero (o.ring.natCast n)) (law.le_refl o.ring.zero)
    (fun _ ih => law.add_nonneg ih law.zero_le_one) n

private theorem natCast_succ_pos (n : Nat) : o.lt o.ring.zero (o.ring.natCast n.succ) :=
  law.lt_of_lt_of_le law.zero_lt_one (law.le_congr (law.ring.zero_add o.ring.one)
    (law.ring.refl _) (law.add_le_add_right (natCast_nonneg law n) o.ring.one))

private theorem intCast_mono {z w : Int} (h : z.le w) :
    o.le (o.ring.intCast z) (o.ring.intCast w) :=
  law.sub_nonneg_iff.mp (law.le_congr (law.ring.refl _) (law.ring.intCast_sub w z)
    ((Int.le.dest_sub h).elim (fun n e => Eq.subst (motive := fun x =>
      o.le o.ring.zero (o.ring.intCast x)) e.symm (natCast_nonneg law n))))

private theorem intCast_strict {z w : Int} (h : z.lt w) :
    o.lt (o.ring.intCast z) (o.ring.intCast w) := fun k =>
  let R := law.ring
  law.zero_lt_one (law.le_of_add_le_add_left (c := o.ring.intCast z)
    (law.le_congr (R.intCast_add_one z) (R.symm (R.add_zero (o.ring.intCast z)))
      (law.le_trans (intCast_mono law h) k)))

/-- The map from the integers preserves and reflects the order. -/
theorem intCast_le_iff {z w : Int} :
    Iff (o.le (o.ring.intCast z) (o.ring.intCast w)) (z.le w) :=
  Iff.intro (fun h => (int_lt_or_le w z).elim
    (fun g => False.elim (intCast_strict law g h)) (fun g => g)) (intCast_mono law)

/-- The map from the integers preserves and reflects the strict order. -/
theorem intCast_lt_iff {z w : Int} :
    Iff (o.lt (o.ring.intCast z) (o.ring.intCast w)) (z.lt w) :=
  Iff.intro (fun h => (int_lt_or_le z w).elim (fun g => g)
    (fun g => False.elim (h (intCast_mono law g)))) (intCast_strict law)

/-- The image of an integer is nonnegative exactly when the integer is. -/
theorem intCast_nonneg_iff {z : Int} : Iff (o.le o.ring.zero (o.ring.intCast z)) (Int.zero.le z) :=
  law.intCast_le_iff (z := Int.zero)

/-- Integers with related images are equal. -/
theorem intCast_inj {z w : Int} (h : o.ring.eqv (o.ring.intCast z) (o.ring.intCast w)) : Eq z w :=
  Int.le_antisymm (law.intCast_le_iff.mp (law.le_of_eqv h))
    (law.intCast_le_iff.mp (law.le_of_eqv (law.ring.symm h)))

end Omega.OrderedRingOps.Laws
