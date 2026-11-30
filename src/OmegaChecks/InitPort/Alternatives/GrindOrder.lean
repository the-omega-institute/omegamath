module
import all Init.Grind.Order
import all Init.Grind.Offset
import all Init.Grind.Norm
import all Init.Grind.Lemmas

/-! Constructive propagation of offset, Boolean, and logical constraints. -/

namespace OmegaChecks.InitPort.Alternatives

public theorem Lean.Grind.Order.int_lt : type_of% @_root_.Lean.Grind.Order.int_lt := by
  intro x y k k' eq lt
  have h : k' = k - 1 := eq_of_beq ((Int.beq'_eq_beq ..).symm.trans eq)
  cases h
  exact Int.add_sub_assoc y k 1 ▸ Int.le_sub_one_of_lt lt

private theorem notOfEqFalse {p : Prop} (eq : p = False) : ¬p := fun hp => Eq.mp eq hp

/-- Remove a common right-hand offset while retaining truncated subtraction. -/
private theorem moveOffset {u v i j : Nat} (h : u+i ≤ v+j) : u ≤ v+(j-i) := by
  have upper : j ≤ (j-i)+i := Nat.le_add_of_sub_le (Nat.le_refl (j-i))
  apply Nat.le_of_add_le_add_right (b := i)
  exact (Nat.add_assoc v (j-i) i).symm ▸ Nat.le_trans h (Nat.add_le_add_left upper v)

/-- The larger offset can be reduced on the left when the smaller offset cancels. -/
private theorem cancelOffset {u v i j : Nat} (s : j ≤ i) (h : u+i ≤ v+j) : u+(i-j) ≤ v := by
  apply Nat.le_of_add_le_add_right (b := j)
  rwa [Nat.add_assoc, Nat.sub_add_cancel s]

private theorem crossOffset {u w v i j : Nat} (a : u ≤ w+i) (b : w+j ≤ v) : u+j ≤ v+i := by
  have step := Nat.add_le_add_right a j
  rw [Nat.add_right_comm] at step
  exact Nat.le_trans step (Nat.add_le_add_right b i)

public theorem Lean.Grind.Nat.le_ro : type_of% @_root_.Lean.Grind.Nat.le_ro :=
  fun _ _ _ _ => Nat.le_trans

public theorem Lean.Grind.Nat.le_lo : type_of% @_root_.Lean.Grind.Nat.le_lo :=
  fun _ _ _ k a => Nat.le_trans (Nat.add_le_add_right a k)

public theorem Lean.Grind.Nat.lo_le : type_of% @_root_.Lean.Grind.Nat.lo_le :=
  fun _ _ _ _ => Nat.le_trans

public theorem Lean.Grind.Nat.lo_lo : type_of% @_root_.Lean.Grind.Nat.lo_lo := by
  intro u w v i j a b
  rw [← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right a j) b

public theorem Lean.Grind.Nat.lo_ro_1 : type_of% @_root_.Lean.Grind.Nat.lo_ro_1 :=
  fun _ _ _ _ _ cert a b => cancelOffset (Nat.le_of_lt (of_decide_eq_true cert)) (Nat.le_trans a b)

public theorem Lean.Grind.Nat.lo_ro_2 : type_of% @_root_.Lean.Grind.Nat.lo_ro_2 :=
  fun _ _ _ _ _ a b => moveOffset (Nat.le_trans a b)

public theorem Lean.Grind.Nat.ro_le : type_of% @_root_.Lean.Grind.Nat.ro_le :=
  fun _ _ _ k a b => Nat.le_trans a (Nat.add_le_add_right b k)

public theorem Lean.Grind.Nat.ro_lo_1 : type_of% @_root_.Lean.Grind.Nat.ro_lo_1 :=
  fun _ _ _ _ _ a b => moveOffset (crossOffset a b)

public theorem Lean.Grind.Nat.ro_lo_2 : type_of% @_root_.Lean.Grind.Nat.ro_lo_2 :=
  fun _ _ _ _ _ cert a b => cancelOffset (Nat.le_of_lt (of_decide_eq_true cert)) (crossOffset a b)

public theorem Lean.Grind.Nat.ro_ro : type_of% @_root_.Lean.Grind.Nat.ro_ro := by
  intro u w v i j a b
  have h := Nat.le_trans a (Nat.add_le_add_right b i)
  rwa [Nat.add_right_comm, Nat.add_assoc] at h

public theorem Lean.Grind.Nat.unsat_lo_ro : type_of% @_root_.Lean.Grind.Nat.unsat_lo_ro :=
  fun _ _ _ _ cert a b => Nat.not_le_of_lt (of_decide_eq_true cert) (Nat.le_of_add_le_add_left (Nat.le_trans a b))

public theorem Lean.Grind.Nat.unsat_le_lo : type_of% @_root_.Lean.Grind.Nat.unsat_le_lo := by
  intro u v k cert a b
  have bad : v+k ≤ v+0 := Nat.le_trans b a
  exact Nat.not_le_of_lt (of_decide_eq_true cert) (Nat.le_of_add_le_add_left bad)

public theorem Lean.Grind.Nat.unsat_lo_lo : type_of% @_root_.Lean.Grind.Nat.unsat_lo_lo := by
  intro u v i j cert a b
  have bad : u+(i+j) ≤ u+0 := (Nat.add_assoc u i j) ▸ Nat.le_trans (Nat.add_le_add_right a j) b
  exact Nat.not_le_of_lt (of_decide_eq_true cert) (Nat.le_of_add_le_add_left bad)

public theorem Lean.Grind.Nat.eq_of_le_of_le : type_of% @_root_.Lean.Grind.Nat.eq_of_le_of_le :=
  fun _ _ => Nat.le_antisymm

public theorem Lean.Grind.Nat.le_of_eq_1 : type_of% @_root_.Lean.Grind.Nat.le_of_eq_1 :=
  fun _ _ => Nat.le_of_eq

public theorem Lean.Grind.Nat.le_of_eq_2 : type_of% @_root_.Lean.Grind.Nat.le_of_eq_2 :=
  fun _ _ eq => Nat.le_of_eq eq.symm

public theorem Lean.Grind.Nat.le_offset : type_of% @_root_.Lean.Grind.Nat.le_offset :=
  fun a k => Nat.le_add_left k a

public theorem Lean.Grind.Nat.of_le_eq_false : type_of% @_root_.Lean.Grind.Nat.of_le_eq_false :=
  fun _ _ eq => Nat.lt_of_not_ge (notOfEqFalse eq)

public theorem Lean.Grind.Nat.of_lo_eq_false_1 : type_of% @_root_.Lean.Grind.Nat.of_lo_eq_false_1 :=
  fun _ _ eq => Nat.le_of_not_gt (notOfEqFalse eq)

public theorem Lean.Grind.Nat.of_lo_eq_false : type_of% @_root_.Lean.Grind.Nat.of_lo_eq_false := by
  intro u v k eq
  have lt := Nat.lt_of_not_ge (notOfEqFalse eq)
  cases k with
  | zero => exact Nat.le_of_lt lt
  | succ k => exact Nat.le_of_lt_succ lt

public theorem Lean.Grind.Nat.of_ro_eq_false : type_of% @_root_.Lean.Grind.Nat.of_ro_eq_false :=
  fun _ _ _ eq => Nat.lt_of_not_ge (notOfEqFalse eq)

public theorem Lean.Grind.false_of_not_eq_self : type_of% @_root_.Lean.Grind.false_of_not_eq_self := by
  intro a eq
  have neg : ¬a := fun ha => (eq.mpr ha) ha
  exact neg (eq.mp neg)

public theorem Lean.Grind.decide_eq_true : type_of% @_root_.Lean.Grind.decide_eq_true :=
  fun eq => _root_.decide_eq_true (eq.mpr True.intro)

public theorem Lean.Grind.decide_eq_false : type_of% @_root_.Lean.Grind.decide_eq_false :=
  fun eq => _root_.decide_eq_false (notOfEqFalse eq)

public theorem Lean.Grind.bne_eq_decide_not_eq : type_of% @_root_.Lean.Grind.bne_eq_decide_not_eq := by
  intro α _ _ _ a b
  cases h : (a == b) with
  | false =>
    have neq : a ≠ b := beq_eq_false_iff_ne.mp h
    change (!(a == b)) = decide (a ≠ b)
    rw [h, _root_.decide_eq_true neq]
    rfl
  | true =>
    have eq : a = b := eq_of_beq h
    change (!(a == b)) = decide (a ≠ b)
    rw [h, _root_.decide_eq_false (fun neq => neq eq)]
    rfl

end OmegaChecks.InitPort.Alternatives
