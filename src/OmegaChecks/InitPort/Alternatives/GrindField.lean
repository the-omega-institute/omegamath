module
import all Init.Grind.Ring.Basic
import all Init.Grind.Ring.Field
import all Init.Grind.Ordered.Ring
import all Init.Grind.Ordered.Field
import all Init.GrindInstances.Ring.Int

/-! Field inverses, integer casts, and signs derived from the algebraic structure. -/

open Lean.Grind
namespace OmegaChecks.InitPort.Alternatives

public theorem Lean.Grind.Field.eq_inv_of_mul_eq_one :
    type_of% @_root_.Lean.Grind.Field.eq_inv_of_mul_eq_one := by
  intro α _ a b one
  have nz : b ≠ 0 := fun zero => Field.zero_ne_one ((Semiring.mul_zero a).symm.trans (zero ▸ one))
  have h := congrArg (fun t : α => t * b⁻¹) one
  rwa [Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one, Semiring.one_mul] at h

public theorem Lean.Grind.Field.inv_inv : type_of% @_root_.Lean.Grind.Field.inv_inv := by
  intro α _ a
  have back := Field.zpow_neg a (-1 : Int)
  change a ^ (1 : Int) = (a ^ (-1 : Int))⁻¹ at back
  rw [Field.zpow_one, Field.zpow_neg_one] at back
  exact back.symm

public theorem Lean.Grind.Field.inv_eq_zero_iff : type_of% @_root_.Lean.Grind.Field.inv_eq_zero_iff := by
  intro α _ a
  constructor
  · intro h
    have e := congrArg Inv.inv h
    rwa [_root_.Lean.Grind.Field.inv_inv, Field.inv_zero] at e
  · rintro rfl
    exact Field.inv_zero

public theorem Lean.Grind.Field.zero_eq_inv_iff : type_of% @_root_.Lean.Grind.Field.zero_eq_inv_iff := by
  intro α _ a
  exact ⟨fun h => (_root_.Lean.Grind.Field.inv_eq_zero_iff.mp h.symm).symm,
    fun h => (_root_.Lean.Grind.Field.inv_eq_zero_iff.mpr h.symm).symm⟩

section
attribute [local instance] Semiring.natCast Ring.intCast

public theorem Lean.Grind.Field.intCast_div_of_dvd : type_of% @_root_.Lean.Grind.Field.intCast_div_of_dvd := by
  intro α _ x y divides nz
  obtain ⟨z, rfl⟩ := divides
  have hy : y ≠ 0 := fun h => nz (h ▸ Ring.intCast_zero)
  rw [Int.mul_ediv_cancel_left _ hy, Ring.intCast_mul, CommSemiring.mul_comm, Field.div_eq_mul_inv,
      Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

public theorem Lean.Grind.Field.natCast_div_of_dvd : type_of% @_root_.Lean.Grind.Field.natCast_div_of_dvd := by
  intro α _ x y divides nz
  obtain ⟨z, rfl⟩ := divides
  have hy : y ≠ 0 := fun h => nz (h ▸ Semiring.natCast_zero)
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hy), Semiring.natCast_mul, CommSemiring.mul_comm,
      Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

set_option linter.defProp false in
@[instance_reducible] public def Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero :
    type_of% @_root_.Lean.Grind.Field.noNatZeroDivisors.ofIsCharPZero := by
  intro α _ _
  apply NoNatZeroDivisors.mk'
  intro k a nz zero
  rw [Semiring.nsmul_eq_ofNat_mul, Semiring.ofNat_eq_natCast] at zero
  have h := congrArg (fun t : α => (k : α)⁻¹ * t) zero
  rwa [← Semiring.mul_assoc, Field.inv_mul_cancel (Field.natCast_ne_zero nz), Semiring.one_mul,
      Semiring.mul_zero] at h

public theorem Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg :
    type_of% @_root_.Lean.Grind.Ring.intCast_eq_ofNat_of_nonneg := by
  intro α _ x h
  cases x with
  | ofNat n => exact (Ring.intCast_natCast ..).trans (Semiring.ofNat_eq_natCast n).symm
  | negSucc n => contradiction

public theorem Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos :
    type_of% @_root_.Lean.Grind.Ring.intCast_eq_ofNat_of_nonpos := by
  intro α _ x h
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact Ring.intCast_zero.trans AddCommGroup.neg_zero.symm
    | succ n => contradiction
  | negSucc n =>
    change Int.cast (R := α) (-((n+1 : Nat) : Int)) = -OfNat.ofNat (n+1)
    rw [Ring.intCast_neg, Ring.intCast_natCast, Semiring.ofNat_eq_natCast (n+1)]

public theorem Lean.Grind.OrderedRing.pos_intCast_of_pos :
    type_of% @_root_.Lean.Grind.OrderedRing.pos_intCast_of_pos := by
  intro α _ _ _ _ _ _ x h
  cases x with
  | ofNat n =>
    change 0 < Int.cast (R := α) (n : Int)
    rw [Ring.intCast_natCast]
    exact OrderedRing.pos_natCast_of_pos n (Int.natCast_pos.mp h)
  | negSucc n => exact False.elim (Int.not_lt_of_ge (Int.le_of_lt (Int.negSucc_lt_zero n)) h)

public theorem Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg :
    type_of% @_root_.Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg := by
  intro α _ _ _ _ _ _ x h
  cases x with
  | ofNat n =>
    change 0 ≤ Int.cast (R := α) (n : Int)
    rw [Ring.intCast_natCast]
    exact OrderedRing.natCast_nonneg
  | negSucc n => exact False.elim (Int.not_le_of_gt (Int.negSucc_lt_zero n) h)

public theorem Lean.Grind.OrderedRing.neg_intCast_of_neg :
    type_of% @_root_.Lean.Grind.OrderedRing.neg_intCast_of_neg := by
  intro α _ _ _ _ _ _ x h
  have pos := _root_.Lean.Grind.OrderedRing.pos_intCast_of_pos (R := α) (-x) (Int.neg_pos_of_neg h)
  rw [Ring.intCast_neg] at pos
  exact OrderedAdd.neg_pos_iff.mp pos

public theorem Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos :
    type_of% @_root_.Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos := by
  intro α _ _ _ _ _ _ x h
  have pos := _root_.Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg (R := α) (-x) (Int.neg_nonneg_of_nonpos h)
  rw [Ring.intCast_neg] at pos
  exact OrderedAdd.neg_nonneg_iff.mp pos

public theorem Lean.Grind.OrderedRing.le_of_intCast_le_intCast :
    type_of% @_root_.Lean.Grind.OrderedRing.le_of_intCast_le_intCast := by
  intro α ring le lt law pre ord a b h
  apply Int.le_of_not_gt
  intro gt
  have sign := _root_.Lean.Grind.OrderedRing.neg_intCast_of_neg (R := α) (b - a) (Int.sub_neg_of_lt gt)
  rw [Ring.intCast_sub] at sign
  exact Preorder.not_ge_of_lt sign (OrderedAdd.sub_nonneg_iff.mpr h)

public theorem Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast :
    type_of% @_root_.Lean.Grind.OrderedRing.lt_of_intCast_lt_intCast := by
  intro α ring le lt law pre ord a b h
  apply Int.lt_of_not_ge
  intro ge
  have sign := _root_.Lean.Grind.OrderedRing.nonpos_intCast_of_nonpos (R := α) (b - a) (Int.sub_nonpos_of_le ge)
  rw [Ring.intCast_sub] at sign
  exact Preorder.not_ge_of_lt (OrderedAdd.sub_pos_iff.mpr h) sign

end

public theorem Lean.Grind.Ring.neg_ofNat_sub : type_of% @_root_.Lean.Grind.Ring.neg_ofNat_sub := by
  intro α _ x y h
  rw [Ring.ofNat_sub h, AddCommGroup.neg_sub]

public theorem Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos :
    type_of% @_root_.Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos := by
  intro α _ _ _ _ _ _ a b neg pos
  have h := OrderedRing.mul_pos (OrderedAdd.neg_pos_iff.mpr neg) pos
  rw [Ring.neg_mul] at h
  exact OrderedAdd.neg_pos_iff.mp h

public theorem Lean.Grind.OrderedRing.mul_neg_of_pos_of_neg :
    type_of% @_root_.Lean.Grind.OrderedRing.mul_neg_of_pos_of_neg := by
  intro α _ _ _ _ _ _ a b pos neg
  have h := OrderedRing.mul_pos pos (OrderedAdd.neg_pos_iff.mpr neg)
  rw [Ring.mul_neg] at h
  exact OrderedAdd.neg_pos_iff.mp h

public theorem Lean.Grind.OrderedRing.sq_pos : type_of% @_root_.Lean.Grind.OrderedRing.sq_pos := by
  intro α _ _ _ _ _ _ a nz
  rw [Semiring.pow_two]
  cases Std.le_total (a := 0) (b := a) with
  | inl le =>
    have pos := Std.lt_iff_le_and_not_ge.mpr ⟨le, fun ge => nz (Std.le_antisymm ge le)⟩
    exact OrderedRing.mul_pos pos pos
  | inr le =>
    have neg := Std.lt_iff_le_and_not_ge.mpr ⟨le, fun ge => nz (Std.le_antisymm le ge)⟩
    exact OrderedRing.mul_pos_of_neg_of_neg neg neg


set_option linter.defProp false in
@[instance_reducible] public def Lean.Grind.IsCharP.mk' : type_of% @_root_.Lean.Grind.IsCharP.mk' := by
  intro p α ring criterion
  have congruentNumerals {x y : Nat} (le : y ≤ x) :
      OfNat.ofNat (α := α) x = OfNat.ofNat y ↔ x % p = y % p := by
    have sub := (Ring.ofNat_sub (α := α) le).symm
    have castMod : (x-y) % p = 0 ↔ (Int.ofNat x - Int.ofNat y) % Int.ofNat p = 0 := by
      have diff : Int.ofNat (x-y) = Int.ofNat x - Int.ofNat y := Int.ofNat_sub le
      exact Int.ofNat_eq_zero.symm.trans (Iff.of_eq (congrArg (fun z : Int => z % Int.ofNat p = 0) diff))
    exact AddCommGroup.sub_eq_zero_iff.symm.trans <|
      (Iff.of_eq (congrArg (fun t : α => t = 0) sub)).trans <|
        (criterion (x-y)).trans (castMod.trans (_root_.Int.emod_eq_emod_iff_emod_sub_eq_zero.symm.trans Int.ofNat_inj))

  constructor
  intro x y
  cases Nat.le_total y x with
  | inl le => exact congruentNumerals le
  | inr le =>
    have h := congruentNumerals le
    exact ⟨fun e => (h.mp e.symm).symm, fun e => (h.mpr e.symm).symm⟩

set_option linter.defProp false in
public theorem Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT :
    type_of% @_root_.Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT := by
  intro α ring le lt law pre ord
  constructor
  intro x y
  rw [Nat.mod_zero, Nat.mod_zero]
  constructor
  · intro e
    have cast := (Semiring.ofNat_eq_natCast x).symm.trans (e.trans (Semiring.ofNat_eq_natCast y))
    exact Nat.le_antisymm
      (OrderedRing.le_of_natCast_le_natCast (R := α) x y (cast ▸ Std.le_refl _))
      (OrderedRing.le_of_natCast_le_natCast (R := α) y x (cast ▸ Std.le_refl _))
  · rintro rfl
    rfl

private theorem strictSign {α : Type u} [Ring α] [LE α] [LT α] [Std.LawfulOrderLT α]
    [Std.IsLinearOrder α] {a : α} (nz : a ≠ 0) : 0 < a ∨ a < 0 := by
  cases Std.le_total (a := 0) (b := a) with
  | inl le => exact .inl (Std.lt_iff_le_and_not_ge.mpr ⟨le, fun ge => nz (Std.le_antisymm ge le)⟩)
  | inr le => exact .inr (Std.lt_iff_le_and_not_ge.mpr ⟨le, fun ge => nz (Std.le_antisymm le ge)⟩)

public theorem Lean.Grind.OrderedRing.mul_pos_iff : type_of% @_root_.Lean.Grind.OrderedRing.mul_pos_iff := by
  intro α _ _ _ _ _ _ a b
  constructor
  · intro pos
    have nz : a * b ≠ 0 := fun eq => (Preorder.lt_irrefl 0) (eq ▸ pos)
    have na : a ≠ 0 := fun eq => nz ((congrArg (· * b) eq).trans (Semiring.zero_mul _))
    have nb : b ≠ 0 := fun eq => nz ((congrArg (a * ·) eq).trans (Semiring.mul_zero _))
    have notNeg : ¬ a*b < 0 := Preorder.not_gt_of_lt pos
    cases strictSign na with
    | inl pa =>
      cases strictSign nb with
      | inl pb => exact .inl ⟨pa,pb⟩
      | inr nb => exact False.elim (notNeg (_root_.Lean.Grind.OrderedRing.mul_neg_of_pos_of_neg pa nb))
    | inr na =>
      cases strictSign nb with
      | inl pb => exact False.elim (notNeg (_root_.Lean.Grind.OrderedRing.mul_neg_of_neg_of_pos na pb))
      | inr nb => exact .inr ⟨na,nb⟩
  · rintro (⟨pa,pb⟩ | ⟨na,nb⟩)
    · exact OrderedRing.mul_pos pa pb
    · exact OrderedRing.mul_pos_of_neg_of_neg na nb

private theorem natPowerUnit {α : Type u} [Field α] (a : α) (nz : a ≠ 0) (n : Nat) :
    (a ^ n) * (a⁻¹ ^ n) = 1 := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.mul_assoc, CommSemiring.mul_left_comm a,
      Field.mul_inv_cancel nz, Semiring.mul_one, ih]

public theorem Lean.Grind.Field.zpow_add_one : type_of% @_root_.Lean.Grind.Field.zpow_add_one := by
  intro α _ a nz n
  cases n with
  | ofNat n => exact Field.zpow_succ a n
  | negSucc n =>
    have eq : (Int.negSucc n) + 1 = -(n : Int) := by cases n <;> rfl
    rw [eq, Field.zpow_neg, Field.zpow_natCast]
    change (a ^ n)⁻¹ = a ^ (-((n+1 : Nat) : Int)) * a
    rw [Field.zpow_neg, Field.zpow_natCast]
    have inv (j : Nat) : ((a ^ j)⁻¹ : α) = a⁻¹ ^ j := by
      apply Eq.symm
      apply _root_.Lean.Grind.Field.eq_inv_of_mul_eq_one
      exact (CommSemiring.mul_comm ..).trans (natPowerUnit a nz j)
    rw [inv, inv, Semiring.pow_succ, Semiring.mul_assoc, Field.inv_mul_cancel nz, Semiring.mul_one]

public theorem Lean.Grind.Field.zpow_sub_one : type_of% @_root_.Lean.Grind.Field.zpow_sub_one := by
  intro α _ a nz n
  have e := congrArg (fun t : α => t * a⁻¹) (_root_.Lean.Grind.Field.zpow_add_one nz (n-1))
  rw [Int.sub_add_cancel, Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one] at e
  exact e.symm

private theorem signOfInverse {α : Type u} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α]
    [Std.IsLinearOrder α] [OrderedRing α] {a : α} (nz : a⁻¹ ≠ 0) :
    (0 < a ∧ 0 < a⁻¹) ∨ (a < 0 ∧ a⁻¹ < 0) := by
  have ne : a ≠ 0 := fun h => nz (Field.inv_eq_zero_iff.mpr h)
  have positive : 0 < a * a⁻¹ := by rw [Field.mul_inv_cancel ne]; exact OrderedRing.zero_lt_one
  exact OrderedRing.mul_pos_iff.mp positive

public theorem Lean.Grind.Field.IsOrdered.pos_of_inv_pos :
    type_of% @_root_.Lean.Grind.Field.IsOrdered.pos_of_inv_pos := by
  intro α _ _ _ _ _ _ a pos
  cases signOfInverse (Preorder.ne_of_gt pos) with
  | inl same => exact same.1
  | inr opp => exact False.elim ((Preorder.not_gt_of_lt pos) opp.2)

public theorem Lean.Grind.Field.IsOrdered.inv_neg_iff :
    type_of% @_root_.Lean.Grind.Field.IsOrdered.inv_neg_iff := by
  intro α _ _ _ _ _ _ a
  have forward {t : α} (neg : t⁻¹ < 0) : t < 0 := by
    cases signOfInverse (Preorder.ne_of_lt neg) with
    | inl opp => exact False.elim ((Preorder.not_gt_of_lt neg) opp.2)
    | inr same => exact same.1
  constructor
  · exact forward
  · intro neg
    apply forward
    rwa [_root_.Lean.Grind.Field.inv_inv]

set_option linter.defProp false in
@[instance_reducible] public def Lean.Grind.instIsCharPIntOfNatNat :
    type_of% @_root_.Lean.Grind.instIsCharPIntOfNatNat := by
  constructor
  intro x y
  rw [Nat.mod_zero, Nat.mod_zero]
  exact Int.ofNat_inj

end OmegaChecks.InitPort.Alternatives
