module
prelude
import OmegaInit.Grind.Ring.Basic
import OmegaInit.Data.Nat.Lemmas
namespace Omega
private abbrev T := PUnit.{1}
@[instance_reducible] private def semiring : Lean.Grind.Semiring T where
  add := fun _ _ => PUnit.unit
  mul := fun _ _ => PUnit.unit
  natCast := ⟨fun _ => PUnit.unit⟩
  ofNat := fun _ => ⟨PUnit.unit⟩
  nsmul := ⟨fun _ _ => PUnit.unit⟩
  npow := ⟨fun _ _ => PUnit.unit⟩
  add_zero := fun _ => Eq.refl _
  add_assoc := fun _ _ _ => Eq.refl _
  add_comm := fun _ _ => Eq.refl _
  mul_assoc := fun _ _ _ => Eq.refl _
  mul_one := fun _ => Eq.refl _
  one_mul := fun _ => Eq.refl _
  left_distrib := fun _ _ _ => Eq.refl _
  right_distrib := fun _ _ _ => Eq.refl _
  zero_mul := fun _ => Eq.refl _
  mul_zero := fun _ => Eq.refl _
  pow_zero := fun _ => Eq.refl _
  pow_succ := fun _ _ => Eq.refl _

private example : Lean.Grind.Ring T where
  toSemiring := semiring
  neg := fun _ => PUnit.unit
  sub := fun _ _ => PUnit.unit
  intCast := ⟨fun _ => PUnit.unit⟩
  zsmul := ⟨fun _ _ => PUnit.unit⟩
  neg_add_cancel := fun _ => Eq.refl _
  sub_eq_add_neg := fun _ _ => Eq.refl _
  neg_zsmul := fun _ _ => Eq.refl _


private example : Lean.Grind.CommSemiring Nat :=
  let mul_comm := Nat.mul_comm
  let mul_one := Nat.mul_one
  let zero_mul := Nat.zero_mul
  let left_distrib := Nat.mul_add
  {
    toAdd := ⟨Nat.add⟩
    toMul := ⟨Nat.mul⟩
    nsmul := ⟨Nat.mul⟩
    npow := ⟨Nat.pow⟩
    add_assoc := Nat.add_assoc
    add_comm := Nat.add_comm
    add_zero := Nat.add_zero
    mul_assoc := Nat.mul_assoc
    mul_comm := Nat.mul_comm
    mul_one := Nat.mul_one
    left_distrib := Nat.mul_add
    zero_mul := Nat.zero_mul
    pow_zero := fun _ => Eq.refl _
    pow_succ := fun _ _ => Eq.refl _
    ofNat_succ := fun _ => Eq.refl _
  }
end Omega
