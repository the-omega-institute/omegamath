module
public import Init.Grind.Offset
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Lean.Grind
export _root_.Lean.Grind (isLE isLt)
end Omega.Lean.Grind
namespace Omega.Lean.Grind.Nat
export _root_.Lean.Grind.Nat (eq_of_le_of_le le_lo le_of_eq_1 le_of_eq_2 le_offset le_ro lo_le lo_lo lo_ro_1 lo_ro_2 of_le_eq_false of_lo_eq_false of_lo_eq_false_1 of_ro_eq_false ro_le ro_lo_1 ro_lo_2 ro_ro unsat_le_lo unsat_lo_lo unsat_lo_ro)
end Omega.Lean.Grind.Nat
