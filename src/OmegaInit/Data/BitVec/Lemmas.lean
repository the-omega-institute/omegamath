module
public import Init.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (extractLsb'_append_eq_right getLsbD_cons instIsLinearOrder le_antisymm le_def le_refl le_total le_trans lt_def not_le pos_iff_ne_zero setWidth_eq setWidth_succ toNat_eq toNat_pos toNat_zero)
end Omega.BitVec
