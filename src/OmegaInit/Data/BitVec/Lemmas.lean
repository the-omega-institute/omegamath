module
public import Init.Data.BitVec.Lemmas
public import OmegaInit.Data.BitVec.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.BitVec
export _root_.BitVec (extractLsb'_append_eq_right lt_def pos_iff_ne_zero toNat_pos toNat_zero)
end Omega.BitVec
