module
public import Init.Data.NeZero
public import OmegaInit.Core
public import OmegaInit.Data.Zero

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (NeZero instNeZeroNatHAdd instNeZeroNatHAdd_1 instNeZeroNatHMul instNeZeroNatIte ite.congr_simp neZero_iff neZero_zero_iff_false)
end Omega
namespace Omega.NeZero
export _root_.NeZero (casesOn mk ne ne' out rec recOn)
end Omega.NeZero
