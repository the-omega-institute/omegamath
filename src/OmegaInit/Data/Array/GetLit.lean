module
public import Init.Data.Array.GetLit
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.getLit.congr_simp Array.toArrayLit.eq_1 Array.toListLitAux.congr_simp Array.toListLitAux.eq_1 Array.toListLitAux.eq_2 Array.toListLitAux.eq_def Array.toListLitAux.match_1 List.drop.eq_1 List.drop.eq_2 List.drop.eq_3 List.drop.eq_def)
end Omega
namespace Omega.Array
export _root_.Array (extLit getLit toArrayLit toArrayLit_eq toListLitAux)
end Omega.Array
