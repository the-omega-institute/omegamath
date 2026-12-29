module
public import Init.GetElem
public import OmegaInit.Data.List.Basic
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.get!Internal.eq_1 Array.getInternal.congr_simp GetElem GetElem.getElem.congr_simp GetElem.mk.noConfusion GetElem? GetElem?.mk.noConfusion LawfulGetElem List.get?Internal.match_1 decidableGetElem? decidableGetElem?.congr_simp dite.congr_simp getElem!_neg getElem!_pos getElem?_eq_none_iff getElem?_eq_some_getElem_iff getElem?_eq_some_iff getElem?_neg getElem?_pos getElem_congr getElem_congr_coll getElem_congr_idx getElem_of_getElem? get_getElem? instGetElem?OfGetElemOfDecidable instLawfulGetElem none_eq_getElem?_iff of_getElem?_eq_some of_getElem_eq outOfBounds outOfBounds_eq_default some_eq_getElem?_iff some_getElem_eq_getElem?_iff «term__[_]'_» «term__[_]_!» «term__[_]_?» «term__[_]»)
end Omega
namespace Omega.Array
export _root_.Array (get!Internal_eq_getElem! getInternal_eq_getElem instGetElem?NatLtSize instGetElemNatLtSize instLawfulGetElemNatLtSize)
end Omega.Array
namespace Omega.Fin
export _root_.Fin (getElem!_fin getElem?_fin getElem_fin instGetElem?FinVal instGetElemFinVal instLawfulGetElemValOfNat)
end Omega.Fin
namespace Omega.GetElem
export _root_.GetElem (casesOn ctorIdx getElem mk noConfusion noConfusionType rec recOn)
end Omega.GetElem
namespace Omega.GetElem?
export _root_.GetElem? (casesOn ctorIdx getElem! getElem? match_1 mk noConfusion noConfusionType rec recOn toGetElem)
end Omega.GetElem?
namespace Omega.LawfulGetElem
export _root_.LawfulGetElem (casesOn getElem!_def getElem?_def mk rec recOn)
end Omega.LawfulGetElem
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (instGetElemNatTrue)
end Omega.Lean.Syntax
namespace Omega.List
export _root_.List (get!Internal get!Internal_eq_getElem! get?Internal get?Internal_eq_getElem? getElem?_eq_getElem getElem?_eq_none getElem?_eq_none_iff getElem_cons_drop getElem_cons_drop_succ_eq_drop getElem_cons_succ getElem_cons_zero getElem_mem instGetElem?NatLtLength instGetElemNatLtLength instLawfulGetElemNatLtLength none_eq_getElem?_iff)
end Omega.List
