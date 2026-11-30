module
public import Init.GetElem
public import OmegaInit.Data.List.Basic
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (GetElem GetElem.getElem.congr_simp GetElem? LawfulGetElem List.get?Internal.match_1 decidableGetElem? getElem!_neg getElem!_pos getElem?_eq_none_iff getElem?_eq_some_getElem_iff getElem?_eq_some_iff getElem?_neg getElem?_pos getElem_congr getElem_congr_coll getElem_congr_idx get_getElem? instGetElem?OfGetElemOfDecidable instLawfulGetElem none_eq_getElem?_iff outOfBounds some_eq_getElem?_iff some_getElem_eq_getElem?_iff)
end Omega
namespace Omega.Array
export _root_.Array (instGetElem?NatLtSize instGetElemNatLtSize instLawfulGetElemNatLtSize)
end Omega.Array
namespace Omega.Fin
export _root_.Fin (instGetElemFinVal)
end Omega.Fin
namespace Omega.GetElem
export _root_.GetElem (casesOn getElem mk rec recOn)
end Omega.GetElem
namespace Omega.GetElem?
export _root_.GetElem? (casesOn getElem! getElem? match_1 mk rec recOn toGetElem)
end Omega.GetElem?
namespace Omega.LawfulGetElem
export _root_.LawfulGetElem (casesOn getElem!_def getElem?_def mk rec recOn)
end Omega.LawfulGetElem
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (instGetElemNatTrue)
end Omega.Lean.Syntax
namespace Omega.List
export _root_.List (get!Internal get!Internal_eq_getElem! get?Internal get?Internal_eq_getElem? getElem?_eq_getElem getElem?_eq_none getElem?_eq_none_iff getElem_cons_drop getElem_cons_zero getElem_mem instGetElem?NatLtLength instGetElemNatLtLength instLawfulGetElemNatLtLength)
end Omega.List
