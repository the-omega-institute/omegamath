module
public import Init.GetElem
public import OmegaInit.Data.List.Basic
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (GetElem GetElem.getElem.congr_simp GetElem? List.get?Internal.match_1 decidableGetElem? getElem_congr getElem_congr_coll getElem_congr_idx instGetElem?OfGetElemOfDecidable outOfBounds)
end Omega
namespace Omega.Array
export _root_.Array (instGetElemNatLtSize)
end Omega.Array
namespace Omega.GetElem
export _root_.GetElem (casesOn getElem mk rec recOn)
end Omega.GetElem
namespace Omega.GetElem?
export _root_.GetElem? (casesOn getElem! getElem? match_1 mk rec recOn toGetElem)
end Omega.GetElem?
namespace Omega.List
export _root_.List (get!Internal get!Internal_eq_getElem! get?Internal get?Internal_eq_getElem? getElem?_eq_getElem getElem_cons_drop getElem_mem instGetElem?NatLtLength instGetElemNatLtLength)
end Omega.List
