module
public import Init.GetElem
public import OmegaInit.Data.List.Basic
public import OmegaInit.Util

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (GetElem GetElem? decidableGetElem? getElem_congr getElem_congr_coll getElem_congr_idx
  instGetElem?OfGetElemOfDecidable outOfBounds)
end Omega
namespace Omega.Array
export _root_.Array (instGetElemNatLtSize)
end Omega.Array
namespace Omega.GetElem
export _root_.GetElem (casesOn getElem mk rec recOn)
end Omega.GetElem
namespace Omega.GetElem?
export _root_.GetElem? (casesOn getElem! getElem? mk rec recOn toGetElem)
end Omega.GetElem?
namespace Omega.List
export _root_.List (getElem_cons_drop instGetElemNatLtLength)
end Omega.List

namespace Omega
export _root_ (getElem_congr_idx)
end Omega
