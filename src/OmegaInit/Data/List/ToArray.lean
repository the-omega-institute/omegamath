module
public import Init.Data.List.ToArray
public import OmegaInit.Data.List.Monadic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.find?.eq_1 Array.findSome?.eq_1 Array.findSomeM?.eq_1 Array.forIn'.loop.eq_1 Array.forIn'.loop.eq_2 Array.forM.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (swap_def)
end Omega.Array
namespace Omega.List
export _root_.List (append_toArray find?_toArray findSome?_toArray foldlM_toArray forIn'_toArray forIn_toArray forM_toArray forM_toArray' push_append_toArray push_toArray)
end Omega.List
