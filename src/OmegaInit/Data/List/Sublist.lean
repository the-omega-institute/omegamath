module
public import Init.Data.List.Sublist
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic

public section

namespace Omega.List.IsInfix
export _root_.List.IsInfix (sublist)
end Omega.List.IsInfix

namespace Omega.List.IsPrefix
export _root_.List.IsPrefix (isInfix sublist)
end Omega.List.IsPrefix

namespace Omega.List.IsSuffix
export _root_.List.IsSuffix (isInfix sublist)
end Omega.List.IsSuffix

namespace Omega.List.Sublist
export _root_.List.Sublist (eq_of_length length_le refl trans)
end Omega.List.Sublist

namespace Omega.List
export _root_.List (nil_sublist replicate_sublist_replicate sublist_append_left sublist_append_right sublist_cons_self tail_sublist)
end Omega.List

namespace Omega
export _root_ (List.Sublist.refl._f List.nil_sublist._f List.sublist_append_left._f List.sublist_append_right._f)
end Omega
