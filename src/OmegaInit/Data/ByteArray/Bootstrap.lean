module
public import Init.Data.ByteArray.Bootstrap
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.push.eq_1 List.toByteArray.eq_1 List.toByteArray.loop.eq_def List.toByteArray.loop.induct_unfolding List.toByteArray.match_1.congr_eq_1 List.toByteArray.match_1.congr_eq_2)
end Omega
namespace Omega.ByteArray
export _root_.ByteArray (append data_push ext toList_data_append')
end Omega.ByteArray
namespace Omega.List
export _root_.List (toByteArray_append' toList_data_toByteArray)
end Omega.List
