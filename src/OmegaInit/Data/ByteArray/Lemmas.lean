module
public import Init.Data.ByteArray.Lemmas
public import OmegaInit.Data.ByteArray.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.ByteArray
export _root_.ByteArray (append_assoc append_empty data_append data_extract empty_append extract_append_eq_right extract_eq_empty_iff extract_extract extract_same extract_zero_size fastAppend_eq_copySlice getElem_append_left getElem_extract getElem_extract_aux size_append size_empty size_eq_zero_iff size_extract toList_data_append)
end Omega.ByteArray
namespace Omega.List
export _root_.List (data_toByteArray getElem_toByteArray size_toByteArray toByteArray_append)
end Omega.List
