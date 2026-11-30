module
public import Init.Data.List.Nat.TakeDrop
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.MinMax

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (drop_append drop_append_of_le_length drop_eq_drop_iff drop_eq_drop_min drop_reverse drop_set_of_lt drop_take drop_take_self false_of_mem_take_findIdx findIdx?_take findIdx_take getElem?_drop getElem?_take getElem?_take_eq_none getElem_drop getElem_drop' getElem_take getElem_take' length_take length_take_le length_take_le' length_take_of_le length_zip length_zipWith lt_length_drop mem_take_iff_getElem min_findIdx_findIdx reverse_take reverse_zipWith set_eq_take_append_cons_drop take_append take_append_of_le_length take_eq_append_getElem_of_pos take_eq_dropLast take_eq_take_iff take_eq_take_min take_replicate take_reverse take_set_of_le take_take zipWith_eq_zipWith_take_min zipWith_replicate zip_eq_zip_take_min zip_replicate)
end Omega.List
