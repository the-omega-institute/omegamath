module
public import Init.Data.List.BasicAux
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.get.eq_1 List.get.eq_2 List.get.eq_def List.getLast!.match_1)
end Omega
namespace Omega.List
export _root_.List (append_cancel_left append_cancel_right getD getD_nil getElem_append_left getElem_append_right getLast! head! instAntisymmLeOfTrichotomousLt le_antisymm lex_trichotomous mapMono mapMonoM not_lex_antisymm partitionM partitionMap sizeOf_get sizeOf_lt_of_mem tacticSizeOf_list_dec tail! tail!_cons)
end Omega.List
