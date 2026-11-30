module
public import Init.Data.List.BasicAux
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.get.eq_2 List.get.eq_def List.getLast!.match_1)
end Omega
namespace Omega.List
export _root_.List (append_cancel_left append_cancel_right getD getElem_append_left getElem_append_right getLast! head! lex_trichotomous sizeOf_get sizeOf_lt_of_mem tail! tail!_cons)
end Omega.List
