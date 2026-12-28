module
public import Init.Data.Array.Perm
public import OmegaInit.Data.Array.Basic
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (Perm instTransPerm perm_comm perm_iff_toList_perm swap_perm «term_~_»)
end Omega.Array
namespace Omega.Array.Perm
export _root_.Array.Perm (append casesOn extract mem_iff of_eq of_toList_perm pairwise pairwise_iff push push_comm rec recOn refl rfl size_eq symm toList trans)
end Omega.Array.Perm
namespace Omega.List
export _root_.List (perm_iff_toArray_perm)
end Omega.List
namespace Omega.List.Perm
export _root_.List.Perm (of_toArray_perm toArray)
end Omega.List.Perm

namespace Omega.Array
attribute [scoped term_parser] _root_.Array.«term_~_»
attribute [scoped macro Array.«term_~_»] _root_.Array.«_aux_Init_Data_Array_Perm___macroRules_Array_term_~__1»
attribute [scoped app_unexpander _root_.Array.Perm] _root_.Array._aux_Init_Data_Array_Perm___unexpand_Array_Perm_1
end Omega.Array
