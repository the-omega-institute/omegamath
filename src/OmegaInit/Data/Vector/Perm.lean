module
public import Init.Data.Vector.Perm
public import OmegaInit.Data.Array.Perm
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.swap.eq_1)
end Omega
namespace Omega.Vector
export _root_.Vector (Perm instTransPerm perm_comm perm_iff_toArray_perm perm_iff_toList_perm perm_mk perm_toArray_iff swap_perm toArray_perm_iff «term_~_»)
end Omega.Vector
namespace Omega.Vector.Perm
export _root_.Vector.Perm (append casesOn extract mem_iff of_eq of_toArray_perm of_toList_perm push push_comm rec recOn refl rfl symm toArray toList trans)
end Omega.Vector.Perm

namespace Omega.Vector
attribute [scoped term_parser] _root_.Vector.«term_~_»
attribute [scoped macro Vector.«term_~_»] _root_.Vector.«_aux_Init_Data_Vector_Perm___macroRules_Vector_term_~__1»
attribute [scoped app_unexpander _root_.Vector.Perm] _root_.Vector._aux_Init_Data_Vector_Perm___unexpand_Vector_Perm_1
end Omega.Vector
