module
public import Init.Data.Fin.Iterate
public import OmegaInit.Data.Fin.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.hIterateFrom.congr_simp cast.congr_simp)
end Omega
namespace Omega.Fin
export _root_.Fin (hIterate hIterateFrom hIterate_elim hIterate_eq)
end Omega.Fin
