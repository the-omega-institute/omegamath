module
public import Init.Data.Fin.OverflowAware
public import OmegaInit.Data.Fin.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Fin.addNat?.eq_1)
end Omega
namespace Omega.Fin
export _root_.Fin (addNat? addNat?_eq_dif addNat?_eq_dite addNat?_eq_none_iff addNat?_eq_some addNat?_eq_some_iff addNat?_zero)
end Omega.Fin
