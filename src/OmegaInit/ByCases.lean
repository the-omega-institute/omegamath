module
public import Init.ByCases
public import OmegaInit.SimpLemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (apply_dite apply_ite dif_eq_if dite_eq_ite if_false if_true ite.congr_simp ite_id «tacticBy_cases_:_»)
end Omega
