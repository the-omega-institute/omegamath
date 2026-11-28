module
public import Init.Data.Option.Monadic
public import OmegaInit.Control.Lawful
public import OmegaInit.Data.Option.Instances
public import OmegaInit.Data.Option.Lemmas

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Option
export _root_.Option (
  bindM_join bindM_none bindM_some elimM_bind elimM_pure filterM_none filterM_some forIn'_congr
  forIn'_map forIn'_none forIn'_pure_yield_eq_pelim forIn_map forIn_none forIn_pure_yield_eq_elim
  forM_eq_forM forM_join forM_map forM_none forM_some idRun_forIn'_yield_eq_pelim
  idRun_forIn_yield_eq_elim mapM_guard mapM_join sequence_join throw_eq_none tryCatch_eq_or)
end Omega.Option

namespace Omega
export _root_ (Option.bindM.eq_1 Option.bindM.eq_2)
end Omega
