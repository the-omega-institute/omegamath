module
public import Init.Data.Option.Basic
public import OmegaInit.Control.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Option.SomeLtNone.le.match_1 Option.SomeLtNone.lt.match_1 Option.bind.match_1 Option.elim.match_1 Option.filterM.match_1 Option.get.congr_simp Option.get.match_1 Option.instBEq.beq Option.instBEq.beq.match_1 Option.instDecidableEq.match_1 Option.instDecidableEq.match_3 Option.instDecidableRelLt.match_1 Option.isEqSome.match_1 Option.isSome.match_1 Option.le.match_1 Option.lt.match_1 Option.merge.match_1 Option.min.match_1 Option.or.match_1 Option.orElse.match_1 Option.sequence.match_1 instAlternativeOption instFunctorOption instLEOption instLTOption instMonadExceptOfUnitOption instMonadOption liftOption)
end Omega
namespace Omega.Option
export _root_.Option (Rel all all_none all_some any any_none any_some bind bindM bind_none bind_some decidableEqNone decidableNoneEq elim elimM filter filterM get getDM getDM_none getDM_some getD_none getD_some getM getM_none getM_some get_some guard instBEq instDecidableEq instDecidableRelLe instDecidableRelLt instLawfulBEq instMax instMin instOrElse instReflBEq isEqSome isNone isNone_none isNone_some isSome isSome_none isSome_some join join_none join_some le lt mapA mapA_eq_mapM mapM mapM_none mapM_some map_none map_some max max_none_left max_none_right max_some_some merge min min_none_left min_none_right min_some_some or orElse orElse_none orElse_some sequence sequence_none sequence_some some_get toArray toList tryCatch)
end Omega.Option
namespace Omega.Option.Rel
export _root_.Option.Rel (casesOn none rec recOn some)
end Omega.Option.Rel
namespace Omega.Option.SomeLtNone
export _root_.Option.SomeLtNone (le lt)
end Omega.Option.SomeLtNone
