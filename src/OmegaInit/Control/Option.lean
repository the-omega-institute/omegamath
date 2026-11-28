module
public import Init.Control.Option
public import OmegaInit.Control.MonadAttach
public import OmegaInit.Data.Option.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (OptionT OptionT.bind OptionT.bind.match_1 OptionT.fail OptionT.instAlternative OptionT.instInhabitedOfPure OptionT.instMonad OptionT.instMonadAttach OptionT.instMonadAttach.match_1 OptionT.instMonadExceptOf OptionT.instMonadExceptOfPUnit OptionT.instMonadFunctor OptionT.instMonadLift OptionT.lift OptionT.mk OptionT.orElse OptionT.orElse.match_1 OptionT.pure OptionT.run OptionT.tryCatch instMonadControlOptionTOfMonad instToBoolOption)
end Omega
