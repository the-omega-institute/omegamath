module
public import Init.Control.Do
public import OmegaInit.Control.Except
public import OmegaInit.Control.Option

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Break.runK.match_1 BreakT BreakT.break ContinueT ContinueT.continue EarlyReturnT EarlyReturnT.return)
end Omega
namespace Omega.Break
export _root_.Break (runK)
end Omega.Break
namespace Omega.Continue
export _root_.Continue (runK)
end Omega.Continue
namespace Omega.EarlyReturn
export _root_.EarlyReturn (runK)
end Omega.EarlyReturn
