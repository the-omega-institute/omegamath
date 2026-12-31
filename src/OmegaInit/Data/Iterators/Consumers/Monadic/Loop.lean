module
public import Init.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Control.Basic
public import OmegaInit.Data.Iterators.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Total
public import OmegaInit.Data.Iterators.Internal.LawfulMonadLiftFunction
public import OmegaInit.WFExtrinsicFix

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IteratorLoop.WellFounded.eq_1 Std.IteratorLoop.WithWF.mk.inj Std.IteratorLoop.WithWF.mk.noConfusion Std.IteratorLoop.wellFounded_of_productive.match_1)
end Omega
namespace Omega.Std
export _root_.Std (IteratorLoop LawfulIteratorLoop instForInTotalOfIteratorLoopOfMonadLiftTOfMonadOfFinite instLawfulIteratorLoopDefaultImplementation)
end Omega.Std
namespace Omega.Std.IterM
export _root_.Std.IterM (all allM any anyM drain find? findM? findSome? findSomeM? first? fold foldM instForIn' instForInOfIteratorLoop instForMOfIteratorLoop isEmpty length)
end Omega.Std.IterM
namespace Omega.Std.IterM.DefaultConsumers
export _root_.Std.IterM.DefaultConsumers (forIn'.match_1 forIn'.match_3 forIn'.wf forIn'.wf.eq_def)
end Omega.Std.IterM.DefaultConsumers
namespace Omega.Std.IterM.Total
export _root_.Std.IterM.Total (instForIn')
end Omega.Std.IterM.Total
namespace Omega.Std.IteratorLoop
export _root_.Std.IteratorLoop (WellFounded WithWF casesOn finiteForIn' forIn mk rec recOn rel wellFounded_of_finite wellFounded_of_productive)
end Omega.Std.IteratorLoop
namespace Omega.Std.IteratorLoop.WithWF
export _root_.Std.IteratorLoop.WithWF (acc casesOn instWellFoundedRelation it mk noConfusion noConfusionType rec recOn)
end Omega.Std.IteratorLoop.WithWF
namespace Omega.Std.LawfulIteratorLoop
export _root_.Std.LawfulIteratorLoop (casesOn lawful mk rec recOn)
end Omega.Std.LawfulIteratorLoop
