module
public import Init.Data.Iterators.Combinators.Monadic.Append
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.Types.Append.fst.elim Std.Iterators.Types.Append.fst.inj Std.Iterators.Types.Append.fst.noConfusion Std.Iterators.Types.Append.fst.sizeOf_spec Std.Iterators.Types.Append.instIterator.match_1 Std.Iterators.Types.Append.instIterator.match_3 Std.Iterators.Types.Append.snd.elim Std.Iterators.Types.Append.snd.inj Std.Iterators.Types.Append.snd.noConfusion Std.Iterators.Types.Append.snd.sizeOf_spec)
end Omega
namespace Omega.Std.IterM
export _root_.Std.IterM (append)
end Omega.Std.IterM
namespace Omega.Std.IterM.Intermediate
export _root_.Std.IterM.Intermediate (appendSnd)
end Omega.Std.IterM.Intermediate
namespace Omega.Std.Iterators.Types
export _root_.Std.Iterators.Types (Append)
end Omega.Std.Iterators.Types
namespace Omega.Std.Iterators.Types.Append
export _root_.Std.Iterators.Types.Append (PlausibleStep ProductiveRel Rel casesOn ctorElim ctorElimType ctorIdx fst instFinite instFinitenessRelation instIterator instProductive noConfusion noConfusionType productiveRel_fstDone productiveRel_of_fst productiveRel_of_snd rec recOn rel_fstDone rel_of_fst rel_of_snd snd)
end Omega.Std.Iterators.Types.Append
namespace Omega.Std.Iterators.Types.Append.PlausibleStep
export _root_.Std.Iterators.Types.Append.PlausibleStep (casesOn fstDone fstSkip fstYield rec recOn sndDone sndSkip sndYield)
end Omega.Std.Iterators.Types.Append.PlausibleStep
