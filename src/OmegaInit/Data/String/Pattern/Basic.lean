module
public import Init.Data.String.Pattern.Basic
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.String.Basic
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.String.FindPos

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Nat.lt_wfRel.eq_1 String.Slice.Pattern.BackwardPattern.mk.noConfusion String.Slice.Pattern.BackwardPattern.skipSuffixOfNonempty?.congr_simp String.Slice.Pattern.ForwardPattern.mk.noConfusion String.Slice.Pattern.ForwardPattern.skipPrefixOfNonempty?.congr_simp String.Slice.Pattern.SearchStep.cast.congr_simp String.Slice.Pattern.SearchStep.matched.elim String.Slice.Pattern.SearchStep.matched.inj String.Slice.Pattern.SearchStep.matched.noConfusion String.Slice.Pattern.SearchStep.matched.sizeOf_spec String.Slice.Pattern.SearchStep.rejected.elim String.Slice.Pattern.SearchStep.rejected.inj String.Slice.Pattern.SearchStep.rejected.noConfusion String.Slice.Pattern.SearchStep.rejected.sizeOf_spec String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern.match_1 String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.instIteratorIdSearchStepOfBackwardPattern.match_3 String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.mk.inj String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.mk.noConfusion String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher.mk.sizeOf_spec String.Slice.Pattern.ToBackwardSearcher.instInhabitedDefaultBackwardSearcher.default String.Slice.Pattern.ToBackwardSearcher.mk.noConfusion String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern.match_1 String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.instIteratorIdSearchStepOfForwardPattern.match_3 String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.mk.inj String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.mk.noConfusion String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher.mk.sizeOf_spec String.Slice.Pattern.ToForwardSearcher.instInhabitedDefaultForwardSearcher.default String.Slice.Pattern.ToForwardSearcher.mk.noConfusion String.Slice.Pattern.instBEqSearchStep.beq String.Slice.Pattern.instInhabitedSearchStep.default)
end Omega
namespace Omega.String.Slice.Pattern
export _root_.String.Slice.Pattern (BackwardPattern ForwardPattern LawfulBackwardPattern LawfulForwardPattern SearchStep StrictBackwardPattern StrictForwardPattern ToBackwardSearcher ToForwardSearcher instBEqSearchStep instInhabitedSearchStep)
end Omega.String.Slice.Pattern
namespace Omega.String.Slice.Pattern.BackwardPattern
export _root_.String.Slice.Pattern.BackwardPattern (casesOn ctorIdx endsWith mk noConfusion noConfusionType rec recOn skipSuffix? skipSuffixOfNonempty?)
end Omega.String.Slice.Pattern.BackwardPattern
namespace Omega.String.Slice.Pattern.ForwardPattern
export _root_.String.Slice.Pattern.ForwardPattern (casesOn ctorIdx dropPrefix? mk noConfusion noConfusionType rec recOn skipPrefix? skipPrefixOfNonempty? startsWith)
end Omega.String.Slice.Pattern.ForwardPattern
namespace Omega.String.Slice.Pattern.Internal
export _root_.String.Slice.Pattern.Internal (memcmpSlice memcmpStr)
end Omega.String.Slice.Pattern.Internal
namespace Omega.String.Slice.Pattern.LawfulBackwardPattern
export _root_.String.Slice.Pattern.LawfulBackwardPattern (casesOn endsWith_eq mk rec recOn skipSuffixOfNonempty?_eq)
end Omega.String.Slice.Pattern.LawfulBackwardPattern
namespace Omega.String.Slice.Pattern.LawfulForwardPattern
export _root_.String.Slice.Pattern.LawfulForwardPattern (casesOn mk rec recOn skipPrefixOfNonempty?_eq startsWith_eq)
end Omega.String.Slice.Pattern.LawfulForwardPattern
namespace Omega.String.Slice.Pattern.SearchStep
export _root_.String.Slice.Pattern.SearchStep (casesOn cast cast_cast cast_matched cast_rejected cast_rfl ctorElim ctorElimType ctorIdx endPos endPos_cast endPos_matched endPos_ofSliceFrom endPos_rejected matched noConfusion noConfusionType ofSliceFrom rec recOn rejected startPos startPos_cast startPos_matched startPos_ofSliceFrom startPos_rejected)
end Omega.String.Slice.Pattern.SearchStep
namespace Omega.String.Slice.Pattern.StrictBackwardPattern
export _root_.String.Slice.Pattern.StrictBackwardPattern (casesOn mk ne_endPos rec recOn)
end Omega.String.Slice.Pattern.StrictBackwardPattern
namespace Omega.String.Slice.Pattern.StrictForwardPattern
export _root_.String.Slice.Pattern.StrictForwardPattern (casesOn mk ne_startPos rec recOn)
end Omega.String.Slice.Pattern.StrictForwardPattern
namespace Omega.String.Slice.Pattern.ToBackwardSearcher
export _root_.String.Slice.Pattern.ToBackwardSearcher (DefaultBackwardSearcher casesOn ctorIdx defaultImplementation instInhabitedDefaultBackwardSearcher mk noConfusion noConfusionType rec recOn toSearcher)
end Omega.String.Slice.Pattern.ToBackwardSearcher
namespace Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher
export _root_.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher (casesOn ctorIdx currPos instFiniteIdSearchStepOfStrictBackwardPattern instIteratorIdSearchStepOfBackwardPattern iter mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher
namespace Omega.String.Slice.Pattern.ToForwardSearcher
export _root_.String.Slice.Pattern.ToForwardSearcher (DefaultForwardSearcher casesOn ctorIdx defaultImplementation instInhabitedDefaultForwardSearcher mk noConfusion noConfusionType rec recOn toSearcher)
end Omega.String.Slice.Pattern.ToForwardSearcher
namespace Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher
export _root_.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher (casesOn ctorIdx currPos instFiniteIdSearchStepOfStrictForwardPattern instIteratorIdSearchStepOfForwardPattern iter mk noConfusion noConfusionType rec recOn)
end Omega.String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher
