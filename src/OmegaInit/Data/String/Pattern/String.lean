module
public import Init.Data.String.Pattern.String
public import OmegaInit.Data.String.FindPos
public import OmegaInit.Data.String.Pattern.Basic
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (String.Slice.Pattern.ForwardSliceSearcher.atEnd.elim String.Slice.Pattern.ForwardSliceSearcher.emptyAt.elim String.Slice.Pattern.ForwardSliceSearcher.emptyAt.inj String.Slice.Pattern.ForwardSliceSearcher.emptyAt.noConfusion String.Slice.Pattern.ForwardSliceSearcher.emptyBefore.elim String.Slice.Pattern.ForwardSliceSearcher.emptyBefore.inj String.Slice.Pattern.ForwardSliceSearcher.emptyBefore.noConfusion String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep.match_1 String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep.match_3 String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep.match_5 String.Slice.Pattern.ForwardSliceSearcher.proper.congr_simp String.Slice.Pattern.ForwardSliceSearcher.proper.elim String.Slice.Pattern.ForwardSliceSearcher.proper.inj String.Slice.Pattern.ForwardSliceSearcher.proper.noConfusion)
end Omega
namespace Omega.String.Slice.Pattern
export _root_.String.Slice.Pattern (ForwardSliceSearcher)
end Omega.String.Slice.Pattern
namespace Omega.String.Slice.Pattern.BackwardSliceSearcher
export _root_.String.Slice.Pattern.BackwardSliceSearcher (endsWith instBackwardPattern instBackwardPattern_1 skipSuffix?)
end Omega.String.Slice.Pattern.BackwardSliceSearcher
namespace Omega.String.Slice.Pattern.ForwardSliceSearcher
export _root_.String.Slice.Pattern.ForwardSliceSearcher (atEnd buildTable casesOn ctorElim ctorElimType ctorIdx emptyAt emptyBefore getElem_buildTable_le instFiniteIdSearchStep instForwardPattern instForwardPattern_1 instIteratorIdSearchStep instIteratorLoopIdSearchStep instToForwardSearcher instToForwardSearcher_1 iter noConfusion noConfusionType proper rec recOn skipPrefix? startsWith)
end Omega.String.Slice.Pattern.ForwardSliceSearcher
