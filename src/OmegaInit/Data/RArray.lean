module
public import Init.Data.RArray
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.RArray.branch.elim Lean.RArray.branch.inj Lean.RArray.branch.noConfusion Lean.RArray.branch.sizeOf_spec Lean.RArray.brecOn.eq Lean.RArray.brecOn.go Lean.RArray.getImpl.eq_1 Lean.RArray.getImpl.eq_def Lean.RArray.getImpl.match_1 Lean.RArray.leaf.elim Lean.RArray.leaf.inj Lean.RArray.leaf.noConfusion Lean.RArray.leaf.sizeOf_spec)
end Omega
namespace Omega.Lean
export _root_.Lean (RArray)
end Omega.Lean
namespace Omega.Lean.RArray
export _root_.Lean.RArray (below branch brecOn casesOn ctorElim ctorElimType ctorIdx get getImpl get_eq_getImpl leaf noConfusion noConfusionType rec recOn size)
end Omega.Lean.RArray
