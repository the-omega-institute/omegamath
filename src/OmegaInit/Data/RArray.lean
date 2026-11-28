module
public import Init.Data.RArray
public import OmegaInit.GetElem

public section
namespace Omega.Lean
export _root_.Lean (
  RArray)
end Omega.Lean
namespace Omega.Lean.RArray
export _root_.Lean.RArray (
  below branch brecOn casesOn ctorElim ctorElimType ctorIdx get getImpl get_eq_getImpl leaf
  noConfusion noConfusionType rec recOn size)
end Omega.Lean.RArray
namespace Omega.Lean.RArray.branch
export _root_.Lean.RArray.branch (
  elim inj noConfusion)
end Omega.Lean.RArray.branch
namespace Omega.Lean.RArray.brecOn
export _root_.Lean.RArray.brecOn (
  go)
end Omega.Lean.RArray.brecOn
namespace Omega.Lean.RArray.getImpl
export _root_.Lean.RArray.getImpl (
  eq_1 match_1)
end Omega.Lean.RArray.getImpl
namespace Omega.Lean.RArray.leaf
export _root_.Lean.RArray.leaf (
  elim inj noConfusion)
end Omega.Lean.RArray.leaf
