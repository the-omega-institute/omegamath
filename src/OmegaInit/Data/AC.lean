module
public import Init.Data.AC
public import OmegaInit.GetElem

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Data.AC.Expr.brecOn.go Lean.Data.AC.Expr.op.elim Lean.Data.AC.Expr.var.elim Lean.Data.AC.eval.match_1 Lean.Data.AC.evalList.match_1 Lean.Data.AC.insert.match_1 Lean.Data.AC.mergeIdem.loop Lean.Data.AC.mergeIdem.loop.eq_def Lean.Data.AC.mergeIdem.loop.match_1 Lean.Data.AC.removeNeutrals.loop Lean.Data.AC.removeNeutrals.loop.eq_def Lean.Data.AC.removeNeutrals.loop.match_1 Lean.Data.AC.removeNeutrals.loop.match_3 Lean.Data.AC.removeNeutrals.match_1 Lean.Data.AC.sort.loop Lean.Data.AC.sort.loop.match_1)
end Omega
namespace Omega.Lean.Data.AC
export _root_.Lean.Data.AC (Context ContextInformation EvalInformation Expr Variable eval evalList insert insert_nonEmpty instContextInformationContext instEvalInformationContext mergeIdem norm removeNeutrals sort)
end Omega.Lean.Data.AC
namespace Omega.Lean.Data.AC.Context
export _root_.Lean.Data.AC.Context (arbitrary assoc casesOn comm eq_of_norm evalList_append evalList_insert evalList_mergeIdem evalList_removeNeutrals evalList_sort evalList_sort_congr evalList_sort_cons evalList_sort_loop_swap eval_norm eval_toList idem mergeIdem_head mergeIdem_head2 mergeIdem_nonEmpty mk op rec recOn sort_loop_nonEmpty toList_nonEmpty unwrap_isNeutral var vars)
end Omega.Lean.Data.AC.Context
namespace Omega.Lean.Data.AC.ContextInformation
export _root_.Lean.Data.AC.ContextInformation (casesOn isComm isIdem isNeutral mk rec recOn)
end Omega.Lean.Data.AC.ContextInformation
namespace Omega.Lean.Data.AC.EvalInformation
export _root_.Lean.Data.AC.EvalInformation (arbitrary casesOn evalOp evalVar mk rec recOn)
end Omega.Lean.Data.AC.EvalInformation
namespace Omega.Lean.Data.AC.Expr
export _root_.Lean.Data.AC.Expr (below brecOn casesOn ctorElim ctorElimType ctorIdx op rec recOn toList var)
end Omega.Lean.Data.AC.Expr
namespace Omega.Lean.Data.AC.List
export _root_.Lean.Data.AC.List (two_step_induction)
end Omega.Lean.Data.AC.List
namespace Omega.Lean.Data.AC.Variable
export _root_.Lean.Data.AC.Variable (casesOn mk neutral rec recOn value)
end Omega.Lean.Data.AC.Variable
