module
public import Init.Data.AC
public import OmegaInit.GetElem
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Data.AC.Context.mk.inj Lean.Data.AC.Context.mk.noConfusion Lean.Data.AC.Context.mk.sizeOf_spec Lean.Data.AC.ContextInformation.mk.noConfusion Lean.Data.AC.EvalInformation.mk.noConfusion Lean.Data.AC.Expr.brecOn.eq Lean.Data.AC.Expr.brecOn.go Lean.Data.AC.Expr.op.elim Lean.Data.AC.Expr.op.inj Lean.Data.AC.Expr.op.noConfusion Lean.Data.AC.Expr.op.sizeOf_spec Lean.Data.AC.Expr.toList.eq_1 Lean.Data.AC.Expr.toList.eq_2 Lean.Data.AC.Expr.toList.eq_def Lean.Data.AC.Expr.var.elim Lean.Data.AC.Expr.var.inj Lean.Data.AC.Expr.var.noConfusion Lean.Data.AC.Expr.var.sizeOf_spec Lean.Data.AC.Variable.mk.inj Lean.Data.AC.Variable.mk.noConfusion Lean.Data.AC.Variable.mk.sizeOf_spec Lean.Data.AC.eval.eq_1 Lean.Data.AC.eval.eq_2 Lean.Data.AC.eval.eq_def Lean.Data.AC.eval.match_1 Lean.Data.AC.evalList.eq_1 Lean.Data.AC.evalList.eq_2 Lean.Data.AC.evalList.eq_3 Lean.Data.AC.evalList.eq_def Lean.Data.AC.evalList.match_1 Lean.Data.AC.insert.eq_1 Lean.Data.AC.insert.eq_2 Lean.Data.AC.insert.eq_def Lean.Data.AC.insert.match_1 Lean.Data.AC.instBEqExpr.beq Lean.Data.AC.instBEqExpr.beq.match_1 Lean.Data.AC.instInhabitedExpr.default Lean.Data.AC.instReprExpr.repr Lean.Data.AC.mergeIdem.eq_1 Lean.Data.AC.mergeIdem.eq_2 Lean.Data.AC.mergeIdem.loop Lean.Data.AC.mergeIdem.loop.eq_1 Lean.Data.AC.mergeIdem.loop.eq_2 Lean.Data.AC.mergeIdem.loop.eq_def Lean.Data.AC.mergeIdem.loop.match_1 Lean.Data.AC.norm.eq_1 Lean.Data.AC.removeNeutrals.eq_1 Lean.Data.AC.removeNeutrals.eq_2 Lean.Data.AC.removeNeutrals.loop Lean.Data.AC.removeNeutrals.loop.eq_1 Lean.Data.AC.removeNeutrals.loop.eq_2 Lean.Data.AC.removeNeutrals.loop.eq_def Lean.Data.AC.removeNeutrals.loop.match_1 Lean.Data.AC.removeNeutrals.loop.match_3 Lean.Data.AC.removeNeutrals.match_1 Lean.Data.AC.sort.eq_1 Lean.Data.AC.sort.loop Lean.Data.AC.sort.loop.eq_1 Lean.Data.AC.sort.loop.eq_2 Lean.Data.AC.sort.loop.eq_def Lean.Data.AC.sort.loop.match_1 Option.isSome.eq_1 Option.isSome.eq_2)
end Omega
namespace Omega.Lean.Data.AC
export _root_.Lean.Data.AC (Context ContextInformation EvalInformation Expr Variable eval evalList insert insert_nonEmpty instBEqExpr instContextInformationContext instEvalInformationContext instInhabitedExpr instReprExpr mergeIdem norm removeNeutrals sort)
end Omega.Lean.Data.AC
namespace Omega.Lean.Data.AC.Context
export _root_.Lean.Data.AC.Context (arbitrary assoc casesOn comm ctorIdx eq_of_norm evalList_append evalList_insert evalList_mergeIdem evalList_removeNeutrals evalList_sort evalList_sort_congr evalList_sort_cons evalList_sort_loop_swap eval_norm eval_toList idem mergeIdem_head mergeIdem_head2 mergeIdem_nonEmpty mk noConfusion noConfusionType op rec recOn sort_loop_nonEmpty toList_nonEmpty unwrap_isNeutral var vars)
end Omega.Lean.Data.AC.Context
namespace Omega.Lean.Data.AC.ContextInformation
export _root_.Lean.Data.AC.ContextInformation (casesOn ctorIdx isComm isIdem isNeutral mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Data.AC.ContextInformation
namespace Omega.Lean.Data.AC.EvalInformation
export _root_.Lean.Data.AC.EvalInformation (arbitrary casesOn ctorIdx evalOp evalVar mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Data.AC.EvalInformation
namespace Omega.Lean.Data.AC.Expr
export _root_.Lean.Data.AC.Expr (below brecOn casesOn ctorElim ctorElimType ctorIdx noConfusion noConfusionType op rec recOn toList var)
end Omega.Lean.Data.AC.Expr
namespace Omega.Lean.Data.AC.List
export _root_.Lean.Data.AC.List (two_step_induction)
end Omega.Lean.Data.AC.List
namespace Omega.Lean.Data.AC.Variable
export _root_.Lean.Data.AC.Variable (casesOn ctorIdx mk neutral noConfusion noConfusionType rec recOn value)
end Omega.Lean.Data.AC.Variable
