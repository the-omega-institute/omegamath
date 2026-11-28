module
public import Init.Data.Int.Linear
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.RArray

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.Internal.Linear.Expr.add.elim Int.Internal.Linear.Expr.add.inj Int.Internal.Linear.Expr.add.noConfusion Int.Internal.Linear.Expr.brecOn.go Int.Internal.Linear.Expr.denote.match_1 Int.Internal.Linear.Expr.mulL.elim Int.Internal.Linear.Expr.mulL.inj Int.Internal.Linear.Expr.mulL.noConfusion Int.Internal.Linear.Expr.mulR.elim Int.Internal.Linear.Expr.mulR.inj Int.Internal.Linear.Expr.mulR.noConfusion Int.Internal.Linear.Expr.neg.elim Int.Internal.Linear.Expr.neg.inj Int.Internal.Linear.Expr.neg.noConfusion Int.Internal.Linear.Expr.num.elim Int.Internal.Linear.Expr.num.inj Int.Internal.Linear.Expr.num.noConfusion Int.Internal.Linear.Expr.sub.elim Int.Internal.Linear.Expr.sub.inj Int.Internal.Linear.Expr.sub.noConfusion Int.Internal.Linear.Expr.toPoly'.go Int.Internal.Linear.Expr.toPoly'.go.match_1 Int.Internal.Linear.Expr.var.elim Int.Internal.Linear.Expr.var.inj Int.Internal.Linear.Expr.var.noConfusion Int.Internal.Linear.Poly.add.elim Int.Internal.Linear.Poly.add.inj Int.Internal.Linear.Poly.add.noConfusion Int.Internal.Linear.Poly.brecOn.go Int.Internal.Linear.Poly.coeff.match_1 Int.Internal.Linear.Poly.denote'.go Int.Internal.Linear.Poly.denote.match_1 Int.Internal.Linear.Poly.num.elim Int.Internal.Linear.Poly.num.inj Int.Internal.Linear.Poly.num.noConfusion Int.Internal.Linear.Var.denote)
end Omega
namespace Omega.Int.Internal.Linear
export _root_.Int.Internal.Linear (Context Expr Poly Var hugeFuel neg_fold sub_fold)
end Omega.Int.Internal.Linear
namespace Omega.Int.Internal.Linear.Expr
export _root_.Int.Internal.Linear.Expr (add below brecOn casesOn ctorElim ctorElimType ctorIdx denote mulL mulR neg noConfusion noConfusionType num rec recOn sub toPoly' var)
end Omega.Int.Internal.Linear.Expr
namespace Omega.Int.Internal.Linear.Poly
export _root_.Int.Internal.Linear.Poly (add addConst addConst_k append below beq' brecOn casesOn coeff coeff_k ctorElim ctorElimType ctorIdx denote denote' getConst isUnsatDiseq_k isUnsatEq_k mul mul' mul_k noConfusion noConfusionType num rec recOn)
end Omega.Int.Internal.Linear.Poly
