module
public import Init.Data.Nat.Internal.Linear
public import OmegaInit.Data.RArray

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.Internal.Linear.Expr.add.elim Nat.Internal.Linear.Expr.add.inj Nat.Internal.Linear.Expr.add.noConfusion Nat.Internal.Linear.Expr.add.sizeOf_spec Nat.Internal.Linear.Expr.brecOn.eq Nat.Internal.Linear.Expr.brecOn.go Nat.Internal.Linear.Expr.denote.match_1 Nat.Internal.Linear.Expr.mulL.elim Nat.Internal.Linear.Expr.mulL.inj Nat.Internal.Linear.Expr.mulL.noConfusion Nat.Internal.Linear.Expr.mulL.sizeOf_spec Nat.Internal.Linear.Expr.mulR.elim Nat.Internal.Linear.Expr.mulR.inj Nat.Internal.Linear.Expr.mulR.noConfusion Nat.Internal.Linear.Expr.mulR.sizeOf_spec Nat.Internal.Linear.Expr.num.elim Nat.Internal.Linear.Expr.num.inj Nat.Internal.Linear.Expr.num.noConfusion Nat.Internal.Linear.Expr.num.sizeOf_spec Nat.Internal.Linear.Expr.toNormPoly.eq_1 Nat.Internal.Linear.Expr.toPoly.eq_1 Nat.Internal.Linear.Expr.toPoly.go Nat.Internal.Linear.Expr.toPoly.go.eq_1 Nat.Internal.Linear.Expr.toPoly.go.eq_2 Nat.Internal.Linear.Expr.toPoly.go.eq_3 Nat.Internal.Linear.Expr.toPoly.go.eq_4 Nat.Internal.Linear.Expr.toPoly.go.eq_5 Nat.Internal.Linear.Expr.toPoly.go.match_1 Nat.Internal.Linear.Expr.var.elim Nat.Internal.Linear.Expr.var.inj Nat.Internal.Linear.Expr.var.noConfusion Nat.Internal.Linear.Expr.var.sizeOf_spec Nat.Internal.Linear.ExprCnstr.mk.inj Nat.Internal.Linear.ExprCnstr.mk.noConfusion Nat.Internal.Linear.ExprCnstr.mk.sizeOf_spec Nat.Internal.Linear.ExprCnstr.toNormPoly.eq_1 Nat.Internal.Linear.ExprCnstr.toPoly.eq_1 Nat.Internal.Linear.Poly.cancel Nat.Internal.Linear.Poly.cancelAux Nat.Internal.Linear.Poly.cancelAux.eq_1 Nat.Internal.Linear.Poly.cancelAux.eq_2 Nat.Internal.Linear.Poly.cancelAux.eq_4 Nat.Internal.Linear.Poly.cancelAux.match_1 Nat.Internal.Linear.Poly.cancelAux.match_3 Nat.Internal.Linear.Poly.denote Nat.Internal.Linear.Poly.denote.match_1 Nat.Internal.Linear.Poly.denote_cons Nat.Internal.Linear.Poly.denote_eq Nat.Internal.Linear.Poly.denote_eq.eq_1 Nat.Internal.Linear.Poly.denote_le Nat.Internal.Linear.Poly.denote_le.eq_1 Nat.Internal.Linear.Poly.insert Nat.Internal.Linear.Poly.insert.eq_1 Nat.Internal.Linear.Poly.insert.eq_2 Nat.Internal.Linear.Poly.isNonZero Nat.Internal.Linear.Poly.isNonZero.eq_1 Nat.Internal.Linear.Poly.isNonZero.eq_2 Nat.Internal.Linear.Poly.isNum? Nat.Internal.Linear.Poly.isNum?.match_1 Nat.Internal.Linear.Poly.isZero Nat.Internal.Linear.Poly.isZero.eq_1 Nat.Internal.Linear.Poly.isZero.eq_2 Nat.Internal.Linear.Poly.isZero.match_1 Nat.Internal.Linear.Poly.norm Nat.Internal.Linear.Poly.norm.eq_1 Nat.Internal.Linear.Poly.norm.go Nat.Internal.Linear.Poly.norm.go.eq_1 Nat.Internal.Linear.Poly.norm.go.eq_2 Nat.Internal.Linear.Poly.of_isZero Nat.Internal.Linear.Poly.toExpr Nat.Internal.Linear.Poly.toExpr.go Nat.Internal.Linear.PolyCnstr.isUnsat.eq_1 Nat.Internal.Linear.PolyCnstr.isValid.eq_1 Nat.Internal.Linear.PolyCnstr.mk.inj Nat.Internal.Linear.PolyCnstr.mk.noConfusion Nat.Internal.Linear.PolyCnstr.mk.sizeOf_spec Nat.Internal.Linear.PolyCnstr.norm.match_1 Nat.Internal.Linear.Var.denote Nat.Internal.Linear.instBEqExpr.beq Nat.Internal.Linear.instBEqExpr.beq.match_1 Nat.Internal.Linear.instBEqPolyCnstr.beq Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_1 Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_2 Nat.Internal.Linear.instBEqPolyCnstr.beq.eq_def Nat.Internal.Linear.instBEqPolyCnstr.beq.match_1 Nat.Internal.Linear.instInhabitedExpr.default)
end Omega
namespace Omega.Nat.Internal
export _root_.Nat.Internal (elimOffset)
end Omega.Nat.Internal
namespace Omega.Nat.Internal.Linear
export _root_.Nat.Internal.Linear (Context Expr ExprCnstr Poly PolyCnstr Var fixedVar hugeFuel instBEqExpr instBEqPolyCnstr instInhabitedExpr monomialToExpr)
end Omega.Nat.Internal.Linear
namespace Omega.Nat.Internal.Linear.Expr
export _root_.Nat.Internal.Linear.Expr (add below brecOn casesOn ctorElim ctorElimType ctorIdx denote inc mulL mulR noConfusion noConfusionType num rec recOn toNormPoly toPoly var)
end Omega.Nat.Internal.Linear.Expr
namespace Omega.Nat.Internal.Linear.ExprCnstr
export _root_.Nat.Internal.Linear.ExprCnstr (casesOn ctorIdx denote eq lhs mk noConfusion noConfusionType rec recOn rhs toNormPoly toPoly toPoly_norm_eq)
end Omega.Nat.Internal.Linear.ExprCnstr
namespace Omega.Nat.Internal.Linear.PolyCnstr
export _root_.Nat.Internal.Linear.PolyCnstr (casesOn ctorIdx denote eq isUnsat isValid lhs mk noConfusion noConfusionType norm rec recOn rhs toExpr)
end Omega.Nat.Internal.Linear.PolyCnstr
