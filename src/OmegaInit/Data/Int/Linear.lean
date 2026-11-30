module
public import Init.Data.Int.Linear
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.RArray

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Int.Internal.Linear.Expr.add.elim Int.Internal.Linear.Expr.add.inj Int.Internal.Linear.Expr.add.noConfusion Int.Internal.Linear.Expr.brecOn.go Int.Internal.Linear.Expr.denote.match_1 Int.Internal.Linear.Expr.mulL.elim Int.Internal.Linear.Expr.mulL.inj Int.Internal.Linear.Expr.mulL.noConfusion Int.Internal.Linear.Expr.mulR.elim Int.Internal.Linear.Expr.mulR.inj Int.Internal.Linear.Expr.mulR.noConfusion Int.Internal.Linear.Expr.neg.elim Int.Internal.Linear.Expr.neg.inj Int.Internal.Linear.Expr.neg.noConfusion Int.Internal.Linear.Expr.num.elim Int.Internal.Linear.Expr.num.inj Int.Internal.Linear.Expr.num.noConfusion Int.Internal.Linear.Expr.sub.elim Int.Internal.Linear.Expr.sub.inj Int.Internal.Linear.Expr.sub.noConfusion Int.Internal.Linear.Expr.toPoly'.go Int.Internal.Linear.Expr.toPoly'.go.induct Int.Internal.Linear.Expr.toPoly'.go.match_1 Int.Internal.Linear.Expr.var.elim Int.Internal.Linear.Expr.var.inj Int.Internal.Linear.Expr.var.noConfusion Int.Internal.Linear.Poly.add.elim Int.Internal.Linear.Poly.add.inj Int.Internal.Linear.Poly.add.noConfusion Int.Internal.Linear.Poly.brecOn.eq Int.Internal.Linear.Poly.brecOn.go Int.Internal.Linear.Poly.coeff.match_1 Int.Internal.Linear.Poly.combine'.match_1 Int.Internal.Linear.Poly.combine'.match_3 Int.Internal.Linear.Poly.denote'.go Int.Internal.Linear.Poly.denote.match_1 Int.Internal.Linear.Poly.denote.match_1.congr_eq_1 Int.Internal.Linear.Poly.denote.match_1.congr_eq_2 Int.Internal.Linear.Poly.insert.eq_def Int.Internal.Linear.Poly.insert.induct_unfolding Int.Internal.Linear.Poly.isUnsatEq.match_1 Int.Internal.Linear.Poly.num.elim Int.Internal.Linear.Poly.num.inj Int.Internal.Linear.Poly.num.noConfusion Int.Internal.Linear.Var.denote Int.gcd.eq_1)
end Omega
namespace Omega.Int.Internal.Linear
export _root_.Int.Internal.Linear (Context Expr Poly Var cdiv cmod hugeFuel neg_fold norm_eq_cert norm_eq_var_cert norm_eq_var_const_cert norm_le_coeff_tight_cert sub_fold unsatEqDivCoeffCert)
end Omega.Int.Internal.Linear
namespace Omega.Int.Internal.Linear.Expr
export _root_.Int.Internal.Linear.Expr (add below brecOn casesOn ctorElim ctorElimType ctorIdx denote denote_norm denote_toPoly'_go mulL mulR neg noConfusion noConfusionType norm num rec recOn sub toPoly' var)
end Omega.Int.Internal.Linear.Expr
namespace Omega.Int.Internal.Linear.Poly
export _root_.Int.Internal.Linear.Poly (add addConst addConst_k append below beq' brecOn casesOn coeff coeff_k combine combine' ctorElim ctorElimType ctorIdx denote denote' denote'_eq_denote denote'_go_eq_denote denote_addConst denote_append denote_insert denote_norm div divAll divCoeffs getConst insert isUnsatDiseq_k isUnsatEq isUnsatEq_k isUnsatLe isValidEq isValidLe mul mul' mul_k mul_k_eq_mul noConfusion noConfusionType norm num rec recOn)
end Omega.Int.Internal.Linear.Poly
