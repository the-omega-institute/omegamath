module
public import Init.Data.Nat.Internal.SOM
public import OmegaInit.Data.Nat.Internal.Linear

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.Internal.SOM.Expr.add.elim Nat.Internal.SOM.Expr.add.inj Nat.Internal.SOM.Expr.add.noConfusion Nat.Internal.SOM.Expr.add.sizeOf_spec Nat.Internal.SOM.Expr.brecOn.eq Nat.Internal.SOM.Expr.brecOn.go Nat.Internal.SOM.Expr.denote.match_1 Nat.Internal.SOM.Expr.mul.elim Nat.Internal.SOM.Expr.mul.inj Nat.Internal.SOM.Expr.mul.noConfusion Nat.Internal.SOM.Expr.mul.sizeOf_spec Nat.Internal.SOM.Expr.num.elim Nat.Internal.SOM.Expr.num.inj Nat.Internal.SOM.Expr.num.noConfusion Nat.Internal.SOM.Expr.num.sizeOf_spec Nat.Internal.SOM.Expr.var.elim Nat.Internal.SOM.Expr.var.inj Nat.Internal.SOM.Expr.var.noConfusion Nat.Internal.SOM.Expr.var.sizeOf_spec Nat.Internal.SOM.Mon.append_denote Nat.Internal.SOM.Mon.denote Nat.Internal.SOM.Mon.denote.match_1 Nat.Internal.SOM.Mon.mul Nat.Internal.SOM.Mon.mul_denote Nat.Internal.SOM.Poly.add Nat.Internal.SOM.Poly.add_denote Nat.Internal.SOM.Poly.append_denote Nat.Internal.SOM.Poly.denote Nat.Internal.SOM.Poly.denote.match_1 Nat.Internal.SOM.Poly.denote_insertSorted Nat.Internal.SOM.Poly.insertSorted Nat.Internal.SOM.Poly.mul Nat.Internal.SOM.Poly.mulMon Nat.Internal.SOM.Poly.mulMon_denote Nat.Internal.SOM.Poly.mul_denote Nat.Internal.SOM.instInhabitedExpr.default)
end Omega
namespace Omega.Nat.Internal.SOM
export _root_.Nat.Internal.SOM (Expr Mon Poly instInhabitedExpr)
end Omega.Nat.Internal.SOM
namespace Omega.Nat.Internal.SOM.Expr
export _root_.Nat.Internal.SOM.Expr (add below brecOn casesOn ctorElim ctorElimType ctorIdx denote eq_of_toPoly_eq mul noConfusion noConfusionType num rec recOn toPoly toPoly_denote var)
end Omega.Nat.Internal.SOM.Expr
