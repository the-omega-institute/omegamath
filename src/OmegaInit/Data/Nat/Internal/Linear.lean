module
public import Init.Data.Nat.Internal.Linear
public import OmegaInit.Data.RArray

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.Internal.Linear.Expr.add.elim Nat.Internal.Linear.Expr.brecOn.go Nat.Internal.Linear.Expr.denote.match_1 Nat.Internal.Linear.Expr.mulL.elim Nat.Internal.Linear.Expr.mulR.elim Nat.Internal.Linear.Expr.num.elim Nat.Internal.Linear.Expr.var.elim Nat.Internal.Linear.Poly.denote Nat.Internal.Linear.Poly.denote.match_1 Nat.Internal.Linear.Poly.denote_cons Nat.Internal.Linear.Poly.denote_eq Nat.Internal.Linear.Poly.denote_le Nat.Internal.Linear.Poly.isNonZero Nat.Internal.Linear.Poly.isNonZero.eq_1 Nat.Internal.Linear.Poly.isNonZero.eq_2 Nat.Internal.Linear.Poly.isZero Nat.Internal.Linear.Poly.isZero.eq_1 Nat.Internal.Linear.Poly.isZero.eq_2 Nat.Internal.Linear.Poly.isZero.match_1 Nat.Internal.Linear.Poly.of_isZero Nat.Internal.Linear.PolyCnstr.isUnsat.eq_1 Nat.Internal.Linear.PolyCnstr.isValid.eq_1 Nat.Internal.Linear.Var.denote)
end Omega
namespace Omega.Nat.Internal
export _root_.Nat.Internal (elimOffset)
end Omega.Nat.Internal
namespace Omega.Nat.Internal.Linear
export _root_.Nat.Internal.Linear (Context Expr ExprCnstr Poly PolyCnstr Var fixedVar hugeFuel)
end Omega.Nat.Internal.Linear
namespace Omega.Nat.Internal.Linear.Expr
export _root_.Nat.Internal.Linear.Expr (add below brecOn casesOn ctorElim ctorElimType ctorIdx denote inc mulL mulR num rec recOn var)
end Omega.Nat.Internal.Linear.Expr
namespace Omega.Nat.Internal.Linear.ExprCnstr
export _root_.Nat.Internal.Linear.ExprCnstr (casesOn denote eq lhs mk rec recOn rhs)
end Omega.Nat.Internal.Linear.ExprCnstr
namespace Omega.Nat.Internal.Linear.PolyCnstr
export _root_.Nat.Internal.Linear.PolyCnstr (casesOn denote eq isUnsat isValid lhs mk rec recOn rhs)
end Omega.Nat.Internal.Linear.PolyCnstr
