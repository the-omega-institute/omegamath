module
public import Init.Data.Int.Linear
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.RArray
import OmegaInit.Data.Int.LemmasAux

public section
namespace Omega.Int.Internal.Linear
export _root_.Int.Internal.Linear (
  Context Expr Poly Var hugeFuel neg_fold sub_fold)
end Omega.Int.Internal.Linear
namespace Omega.Int.Internal.Linear.Expr
export _root_.Int.Internal.Linear.Expr (
  add below brecOn casesOn ctorElim ctorElimType ctorIdx denote mulL mulR neg noConfusion
  noConfusionType num rec recOn sub toPoly' var)
end Omega.Int.Internal.Linear.Expr
namespace Omega.Int.Internal.Linear.Expr.add
export _root_.Int.Internal.Linear.Expr.add (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.add
namespace Omega.Int.Internal.Linear.Expr.brecOn
export _root_.Int.Internal.Linear.Expr.brecOn (
  go)
end Omega.Int.Internal.Linear.Expr.brecOn
namespace Omega.Int.Internal.Linear.Expr.denote
export _root_.Int.Internal.Linear.Expr.denote (
  match_1)
end Omega.Int.Internal.Linear.Expr.denote
namespace Omega.Int.Internal.Linear.Expr.mulL
export _root_.Int.Internal.Linear.Expr.mulL (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.mulL
namespace Omega.Int.Internal.Linear.Expr.mulR
export _root_.Int.Internal.Linear.Expr.mulR (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.mulR
namespace Omega.Int.Internal.Linear.Expr.neg
export _root_.Int.Internal.Linear.Expr.neg (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.neg
namespace Omega.Int.Internal.Linear.Expr.num
export _root_.Int.Internal.Linear.Expr.num (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.num
namespace Omega.Int.Internal.Linear.Expr.sub
export _root_.Int.Internal.Linear.Expr.sub (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.sub
namespace Omega.Int.Internal.Linear.Expr.toPoly'
export _root_.Int.Internal.Linear.Expr.toPoly' (
  go)
end Omega.Int.Internal.Linear.Expr.toPoly'
namespace Omega.Int.Internal.Linear.Expr.toPoly'.go
export _root_.Int.Internal.Linear.Expr.toPoly'.go (
  match_1)
end Omega.Int.Internal.Linear.Expr.toPoly'.go
namespace Omega.Int.Internal.Linear.Expr.var
export _root_.Int.Internal.Linear.Expr.var (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Expr.var
namespace Omega.Int.Internal.Linear.Poly
export _root_.Int.Internal.Linear.Poly (
  add addConst addConst_k append below beq' brecOn casesOn coeff coeff_k ctorElim
  ctorElimType ctorIdx denote denote' getConst isUnsatDiseq_k isUnsatEq_k mul mul' mul_k
  noConfusion noConfusionType num rec recOn)
end Omega.Int.Internal.Linear.Poly
namespace Omega.Int.Internal.Linear.Poly.add
export _root_.Int.Internal.Linear.Poly.add (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Poly.add
namespace Omega.Int.Internal.Linear.Poly.brecOn
export _root_.Int.Internal.Linear.Poly.brecOn (
  go)
end Omega.Int.Internal.Linear.Poly.brecOn
namespace Omega.Int.Internal.Linear.Poly.coeff
export _root_.Int.Internal.Linear.Poly.coeff (
  match_1)
end Omega.Int.Internal.Linear.Poly.coeff
namespace Omega.Int.Internal.Linear.Poly.denote'
export _root_.Int.Internal.Linear.Poly.denote' (
  go)
end Omega.Int.Internal.Linear.Poly.denote'
namespace Omega.Int.Internal.Linear.Poly.denote
export _root_.Int.Internal.Linear.Poly.denote (
  match_1)
end Omega.Int.Internal.Linear.Poly.denote
namespace Omega.Int.Internal.Linear.Poly.num
export _root_.Int.Internal.Linear.Poly.num (
  elim inj noConfusion)
end Omega.Int.Internal.Linear.Poly.num
namespace Omega.Int.Internal.Linear.Var
export _root_.Int.Internal.Linear.Var (
  denote)
end Omega.Int.Internal.Linear.Var
