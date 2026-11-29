module
public import Init.Grind.Ring.CommSolver
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.RArray
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.CommRing.Expr.brecOn.eq Lean.Grind.CommRing.Expr.brecOn.go Lean.Grind.CommRing.Mon.brecOn.go Lean.Grind.CommRing.Mon.denote.match_1 Lean.Grind.CommRing.Poly.brecOn.eq Lean.Grind.CommRing.Poly.brecOn.go Lean.Grind.CommRing.Power.denote.match_1 Lean.Grind.CommRing.Power.denote.match_3 Lean.Grind.CommRing.Var.denote cond.eq_1 cond.eq_2)
end Omega
namespace Omega.Lean.Grind.CommRing
export _root_.Lean.Grind.CommRing (Context Expr Mon Poly Power Var)
end Omega.Lean.Grind.CommRing
namespace Omega.Lean.Grind.CommRing.Expr
export _root_.Lean.Grind.CommRing.Expr (add below brecOn casesOn ctorIdx intCast mul natCast neg num pow rec recOn sub var)
end Omega.Lean.Grind.CommRing.Expr
namespace Omega.Lean.Grind.CommRing.Mon
export _root_.Lean.Grind.CommRing.Mon (below brecOn casesOn denote mult rec recOn unit)
end Omega.Lean.Grind.CommRing.Mon
namespace Omega.Lean.Grind.CommRing.Poly
export _root_.Lean.Grind.CommRing.Poly (add below brecOn casesOn num rec recOn)
end Omega.Lean.Grind.CommRing.Poly
namespace Omega.Lean.Grind.CommRing.Power
export _root_.Lean.Grind.CommRing.Power (casesOn denote k mk rec recOn x)
end Omega.Lean.Grind.CommRing.Power
