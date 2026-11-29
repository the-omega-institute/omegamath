module
public import Init.Grind.Ring.CommSolver
public import OmegaInit.Data.Bool
public import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.Data.RArray
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Grind.Ring.Field
public import OmegaInit.Prelude
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.CommRing.Expr.brecOn.eq Lean.Grind.CommRing.Expr.brecOn.go Lean.Grind.CommRing.Mon.brecOn.go Lean.Grind.CommRing.Mon.denote.match_1 Lean.Grind.CommRing.Mon.mul.go Lean.Grind.CommRing.Mon.mul.go.match_1 Lean.Grind.CommRing.Mon.mul.go.match_3 Lean.Grind.CommRing.Mon.mul.go.match_3.congr_eq_1 Lean.Grind.CommRing.Mon.mul.go.match_3.congr_eq_2 Lean.Grind.CommRing.Mon.mul_nc.match_1 Lean.Grind.CommRing.Mon.revlexFuel.eq_def Lean.Grind.CommRing.Mon.revlexFuel.induct_unfolding Lean.Grind.CommRing.Mon.revlexWF.eq_def Lean.Grind.CommRing.Mon.revlexWF.induct_unfolding Lean.Grind.CommRing.Mon.revlexWF.match_1 Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_1 Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_2 Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_3 Lean.Grind.CommRing.Mon.revlexWF.match_1.congr_eq_4 Lean.Grind.CommRing.Poly.add.noConfusion Lean.Grind.CommRing.Poly.addConst.go Lean.Grind.CommRing.Poly.addConst.go.eq_def Lean.Grind.CommRing.Poly.addConst.go.induct_unfolding Lean.Grind.CommRing.Poly.brecOn.eq Lean.Grind.CommRing.Poly.brecOn.go Lean.Grind.CommRing.Poly.combine.go Lean.Grind.CommRing.Poly.combine.go.eq_def Lean.Grind.CommRing.Poly.combine.go.induct_unfolding Lean.Grind.CommRing.Poly.combine.go.match_1 Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_1 Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_2 Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_3 Lean.Grind.CommRing.Poly.combine.go.match_1.congr_eq_4 Lean.Grind.CommRing.Poly.concat.eq_def Lean.Grind.CommRing.Poly.concat.induct_unfolding Lean.Grind.CommRing.Poly.denote.match_1 Lean.Grind.CommRing.Poly.denote.match_1.congr_eq_1 Lean.Grind.CommRing.Poly.denote.match_1.congr_eq_2 Lean.Grind.CommRing.Poly.insert.go Lean.Grind.CommRing.Poly.insert.go.match_1 Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_1 Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_2 Lean.Grind.CommRing.Poly.insert.go.match_1.congr_eq_3 Lean.Grind.CommRing.Poly.mul.go Lean.Grind.CommRing.Poly.mul.go.eq_def Lean.Grind.CommRing.Poly.mul.go.induct_unfolding Lean.Grind.CommRing.Poly.mulConst.go Lean.Grind.CommRing.Poly.mulConst.go.eq_def Lean.Grind.CommRing.Poly.mulConst.go.induct_unfolding Lean.Grind.CommRing.Poly.mulMon.go Lean.Grind.CommRing.Poly.mulMon.go.eq_def Lean.Grind.CommRing.Poly.mulMon.go.induct_unfolding Lean.Grind.CommRing.Poly.mulMon_nc.go Lean.Grind.CommRing.Poly.mul_nc.go Lean.Grind.CommRing.Poly.num.noConfusion Lean.Grind.CommRing.Poly.pow.eq_def Lean.Grind.CommRing.Poly.pow.induct_unfolding Lean.Grind.CommRing.Poly.pow.match_1 Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_1 Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_2 Lean.Grind.CommRing.Poly.pow.match_1.congr_eq_3 Lean.Grind.CommRing.Power.denote.match_1 Lean.Grind.CommRing.Power.denote.match_3 Lean.Grind.CommRing.Var.denote Lean.Grind.CommRing.instBEqMon.beq Lean.Grind.CommRing.instBEqMon.beq.match_1 Lean.Grind.CommRing.instBEqPoly.beq Lean.Grind.CommRing.instBEqPoly.beq.match_1 Lean.Grind.CommRing.instBEqPower.beq Lean.Grind.CommRing.instBEqPower.beq.match_1 cond.eq_1 cond.eq_2)
end Omega
namespace Omega.Lean.Grind.CommRing
export _root_.Lean.Grind.CommRing (Context Expr Mon Poly Power Var eq_of_powerRevlex hugeFuel instBEqMon instBEqPoly instBEqPower powerRevlex)
end Omega.Lean.Grind.CommRing
namespace Omega.Lean.Grind.CommRing.Expr
export _root_.Lean.Grind.CommRing.Expr (add below brecOn casesOn ctorIdx intCast mul natCast neg num pow rec recOn sub var)
end Omega.Lean.Grind.CommRing.Expr
namespace Omega.Lean.Grind.CommRing.Mon
export _root_.Lean.Grind.CommRing.Mon (below brecOn casesOn concat ctorIdx degree denote denote_ofVar eq_of_grevlex eq_of_revlex eq_of_revlexFuel eq_of_revlexWF grevlex mul mulPow_nc mul_nc mult ofVar rec recOn revlex revlexFuel revlexWF unit)
end Omega.Lean.Grind.CommRing.Mon
namespace Omega.Lean.Grind.CommRing.Poly
export _root_.Lean.Grind.CommRing.Poly (add addConst below brecOn casesOn combine concat ctorIdx insert mul mulConst mulMon mulMon_nc mul_nc noConfusion noConfusionType num ofMon ofVar pow pow_nc rec recOn)
end Omega.Lean.Grind.CommRing.Poly
namespace Omega.Lean.Grind.CommRing.Power
export _root_.Lean.Grind.CommRing.Power (casesOn denote denote_eq k mk rec recOn varLt x)
end Omega.Lean.Grind.CommRing.Power
