module
public import Init.Grind.Ring.CommSemiringAdapter
public import OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.Grind.Ring.CommSolver
public import OmegaInit.Grind.Ring.Envelope

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Grind.CommRing.Expr.denoteS.eq_1 Lean.Grind.CommRing.Expr.denoteS.eq_2 Lean.Grind.CommRing.Expr.denoteS.eq_3 Lean.Grind.CommRing.Expr.denoteS.eq_4 Lean.Grind.CommRing.Expr.denoteS.eq_5 Lean.Grind.CommRing.Expr.denoteS.eq_6 Lean.Grind.CommRing.Expr.denoteS.eq_7 Lean.Grind.CommRing.Expr.denoteS.eq_8 Lean.Grind.CommRing.Expr.denoteS.eq_9 Lean.Grind.CommRing.Expr.denoteS.eq_def Lean.Grind.CommRing.Expr.denoteS.match_1 Lean.Grind.CommRing.Expr.denoteSAsRing.eq_3 Lean.Grind.CommRing.Expr.toPolyS.eq_def Lean.Grind.CommRing.Expr.toPolyS.induct_unfolding Lean.Grind.CommRing.Expr.toPolyS.match_1 Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_1 Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_2 Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_3 Lean.Grind.CommRing.Expr.toPolyS.match_4 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_1 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_2 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_3 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_4 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_5 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_6 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_7 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_8 Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_9 Lean.Grind.CommRing.Expr.toPolyS_nc.eq_def Lean.Grind.CommRing.Expr.toPolyS_nc.induct_unfolding Lean.Grind.CommRing.Poly.denoteS.eq_1 Lean.Grind.CommRing.Poly.denoteS.eq_2 Lean.Grind.CommRing.Poly.denoteS.eq_def Lean.Grind.CommRing.Poly.denoteS.match_1 Lean.Grind.CommRing.Poly.insert.eq_def Lean.Grind.CommRing.Poly.insert.fun_cases_unfolding Lean.Grind.CommRing.Var.denote.eq_1 Lean.Grind.CommRing.denoteSInt.eq_1 Lean.Grind.CommRing.eq_normS_cert.eq_1 Lean.Grind.CommRing.eq_normS_nc_cert.eq_1)
end Omega
namespace Omega.Lean.Grind.CommRing
export _root_.Lean.Grind.CommRing (denoteSInt denoteSInt_eq eq_normS eq_normS_cert eq_normS_nc eq_normS_nc_cert)
end Omega.Lean.Grind.CommRing
namespace Omega.Lean.Grind.CommRing.Expr
export _root_.Lean.Grind.CommRing.Expr (denoteAsRing_eq denoteS denoteSAsRing denoteS_toPolyS denoteS_toPolyS_nc toPolyS toPolyS_NonnegCoeffs toPolyS_nc toPolyS_nc_NonnegCoeffs)
end Omega.Lean.Grind.CommRing.Expr
namespace Omega.Lean.Grind.CommRing.Poly
export _root_.Lean.Grind.CommRing.Poly (NonnegCoeffs addConst_NonnegCoeffs combine_NonnegCoeffs concat_NonnegCoeffs denoteS denoteS_addConst denoteS_combine denoteS_concat denoteS_insert denoteS_mul denoteS_mulConst denoteS_mulMon denoteS_mulMon_nc denoteS_mulMon_nc_go denoteS_mul_go denoteS_mul_nc denoteS_mul_nc_go denoteS_ofMon denoteS_ofVar denoteS_pow denoteS_pow_nc insert_Nonneg mulConst_NonnegCoeffs mulMon_NonnegCoeffs mulMon_nc_NonnegCoeffs mulMon_nc_go_NonnegCoeffs mul_NonnegCoeffs mul_go_NonnegCoeffs mul_nc_NonnegCoeffs mul_nc_go_NonnegCoeffs num_zero_NonnegCoeffs pow_NonnegCoeffs pow_nc_NonnegCoeffs)
end Omega.Lean.Grind.CommRing.Poly
namespace Omega.Lean.Grind.CommRing.Poly.NonnegCoeffs
export _root_.Lean.Grind.CommRing.Poly.NonnegCoeffs (add below brecOn casesOn num rec recOn)
end Omega.Lean.Grind.CommRing.Poly.NonnegCoeffs
namespace Omega.Lean.Grind.CommRing.Poly.NonnegCoeffs.below
export _root_.Lean.Grind.CommRing.Poly.NonnegCoeffs.below (add casesOn num rec)
end Omega.Lean.Grind.CommRing.Poly.NonnegCoeffs.below
namespace Omega.Lean.Grind.Ring.OfSemiring
export _root_.Lean.Grind.Ring.OfSemiring (of_eq)
end Omega.Lean.Grind.Ring.OfSemiring
