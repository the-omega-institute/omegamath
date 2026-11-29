/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.Nat.Bitwise.Lemmas
public import OmegaInit.Grind.Ring.CommSolver
public import OmegaInit.Grind.Ring.Envelope
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Int.Order
import OmegaInit.Data.Int.LemmasAux
import OmegaInit.Data.Int.Pow

port_inductive Lean.Grind.CommRing.Poly.NonnegCoeffs
port_definition Lean.Grind.CommRing.Expr.toPolyS._sparseCasesOn_1 with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyS._sparseCasesOn_1.else_eq by_sparse_cases
port_definition Lean.Grind.CommRing.Expr.toPolyS.match_1 with_pinned_visibility
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_1.congr_eq_3 by_sparse_cases

port_definition Lean.Grind.CommRing.Expr.denoteS.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyS.match_4 with_pinned_visibility
port_inductive Lean.Grind.CommRing.Poly.NonnegCoeffs.below
port_definition Lean.Grind.CommRing.Expr.denoteS._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.denoteS with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.denoteS on_arg 4
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_6 by_constructive_casts
port_alternative_definition Lean.Grind.CommRing.Expr.denoteSAsRing from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_alternative_proof Lean.Grind.CommRing.Expr.denoteAsRing_eq from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_alternative_proof Lean.Grind.Ring.OfSemiring.of_eq from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_definition Lean.Grind.CommRing.Poly.denoteS.match_1 with_pinned_visibility
port_definition Lean.Grind.CommRing.denoteSInt with_pinned_visibility
port_alternative_proof Lean.Grind.CommRing.denoteSInt_eq from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_alternative_proof Lean.Grind.CommRing.Poly.num_zero_NonnegCoeffs from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_definition Lean.Grind.CommRing.Poly.denoteS._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Poly.denoteS with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Poly.denoteS on_arg 4
port_proof Lean.Grind.CommRing.Poly.denoteS.eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.denoteS.eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_2 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_7 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_9 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_3 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_8 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_5 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_6 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS.match_4.congr_eq_4 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteSAsRing.eq_3 by_reflexivity
port_proof Lean.Grind.CommRing.Poly.denoteS.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_8 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_4 by_constructive_casts
port_proof Lean.Grind.CommRing.denoteSInt.eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_5 by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.NonnegCoeffs.brecOn by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_3 by_constructive_casts
port_proof Lean.Grind.CommRing.Var.denote.eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_7 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_9 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.denoteS.eq_def by_constructive_casts

/- The strict interpreter evaluates each arithmetic branch in the base semiring
and embeds its result. Its type and pointwise agreement have been checked against
the pinned public interpreter; its body stays sealed at the module boundary.

The following pinned equations use arithmetic from OfSemiring.ofSemiring.
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_4
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_5
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_6
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_def
At Nat, specialize addition at zero, multiplication at one, and power at exponent
one. Each quotient lift requires the classes of (1, 1) and (0, 0) to agree.
Their first coordinates differ in the representative model. EnvelopeCancellation
checks the four specializations, including the addition branch of eq_def.

The numeral and zero branches
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_1
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_2
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_7
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_8
Lean.Grind.CommRing.Expr.denoteSAsRing.eq_9
also spell their numerals using the full ring instance. The publicly reduced
endpoints use the available natural cast. EnvelopePublicTypes checks both
kernel conversions. The original instance dependency remains open. -/

/- Lean.Grind.Ring.OfSemiring.of_diseq requires the embedding into the ring
envelope to reflect disequality for every additive right-cancellative semiring.
RingEnvelopeExact.adapterIff proves the equivalence. The unrestricted claim
remains open. -/

port_definition Lean.Grind.CommRing.Expr.toPolyS._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyS with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPolyS on_arg 1
port_definition Lean.Grind.CommRing.Expr.toPolyS_nc._f with_pinned_visibility
port_definition Lean.Grind.CommRing.Expr.toPolyS_nc with_pinned_visibility
port_structural_code Lean.Grind.CommRing.Expr.toPolyS_nc on_arg 1
port_definition Lean.Grind.CommRing.eq_normS_cert with_native_code with_pinned_visibility
port_definition Lean.Grind.CommRing.eq_normS_nc_cert with_native_code with_pinned_visibility
port_private_declaration Lean.Grind.CommRing.Expr.toPolyS.match_4.splitter
port_proof Lean.Grind.CommRing.Expr.toPolyS.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS_nc.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.eq_normS_cert.eq_1 by_constructive_casts
port_proof Lean.Grind.CommRing.eq_normS_nc_cert.eq_1 by_constructive_casts

port_proof Lean.Grind.CommRing.Poly.denoteS_ofMon by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.denoteS_ofVar by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.insert.eq_def by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.insert.fun_cases_unfolding by_constructive_casts
port_private_declaration Lean.Grind.CommRing.Expr.toPolyS.match_1.splitter._sparseCasesOn_3 by_sparse_cases
port_private_declaration Lean.Grind.CommRing.Expr.toPolyS.match_1.splitter by_sparse_cases
port_proof Lean.Grind.CommRing.Expr.toPolyS.induct_unfolding by_sparse_cases
port_proof Lean.Grind.CommRing.Expr.toPolyS_nc.induct_unfolding by_sparse_cases
port_proof Lean.Grind.CommRing.Poly.denoteS_addConst by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mulConst by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_concat by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.denoteS_combine by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mulConst_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mulMon_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.addConst_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.concat_NonnegCoeffs by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.combine_NonnegCoeffs by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mul_go_NonnegCoeffs by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.mul_NonnegCoeffs by_constructive_casts
port_proof Lean.Grind.CommRing.Poly.pow_NonnegCoeffs by_constructive_casts
port_proof Lean.Grind.CommRing.Expr.toPolyS_NonnegCoeffs by_constructive_rules

port_proof Lean.Grind.CommRing.Poly.denoteS_mulMon by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mul_go by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mul by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_pow by_constructive_rules
port_proof Lean.Grind.CommRing.Expr.denoteS_toPolyS by_constructive_rules
port_proof Lean.Grind.CommRing.eq_normS by_constructive_rules
port_alternative_proof Lean.Grind.CommRing.Poly.insert_Nonneg from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter
port_proof Lean.Grind.CommRing.Poly.mulMon_nc_go_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mulMon_nc_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mul_nc_go_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.mul_nc_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.pow_nc_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_insert by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mulMon_nc_go by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mulMon_nc by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mul_nc_go by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_mul_nc by_constructive_rules
port_proof Lean.Grind.CommRing.Poly.denoteS_pow_nc by_constructive_rules
port_proof Lean.Grind.CommRing.Expr.toPolyS_nc_NonnegCoeffs by_constructive_rules
port_proof Lean.Grind.CommRing.Expr.denoteS_toPolyS_nc by_constructive_rules
port_proof Lean.Grind.CommRing.eq_normS_nc by_constructive_rules
