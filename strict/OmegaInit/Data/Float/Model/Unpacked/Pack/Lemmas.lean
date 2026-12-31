/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Float.Model.Unpacked.Pack.Basic
public import OmegaInit.Data.Float.Model.Format.Valid
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Bitwise.Lemmas
import OmegaInit.Data.Nat.Div.Basic

/- The unfolding cases principle uses the pack equation and matcher congruences. -/
port_proof Float.Model.UnpackedFloat.pack.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
attribute [backward_defeq] Omega.Float.Model.UnpackedFloat.pack.eq_def
port_proof Float.Model.UnpackedFloat.pack.match_1.congr_eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.pack.match_1.congr_eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.pack.match_1.congr_eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Float.Model.UnpackedFloat.pack.match_1.congr_eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Float.Model.UnpackedFloat.pack.match_1.splitter by_constructive_rules keeping_private_names exposing_definition with_native_code
attribute [inline]
  Omega.Float.Model.UnpackedFloat.pack.match_1.splitter
port_proof Float.Model.UnpackedFloat.pack.fun_cases_unfolding by_constructive_rules keeping_private_names with_pinned_visibility
port_equation_metadata Float.Model.UnpackedFloat.pack.fun_cases_unfolding

port_alternative_proof Float.Model.UnpackedFloat.unpackMantissa_packComponents from OmegaChecks.InitPort.Alternatives.FloatPacking
port_alternative_proof Float.Model.UnpackedFloat.unpackExponent_packComponents from OmegaChecks.InitPort.Alternatives.FloatPacking
port_alternative_proof Float.Model.UnpackedFloat.valid_pack from OmegaChecks.InitPort.Alternatives.FloatPacking

attribute [simp] Omega.Float.Model.UnpackedFloat.unpackMantissa_packComponents
  Omega.Float.Model.UnpackedFloat.unpackExponent_packComponents

/- The pinned simp rule for valid_pack uses valid_pack._simp_1 to equate
the validity proposition with True by propext. The constructive theorem
valid_pack can be applied directly. -/
