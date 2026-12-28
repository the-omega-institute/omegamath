/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia M. Himmel
-/
module

prelude
public import OmegaInit.Data.Order.PackageFactories
public import OmegaInit.Data.Fin.MinMax
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Nat.Compare
import OmegaInit.ByCases
import OmegaInit.Data.Nat.Order

port_proof Fin.compare_val by_reflexivity
port_proof Fin.instLinearOrderPackage._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLinearOrderPackage._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLinearOrderPackage._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLinearOrderPackage._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Fin.instLinearOrderPackage._proof_5 from OmegaChecks.InitPort.Alternatives.OrderPackages
port_alternative_proof Fin.instLinearOrderPackage._proof_6 from OmegaChecks.InitPort.Alternatives.OrderPackages
port_alternative_proof Fin.instLinearOrderPackage._proof_7 from OmegaChecks.InitPort.Alternatives.OrderPackages
port_proof Fin.instLinearOrderPackage._proof_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLinearOrderPackage._proof_10 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Fin.instLinearOrderPackage._proof_11 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Fin.instLinearOrderPackage._simp_9 by_reflexivity
port_definition Fin.instLinearOrderPackage with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Fin.instLinearOrderPackage
port_defeq_tags
port_direct_simp_rules

/- Fin.instLinearOrderPackage._simp_8 requires equality of the propositions a = b and
a.val = b.val. Fin.val_inj relates them by Iff. The pinned proof uses propext,
and a zero-axiom proof at its original type remains open. -/
