/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.Range.Polymorphic.Instances
public import OmegaInit.Data.Fin.OverflowAware
import OmegaInit.Omega
import OmegaInit.ByCases
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Int.OfNat
import OmegaInit.Data.Nat.Internal.Linear
import OmegaInit.Data.Option.Lemmas

port_definition Fin.instUpwardEnumerable with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instUpwardEnumerable
port_proof Fin.pRangeSucc?_eq by_reflexivity with_pinned_visibility
port_proof Fin.pRangeSuccMany?_eq by_reflexivity with_pinned_visibility
port_proof Std.PRange.UpwardEnumerable.LE.eq_1 by_reflexivity with_pinned_visibility
port_proof Std.PRange.UpwardEnumerable.LT.eq_1 by_reflexivity with_pinned_visibility
port_alternative_proof Fin.instLawfulUpwardEnumerable from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules
attribute [instance] Omega.Fin.instLawfulUpwardEnumerable
port_alternative_proof Fin.instLawfulUpwardEnumerableLE from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules
attribute [instance] Omega.Fin.instLawfulUpwardEnumerableLE
port_definition Fin.instLeast?OfNatNat with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instLeast?OfNatNat
port_proof Fin.instLawfulUpwardEnumerableLeast?OfNatNat by_constructive_rules
attribute [instance] Omega.Fin.instLawfulUpwardEnumerableLeast?OfNatNat
port_proof Fin.least?_eq_of_zero by_reflexivity with_pinned_visibility
port_definition Fin.instLeast?OfNeZeroNat with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instLeast?OfNeZeroNat
port_proof Fin.instLawfulUpwardEnumerableLeast? by_constructive_rules
attribute [instance] Omega.Fin.instLawfulUpwardEnumerableLeast?
port_proof Fin.least?_eq by_reflexivity with_pinned_visibility
port_proof Fin.instLawfulUpwardEnumerableLT by_constructive_rules
attribute [instance] Omega.Fin.instLawfulUpwardEnumerableLT
port_definition Fin.instHasSize with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instHasSize
port_proof Fin.rxcHasSize_eq by_reflexivity with_pinned_visibility
port_proof Fin.instLawfulHasSize by_constructive_rules
attribute [instance] Omega.Fin.instLawfulHasSize
port_proof Fin.instIsAlwaysFinite by_constructive_rules
attribute [instance] Omega.Fin.instIsAlwaysFinite
port_definition Fin.instHasSize_1 with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instHasSize_1
port_proof Fin.instLawfulHasSize_1 by_constructive_rules
attribute [instance] Omega.Fin.instLawfulHasSize_1
port_proof Fin.instIsAlwaysFinite_1 by_constructive_rules
attribute [instance] Omega.Fin.instIsAlwaysFinite_1
port_definition Fin.instHasSize_2 with_native_code with_pinned_visibility
attribute [instance] Omega.Fin.instHasSize_2
port_proof Fin.rxiHasSize_eq by_reflexivity with_pinned_visibility
port_alternative_proof Fin.instLawfulHasSize_2 from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules
attribute [instance] Omega.Fin.instLawfulHasSize_2
port_proof Fin.instIsAlwaysFinite_2 by_constructive_rules
attribute [instance] Omega.Fin.instIsAlwaysFinite_2
