/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.ByCases
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Omega

port_definition Std.Rxo.HasSize.ofClosed with_native_code

port_alternative_proof Std.instLawfulUpwardEnumerableLTOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulOrderLT from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules
port_alternative_proof Std.Rxc.instIsAlwaysFiniteOfLawfulHasSize from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules
port_alternative_proof Std.Rxi.instIsAlwaysFiniteOfLawfulHasSize from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules
port_alternative_proof Std.Rxo.instIsAlwaysFiniteOfLawfulHasSize from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules
port_alternative_proof Std.Rxo.LawfulHasSize.of_closed from OmegaChecks.InitPort.Alternatives.Collect.Range by_constructive_rules

attribute [instance] Omega.Std.Rxi.instIsAlwaysFiniteOfLawfulHasSize
