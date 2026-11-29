/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

prelude
public import OmegaInit.Data.Iterators.Consumers.Access
import all OmegaInit.Data.Iterators.Consumers.Access
import all OmegaInit.Data.Iterators.Consumers.Total
import OmegaInit.Data.Nat.Basic

port_definition Std.Iter.atIdxSlow?_eq_match.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.atIdxSlow?_eq_match.match_3 with_native_code with_pinned_visibility
port_alternative_proof Std.Iter.atIdxSlow?_eq_match from OmegaChecks.InitPort.Alternatives.FiniteLoop with_equivalent_type unfolding Std.Iter.ensureTermination
