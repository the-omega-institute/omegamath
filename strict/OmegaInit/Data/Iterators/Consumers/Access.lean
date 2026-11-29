/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total
public import OmegaInit.Ext
public import OmegaInit.WFExtrinsicFix
import OmegaInit.Data.Nat.Basic

port_definition Std.Iter.atIdx?.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.atIdx? with_native_code with_pinned_visibility
attribute [always_inline, inline] Omega.Std.Iter.atIdx?

port_definition Std.Iter.atIdxSlow?.match_1 with_native_code with_pinned_visibility
port_definition Std.Iter.atIdxSlow?.match_3 with_native_code with_pinned_visibility
port_alternative_definition Std.Iter.Total.atIdxSlow? from OmegaChecks.InitPort.Alternatives.FiniteLoop
attribute [inline] Omega.Std.Iter.Total.atIdxSlow?

port_alternative_proof Std.Iter.atIdxSlow?.induct_unfolding from OmegaChecks.InitPort.Alternatives.FiniteLoop with_equivalent_type

port_proof InvImage.eq_1 by_reflexivity
port_proof Nat.lt_wfRel.eq_1 by_reflexivity

/- Std.Iter.atIdxSlow? and Std.Iter.Partial.atIdxSlow? accept iterators that can skip
forever. On the searching iterator in OmegaChecks.InitBoundaries.Collector,
agreement at index zero on productive instances would decide whether an arbitrary
Boolean stream ever returns true (limitedOmniscienceFromLookup and
limitedOmniscienceFromPartialLookup). Even for a single fixed program input,
the index returned on bounded simulations is not a total computable function of
the program code. The pinned Mathlib proofs are not_computable_lookup_zero and
not_computable_partial_lookup_zero in OmegaChecks.InitBoundaries.Collector. The
unrestricted implementations remain open.

Both Std.Iter.atIdxSlow?.eq_1 and WellFounded.extrinsicFix₂.congr_simp mention
the unrestricted WellFounded.extrinsicFix₂ in their statements. Its original
type yields Classical.choice by OmegaChecks.InitBoundaries.choiceFromFix₂.
Std.Iter.atIdxSlow?.induct_unfolding assumes productivity, so every lookup in its
statement can instead use Std.Iter.Total.atIdxSlow? on the same iterator. -/
