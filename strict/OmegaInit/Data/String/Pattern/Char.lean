/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving, Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Pattern.Pred

port_definition String.Slice.Pattern.Char.instBackwardPatternChar with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pattern.Char.instForwardPatternChar with_native_code keeping_private_names with_pinned_visibility

port_definition String.Slice.Pattern.Char.instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq with_native_code keeping_private_names with_pinned_visibility

port_proof String.Slice.Pattern.Char.instStrictBackwardPatternChar by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Char.instStrictForwardPatternChar by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Char.instLawfulBackwardPatternChar by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Slice.Pattern.Char.instLawfulForwardPatternChar by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.Slice.Pattern.Char.instForwardPatternChar
attribute [instance] Omega.String.Slice.Pattern.Char.instStrictForwardPatternChar
attribute [instance] Omega.String.Slice.Pattern.Char.instLawfulForwardPatternChar
attribute [instance] Omega.String.Slice.Pattern.Char.instToForwardSearcherCharDefaultForwardSearcherForallBoolBeq
attribute [instance] Omega.String.Slice.Pattern.Char.instBackwardPatternChar
attribute [instance] Omega.String.Slice.Pattern.Char.instStrictBackwardPatternChar
attribute [instance] Omega.String.Slice.Pattern.Char.instLawfulBackwardPatternChar
