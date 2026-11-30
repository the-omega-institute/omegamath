/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Basic
import OmegaInit.Omega
import OmegaInit.PropLemmas
import OmegaInit.Data.String.OrderInstances

port_alternative_proof String.Slice.posLE._proof_1 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_alternative_proof String.Slice.posLE._proof_2 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.posLE with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.posLT with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof String.Slice.Pos.prev._proof_3 from OmegaChecks.InitPort.Alternatives.StringSlice by_constructive_rules keeping_private_names
port_definition String.Slice.Pos.prev with_native_code keeping_private_names with_pinned_visibility

port_proof String.Slice.posLE.eq_def by_pointwise_recursion with_pinned_visibility

port_proof String.Pos.prev._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.prev._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Pos.prev with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.Pos.prevn.match_1 by_constructive_rules keeping_private_names
port_definition String.Slice.Pos.prevn._f with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.Pos.prevn keeping_private_names with_pinned_visibility
port_structural_code String.Slice.Pos.prevn on_arg 3 using
  fun {s} p n => Omega.Nat.casesOn n p (fun k =>
    @Omega.dite _ (Omega.Ne p s.startPos)
      (@Omega.instDecidableNot _ (@Omega.String.Slice.instDecidableEqPos s p s.startPos))
      (fun h => Omega.String.Slice.Pos.prevn (p.prev h) k) (fun _ => p))
port_definition String.Pos.prevn with_native_code keeping_private_names with_pinned_visibility

port_definition String.Slice.Pos.prev? with_native_code keeping_private_names with_pinned_visibility

port_definition String.Pos.prev? with_native_code keeping_private_names with_pinned_visibility

port_definition String.posLT with_native_code keeping_private_names with_pinned_visibility
port_definition String.posLE with_native_code keeping_private_names with_pinned_visibility

port_private_declaration String.Slice.posGE._unary._proof_1 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringSlice
port_private_declaration String.Slice.posGE._unary._proof_2 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringSlice
port_private_declaration String.Slice.posGE._unary._proof_3 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringSlice
port_definition String.Slice.posGE._unary with_native_code keeping_private_names with_pinned_visibility
port_definition String.Slice.posGE with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.posGE._proof_2 by_constructive_rules keeping_private_names
port_definition String.Slice.posGT with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Slice.posGE._unary._proof_4 keeping_private_names from OmegaChecks.InitPort.Alternatives.StringSlice
port_private_declaration String.Slice.posGE._unary._proof_5 by_constructive_rules keeping_private_names
port_private_declaration PSigma.casesOn._arg_pusher by_constructive_rules keeping_private_names
port_private_declaration String.Slice.posGE._unary.eq_def by_pointwise_recursion keeping_private_names

port_private_declaration String.posGE._proof_1 by_constructive_rules keeping_private_names
port_definition String.posGE with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.posGT._proof_1 by_constructive_rules keeping_private_names
port_definition String.posGT with_native_code keeping_private_names with_pinned_visibility
