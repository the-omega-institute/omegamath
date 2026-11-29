/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
public import OmegaInit.Data.Range.Basic
import all OmegaInit.Data.Range.Basic
public import OmegaInit.Data.List.Control
import all OmegaInit.Data.List.Control
import OmegaInit.Data.List.Monadic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Basic
import OmegaInit.WF

port_private_declaration Std.Legacy.Range.size_eq keeping_private_names from OmegaChecks.InitPort.Alternatives.Range.Legacy
port_private_declaration Std.Legacy.Range.mem_of_mem_range'_aux keeping_private_names from OmegaChecks.InitPort.Alternatives.Range.Legacy
port_alternative_proof Std.Legacy.Range.mem_of_mem_range' from OmegaChecks.InitPort.Alternatives.Range.Legacy by_constructive_rules keeping_private_names
port_private_declaration Std.Legacy.Range.forIn'_loop_eq_forIn'_range'._unary keeping_private_names from OmegaChecks.InitPort.Alternatives.Range.Legacy
port_private_declaration Std.Legacy.Range.forIn'_loop_eq_forIn'_range' using
  fun r b f i hs hl => Omega.Std.Legacy.Range.forIn'_loop_eq_forIn'_range'._unary r f ⟨b, i, hs, hl⟩
port_private_declaration Std.Legacy.Range.forM_loop_eq_forM_range'._unary keeping_private_names from OmegaChecks.InitPort.Alternatives.Range.Legacy
port_private_declaration Std.Legacy.Range.forM_loop_eq_forM_range' using
  fun r f => Omega.Std.Legacy.Range.forM_loop_eq_forM_range'._unary r f _
port_proof Std.Legacy.Range.forIn'_eq_forIn'_range' by_constructive_rules keeping_private_names
port_alternative_proof Std.Legacy.Range.forIn_eq_forIn_range' from OmegaChecks.InitPort.Alternatives.Range.Legacy by_constructive_rules keeping_private_names
port_proof Std.Legacy.Range.forM_eq_forM_range' by_constructive_rules keeping_private_names

port_direct_simp_rules
