/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro,
  Kim Morrison
-/
module
prelude
public import OmegaInit.Core
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Lemmas

port_definition List.nil_sublist._f by_constructive_casts
port_proof List.nil_sublist by_constructive_casts
port_definition List.Sublist.refl._f by_constructive_casts
port_proof List.Sublist.refl by_constructive_casts
port_proof List.Sublist.trans by_constructive_casts
port_proof List.sublist_cons_self by_constructive_casts
port_proof List.tail_sublist by_constructive_casts
port_definition List.sublist_append_left._f by_constructive_casts
port_proof List.sublist_append_left by_constructive_casts
port_definition List.sublist_append_right._f by_constructive_casts
port_proof List.sublist_append_right by_constructive_casts
port_proof List.IsPrefix.isInfix by_constructive_casts
port_proof List.IsSuffix.isInfix by_constructive_casts
port_proof List.IsInfix.sublist by_constructive_casts
port_proof List.IsPrefix.sublist by_constructive_casts
port_proof List.IsSuffix.sublist by_constructive_casts
port_proof List.Sublist.length_le by_constructive_casts
port_proof List.Sublist.eq_of_length by_constructive_casts

port_proof List.replicate_sublist_replicate by_constructive_casts
