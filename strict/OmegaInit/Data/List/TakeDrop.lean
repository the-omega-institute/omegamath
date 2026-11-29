/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.List.Basic
public import OmegaInit.GetElem

port_proof List.drop_eq_getElem_cons by_constructive_casts
public theorem Omega.List.drop_of_length_le {α : Type u} {i : Omega.Nat} {l : Omega.List α}
    (h : Omega.Nat.le l.length i) : Omega.Eq (Omega.List.drop i l) Omega.List.nil :=
  Omega.List.drop_eq_nil_of_le h

public theorem Omega.List.drop_length {α : Type u} {l : Omega.List α} :
    Omega.Eq (Omega.List.drop l.length l) Omega.List.nil :=
  Omega.List.drop_of_length_le (Omega.Nat.le_refl l.length)
