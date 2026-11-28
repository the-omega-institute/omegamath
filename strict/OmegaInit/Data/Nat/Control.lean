/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Coe
import OmegaInit.Data.Nat.Basic

namespace Omega.Nat

private theorem forM._proof_1 (n i : Nat) (h : Nat.le (Nat.succ i) n) :
    Not (Nat.lt (Nat.sub (Nat.sub n i) (Nat.succ Nat.zero)) n) → False :=
  fun contra => contra (Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.zero_lt_sub_of_lt h) Nat.zero_lt_one) (Nat.sub_le n i))

private theorem forRevM._proof_1 (n i : Nat) (h : Nat.le (Nat.succ i) n) :
    Not (Nat.lt i n) → False := fun contra => contra h

private theorem allM._proof_1 (n i : Nat) (h : Nat.le (Nat.succ i) n) :
    Not (Nat.le i n) → False := fun contra => contra (Nat.le_of_succ_le h)

end Omega.Nat

port_structural_code private Nat.forM.loop on_arg 5 with_private_proofs Nat.forM._proof_1
port_structural_code private Nat.forRevM.loop on_arg 5 with_private_proofs Nat.forRevM._proof_1
port_structural_code private Nat.foldM.loop on_arg 6 with_private_proofs Nat.forM._proof_1
port_structural_code private Nat.foldRevM.loop on_arg 6 with_private_proofs Nat.forRevM._proof_1
port_structural_code private Nat.allM.loop on_arg 5 with_private_proofs Nat.forM._proof_1, Nat.allM._proof_1
port_structural_code private Nat.anyM.loop on_arg 5 with_private_proofs Nat.forM._proof_1

namespace Omega.Nat

universe u v

@[inline, irreducible] public def forM {m : Type → Type v} [Monad m] (n : Nat)
    (f : (i : Nat) → Nat.lt i n → m Unit) : m Unit :=
  _root_.Omega.Nat.forM.loop n f n (Nat.le_refl n)

@[inline, irreducible] public def forRevM {m : Type → Type v} [Monad m] (n : Nat)
    (f : (i : Nat) → Nat.lt i n → m Unit) : m Unit :=
  _root_.Omega.Nat.forRevM.loop n f n (Nat.le_refl n)

@[inline, irreducible] public def foldM {α : Type u} {m : Type u → Type v} [Monad m] (n : Nat)
    (f : (i : Nat) → Nat.lt i n → α → m α) (init : α) : m α :=
  _root_.Omega.Nat.foldM.loop n f n (Nat.le_refl n) init

@[inline, irreducible] public def foldRevM {α : Type u} {m : Type u → Type v} [Monad m] (n : Nat)
    (f : (i : Nat) → Nat.lt i n → α → m α) (init : α) : m α :=
  _root_.Omega.Nat.foldRevM.loop n f n (Nat.le_refl n) init

@[inline, irreducible] public def allM {m : Type → Type v} [Monad m] (n : Nat)
    (p : (i : Nat) → Nat.lt i n → m Bool) : m Bool :=
  _root_.Omega.Nat.allM.loop n p n (Nat.le_refl n)

@[inline, irreducible] public def anyM {m : Type → Type v} [Monad m] (n : Nat)
    (p : (i : Nat) → Nat.lt i n → m Bool) : m Bool :=
  _root_.Omega.Nat.anyM.loop n p n (Nat.le_refl n)

end Omega.Nat

public section
namespace Nat
export _root_.Omega.Nat (allM anyM foldM foldRevM forM forRevM)
end Nat
