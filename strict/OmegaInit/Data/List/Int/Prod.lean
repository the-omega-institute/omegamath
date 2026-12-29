/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Int.Lemmas
public import OmegaInit.Data.Int.Pow
public import OmegaInit.Data.List.Basic

/- The isolated prelude accepts `Omega.HPow.hPow a n` with an inferred natural
exponent. The infix `^` belongs to Init.Notation. Hosted clients that need it
for Omega.Int can use `local infixr:80 " ^ " => Omega.HPow.hPow`. -/
namespace Omega.List

private theorem proveReplicateProd {n : Nat} {a : Int} :
    Eq (prod (replicate n a)) (Int.pow a n) :=
  Nat.rec (motive := fun k => Eq (prod (replicate k a)) (Int.pow a k))
    (Int.pow_zero a).symm
    (fun k ih => (congrArg (Int.mul a) ih).trans
      ((Int.mul_comm a (Int.pow a k)).trans (Int.pow_succ a k).symm)) n

private theorem proveAppendProd {l₁ l₂ : List Int} :
    Eq (prod (List.append l₁ l₂)) (Int.mul (prod l₁) (prod l₂)) := prod_append

private theorem proveReverseProd (xs : List Int) : Eq (prod (reverse xs)) (prod xs) := prod_reverse xs

end Omega.List

port_proof List.prod_replicate_int using Omega.List.proveReplicateProd
port_proof List.prod_append_int using Omega.List.proveAppendProd
port_proof List.prod_reverse_int using Omega.List.proveReverseProd

attribute [simp] Omega.List.prod_replicate_int
