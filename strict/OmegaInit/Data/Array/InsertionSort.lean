/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Array.Basic

port_structural_code private Array.insertionSort.swapLoop on_arg 4
port_structural_code private Array.insertionSort.traverse on_arg 5 using
  fun {α} lt xs i fuel => @Omega.Nat.casesOn (fun _ => Omega.Array α) fuel xs (fun n =>
      @Omega.dite _ (Omega.Nat.lt i xs.size) (Omega.Nat.decLt i xs.size)
        (fun h => Omega.Array.insertionSort.traverse lt (Omega.Array.insertionSort.swapLoop lt xs i h)
          (Omega.Nat.succ i) n) (fun _ => xs))
port_definition Array.insertionSort._auto_1
namespace Omega.Array
@[inline, irreducible] public def insertionSort {α : Type u} (xs : Omega.Array α)
    (lt : _root_.autoParam (α → α → Omega.Bool) _root_.OmegaChecks.InitCompiler.HostedLexDefault.tactic) : Omega.Array α :=
  insertionSort.traverse lt xs Omega.Nat.zero xs.size
end Omega.Array
