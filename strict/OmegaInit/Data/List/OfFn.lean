/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Fin.Fold
public import OmegaInit.Data.List.Basic

port_definition List.ofFn with_native_code

/- Open: List.ofFnM_succ_last and List.ofFnM_add retain arbitrary monadic
effects. FiniteSequence.lastEquivalence characterizes the former by structural
recursion on the prefix length. Under that characterization,
FiniteSequence.additionEquivalence reduces addition to concatenation of the two
recursive computations. The final step at length one is constructive for every
lawful monad (FiniteSequence.lastAtZero). -/
