/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro, Chad Sharp
-/
module
prelude
public import OmegaInit.Data.List.Scan.Basic

port_proof Id.run.eq_1 by_reflexivity

/- Open at the unrestricted lawful-monad type. List.scanlM_cons implies dependent
function extensionality. List.scanrM_concat is equivalent to transporting the
initial state through an arbitrary first effect. List.scanrM_reverse and
List.scanrM_eq_scanlM_reverse imply one another. For a singleton input the
conversion holds for every lawful monad. Two inputs already require double
reversal after an arbitrary effect followed by a dependent effect, as shown by
Scan.singletonConversion and Scan.twoEffectsOfConversion. All four hold when binding
respects pointwise equality of continuations, including Option and Except.
See OmegaChecks.InitBoundaries.Scan and TransformerLaws.MapAfterBind.funextFromScanlCons. -/
