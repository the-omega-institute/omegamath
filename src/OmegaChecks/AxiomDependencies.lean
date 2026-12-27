import Lean

open Lean

namespace OmegaChecks

/-- The constants that `Lean.collectAxioms` visits next from one declaration. -/
private def axiomReferences (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The sorted axioms under each root, as `Lean.collectAxioms` reports them.

An environment imported without extension state has no stored axiom lists, so
`collectAxioms` walks the whole closure again for every name. This walks the closure once
and then follows the references backwards from each axiom. -/
def axiomDependencies (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut axioms := #[]
  let mut pending := roots
  while let some name := pending.back? do
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if let some (.axiomInfo _) := env.checked.get.find? name then axioms := axioms.push name
      for dep in axiomReferences env name do
        users := users.insert dep ((users.getD dep #[]).push name)
        pending := pending.push dep
  let mut found : Std.HashMap Name (Array Name) := {}
  for ax in axioms.qsort Name.lt do
    let mut reached : Std.HashSet Name := {}
    pending := #[ax]
    while let some name := pending.back? do
      pending := pending.pop
      unless reached.contains name do
        reached := reached.insert name
        found := found.insert name ((found.getD name #[]).push ax)
        pending := pending ++ users.getD name #[]
  return found

run_meta do
  let names := #[``Nat.add_comm, ``funext, ``propext, ``Classical.em, ``Classical.choice, ``Quot.lift,
    ``List, ``List.cons, ``List.rec, ``Lean.Json, ``Array.foldl_push, ``Nat.lt_irrefl]
  let found := axiomDependencies (← getEnv) (names.push ``Lean.Json.arr)
  for name in names do
    let expected ← collectAxioms name
    unless found.getD name #[] == expected do
      throwError "{name} depends on {expected}, but the shared walk found {found.getD name #[]}"
  unless (found.getD ``Classical.em #[]).size == 3 && (found.getD ``Nat.add_comm #[]).isEmpty do
    throwError "the axiom samples no longer cover both outcomes"
  -- This constructor refers back to its type. Lean's stored list for it is empty, while a walk
  -- that starts at the constructor reaches every axiom under the type.
  unless !(found.getD ``Lean.Json #[]).isEmpty && found[``Lean.Json.arr]? == found[``Lean.Json]? do
    throwError "a recursive constructor lost the axioms of its type"

end OmegaChecks
