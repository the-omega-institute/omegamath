import Lean
import OmegaBuild.Commands

open Lean

/-- Imported modules are in dependency order. Keep one import path to the explicit selection. -/
private def mathlibOnlyPaths (env : Environment) : NameMap (List Name) := Id.run do
  let mut paths : NameMap (List Name) := {}
  for owner in env.header.moduleNames, data in env.header.moduleData, i in [:env.header.moduleNames.size] do
    if OmegaBuild.isMathlibOnly env i then
      paths := paths.insert owner [owner]
    else
      for dep in data.imports do
        if let some path := paths.find? dep.module then
          paths := paths.insert owner (owner :: path)
          break
  return paths

private inductive AxiomEntry where
  | active (index : Nat) (contribution : NameSet)
  | complete (axioms : NameSet)
  deriving Inhabited

private structure AxiomState where
  entries : Std.HashMap Name AxiomEntry := {}
  stack : List Name := []
  nextIndex : Nat := 0

private abbrev AxiomM := StateM AxiomState

private def unionAxioms (left right : NameSet) : NameSet :=
  right.foldl (fun acc axiomName => acc.insert axiomName) left

/-- A declaration contributes its own axiom, if any, and the same outgoing
    dependency edges as Lean 4.35's CollectAxioms.collect. Recursor siblings
    are excluded because the collector follows the recursor's type only. -/
private def axiomEdges (env : Kernel.Environment) (name : Name) : NameSet × Array Name := Id.run do
  let some info := env.find? name | return ({}, #[])
  match info with
  | .axiomInfo v => return (({} : NameSet).insert name, v.type.getUsedConstants)
  | .quotInfo _ => return ({}, #[])
  | .inductInfo v => return ({}, v.type.getUsedConstants ++ v.ctors.toArray)
  | _ =>
    let typeDependencies := info.type.getUsedConstants
    let valueDependencies := (info.value? (allowOpaque := true)).map Expr.getUsedConstants
    return ({}, typeDependencies ++ valueDependencies.getD #[])

/-- Tarjan traversal. Publish a reusable result only when the entire strongly
    connected component is complete. The contribution of each member is its
    local axiom and the closed results of edges to completed components. -/
private partial def visitAxioms (env : Kernel.Environment) (name : Name) : AxiomM Nat := do
  let index := (← get).nextIndex
  modify fun s => { s with
    entries := s.entries.insert name (.active index {})
    stack := name :: s.stack
    nextIndex := index + 1 }
  let (localAxioms, dependencies) := axiomEdges env name
  let mut contribution := localAxioms
  let mut lowLink := index
  for dependency in dependencies do
    match (← get).entries[dependency]? with
    | some (.complete axioms) => contribution := unionAxioms contribution axioms
    | some (.active otherIndex _) => lowLink := min lowLink otherIndex
    | none =>
      let childLowLink ← visitAxioms env dependency
      match (← get).entries[dependency]! with
      | .complete axioms => contribution := unionAxioms contribution axioms
      | .active .. => lowLink := min lowLink childLowLink
  if lowLink == index then
    let mut members := []
    let mut stack := (← get).stack
    let mut axioms := contribution
    while let member :: rest := stack do
      stack := rest
      members := member :: members
      if member == name then break
      if let .active _ other := (← get).entries[member]! then
        axioms := unionAxioms axioms other
    modify fun s => { s with
      stack
      entries := members.foldl (fun entries member => entries.insert member (.complete axioms)) s.entries }
  else
    modify fun s => { s with entries := s.entries.insert name (.active index contribution) }
  return lowLink

private def completeAxioms (env : Kernel.Environment) (name : Name) : AxiomM (Array Name) := do
  if !(← get).entries.contains name then
    discard <| visitAxioms env name
  match (← get).entries[name]! with
  | .complete axioms => return axioms.toArray.qsort Name.lt
  | .active .. => panic! s!"incomplete axiom component for {name}"

/-- Report selection and the published declarations of requested Mathlib-only modules. -/
def main (args : List String) : IO Unit := do
  let path :: first :: rest := args | throw <| IO.userError "expected official search path and module names"
  let names := (first :: rest).map String.toName
  searchPathRef.set (System.SearchPath.parse path)
  -- Keep private bodies available and persistent extensions at their initial
  -- state. Lean 4.35's collectAxioms then traverses the private kernel graph.
  let env ← importModules (names.toArray.map fun name => { module := name }) {}
    (loadExts := false) (level := .private)
  let paths := mathlibOnlyPaths env
  let mut reasons := []
  let mut declarations := #[]
  for name in names do
    if let some reason := paths.find? name then
      reasons := (name.toString, toJson (reason.map Name.toString)) :: reasons
      let some idx := env.getModuleIdx? name | throw <| IO.userError s!"missing module {name}"
      for decl in env.header.moduleData[idx]!.constNames do
        unless decl.isInternal || isPrivateName decl do
          declarations := declarations.push (name, decl)
  let kernel := (env.setExporting false).checked.get
  let (rows, _) := (declarations.mapM (m := AxiomM) fun (owner, decl) => do
    let axioms ← completeAxioms kernel decl
    return Json.mkObj [("name", toJson decl.toString), ("module", toJson owner.toString),
      ("axioms", toJson (axioms.map Name.toString))]).run {}
  IO.println (Json.mkObj [("mathlibOnly", Json.mkObj reasons), ("declarations", toJson rows)]).compress
