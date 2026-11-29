module
import Lean
import Lean.Util.ShareCommon

open Lean

/-- Separate allocations let the test observe the sharing performed by the allocator. -/
@[noinline] private def singleton (r : IO.Ref Bool) : IO (List Bool) := do
  return [← r.get]

public unsafe def main (args : List String) : IO Unit := do
  let [lib, dir] := args | throw <| IO.userError "expected the strict library and compiled consumer directory"
  searchPathRef.set [lib, dir]
  let mut imports := #[{module := `ShareCommonConsumer, importAll := true : Import}]
  if ← (System.FilePath.mk dir / "FactoryReadConsumer.olean").pathExists then
    imports := imports.push {module := `FactoryReadConsumer}
  let env ← importModules imports {} (level := .private)
  let b := mkConst `Bool
  let list := mkApp (mkConst `Omega.List [.zero]) b
  let prod := mkApp2 (mkConst `Omega.Prod [.zero, .zero]) list list
  let ty := .forallE `factory (mkConst `Omega.ShareCommon.StateFactory)
    (.forallE `x list (.forallE `y list prod .default) .default) .default
  unless (env.find? `sharePair).any (·.type == ty) do throw <| IO.userError "unexpected sharePair interface"
  let some (.inductInfo bool) := env.find? `Bool | throw <| IO.userError "missing Boolean type"
  unless bool.numParams == 0 && bool.ctors == [`Bool.false, `Bool.true] do
    throw <| IO.userError "unexpected Boolean representation"
  let apply ← IO.ofExcept <| env.evalConst
    (_root_.ShareCommon.StateFactory → List Bool → List Bool → List Bool × List Bool) {} `sharePair
  let some ci := env.find? `customFactory | throw <| IO.userError "missing strict custom factory"
  let .forallE _ unit factoryTy .default := ci.type | throw <| IO.userError "expected a custom factory function"
  unless unit == mkConst `PUnit [.succ .zero] && factoryTy == mkConst `Omega.ShareCommon.StateFactory do
    throw <| IO.userError "unexpected strict custom factory interface"
  let mk ← IO.ofExcept <| env.evalConst (PUnit.{1} → _root_.ShareCommon.StateFactory) {} `customFactory
  let lookup ← if env.contains `Omega.ShareCommon.StateFactory.get then do
    let some d := env.find? `factoryLookup | throw <| IO.userError "missing strict factory read client"
    let object := mkConst `Omega.ShareCommon.Object
    let option := mkApp (mkConst `Omega.Option [0]) object
    let result := mkApp2 (mkConst `Omega.Prod [0, 0]) option option
    let type := [mkConst `Omega.ShareCommon.StateFactory, object, object, object].foldr (fun dom body => .forallE .anonymous dom body .default) result
    unless d.type.eqv type && d.isUnsafe do throw <| IO.userError "incorrect factory lookup type"
    pure (some (← IO.ofExcept (env.evalConst (_root_.ShareCommon.StateFactory →
      _root_.ShareCommon.Object → _root_.ShareCommon.Object → _root_.ShareCommon.Object →
      Option _root_.ShareCommon.Object × Option _root_.ShareCommon.Object) {} `factoryLookup)))
  else pure none
  for factory in [mk PUnit.unit, Lean.ShareCommon.objectFactory, Lean.ShareCommon.persistentObjectFactory] do
    for x in [false, true] do
      for y in [false, true] do
        let a ← singleton (← IO.mkRef x)
        let b ← singleton (← IO.mkRef y)
        if ptrEq a b then throw <| IO.userError "test inputs must occupy separate cells"
        if let some read := lookup then
          let key : _root_.ShareCommon.Object := unsafeCast a
          let query : _root_.ShareCommon.Object := unsafeCast b
          let (sameMap, sameSet) := read factory key query key
          let (map, set) := read factory key query query
          unless sameMap.any (ptrEq query) && sameSet.any (ptrEq key) && map.isNone &&
              set.any (ptrEq key) == (x == y) do
            throw <| IO.userError "incorrect factory reader table lookup"
        let (left, right) := apply factory a b
        unless left == a && right == b && ptrEq left right == (x == y) do
          throw <| IO.userError s!"unexpected sharing of {x} and {y}"
