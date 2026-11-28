module
import Lean

open Lean

public unsafe def main (args : List String) : IO Unit := do
  let [lib] := args | throw <| IO.userError "expected strict library"
  searchPathRef.set [lib]
  let env ← importModules #[{module := `OmegaInit.Data.Nat.Lemmas, importAll := true}] {} (level := .private)
  let run (name : Name) (all : Bool) (n : Nat) (f : Nat → Bool) := do
    let fn ← IO.ofExcept <| env.evalConst ((n : Nat) → ((i : Nat) → i < n → Bool) → Bool) {} name
    let visited ← IO.mkRef #[]
    let actual := fn n fun i _ => unsafeBaseIO do
      visited.modify (·.push i)
      return f i
    let expected := if all then (List.range n).all f else (List.range n).any f
    unless actual == expected do throw <| IO.userError s!"wrong result for {name}"
    let matchesAll := (List.range n).takeWhile (fun i => f i == all)
    let calls := (List.range n).take (min n (matchesAll.length + 1))
    unless (← visited.get) == calls.toArray do
      throw <| IO.userError s!"wrong call sequence for {name}: {← visited.get} vs {calls}"
  for (name, all) in [(`Omega.Nat.allLTTR,true), (`Omega.Nat.anyLTTR,false)] do
    for n in [0,1,13,1000] do
      for f in [fun _ => true, fun _ => false, fun i => i == n / 2, fun i => i != n / 2] do
        run name all n f
  IO.println "32 strict IR short-circuit and result cases passed"
