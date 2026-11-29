import OmegaBuild.Plan

open Lean

private def check : IO Unit := do
  let searchPath ← searchPathRef.get
  let fixture := `PlannerFixture
  let (out, ()) ← IO.FS.withIsolatedStreams (main [searchPath.toString, fixture.toString])
  let env ← importModules #[{module := fixture}] {}
  let some index := env.getModuleIdx? fixture | throw <| IO.userError "missing fixture"
  let names := env.header.moduleData[index]!.constNames.filter fun name =>
    !name.isInternal && !isPrivateName name
  let expected ← (names.mapM fun name => do
    return Json.mkObj [("name", toJson name.toString), ("module", toJson fixture.toString),
      ("axioms", toJson ((← collectAxioms name).map Name.toString))] : CoreM (Array Json)).toIO'
        {fileName := "<backend planner reference>", fileMap := default} {env}
  let actual ← IO.ofExcept (Json.parse out)
  let expectedReport := Json.mkObj [
    ("mathlibOnly", Json.mkObj [(fixture.toString, toJson #[fixture.toString])]),
    ("declarations", toJson expected)]
  unless actual == expectedReport do
    throw <| IO.userError s!"backend plan differs from independent axiom collection: {actual}"
  let axioms : Name → IO (Array Name) := fun name =>
    (collectAxioms name : CoreM (Array Name)).toIO'
      {fileName := "<backend planner fixture>", fileMap := default} {env}
  let dependencies ← axioms `PlannerFixture.Cycle.second
  unless dependencies.size == 2 &&
      dependencies.any (·.toString.endsWith "PlannerFixture.payload") &&
      dependencies.any (·.toString.endsWith "PlannerFixture.proof") &&
      (← axioms `PlannerFixture.Cycle.first) == dependencies do
    throw <| IO.userError "fixture did not expose the axiom through the constructor cycle"
  unless (← axioms `PlannerFixture.emptyClosure).isEmpty &&
      (← axioms `PlannerFixture.privateDependency).size == 2 &&
      (← axioms `PlannerFixture.hiddenOpaque) == (← axioms `PlannerFixture.privateDependency) &&
      (← axioms `PlannerFixture.extensionality) == #[`propext] &&
      (← axioms `PlannerFixture.chooseCycle).contains `Classical.choice do
    throw <| IO.userError "fixture did not expose the expected axiom edge cases"
  IO.println s!"Backend planner matched all {names.size} fixture declarations in order."

#eval check
