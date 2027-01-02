import Lake
open Lean (Name modToFilePath)
open Lake DSL System

/-! Lake targets for the checks of the strict library.

`omega-audit` adds this package to the configuration that it generates for the strict build. The
published package does not require it. Every check is done by `omegaAudit`, which the reference
workspace builds first. See `src/OmegaChecks/ModuleRecord.lean` for the records. -/

package omegaTargets

private def strictLibraries : List Name := [`OmegaInit, `OmegaMathlib, `OmegaMath]

private def recordDir (pkg : Package) : FilePath := pkg.buildDir / "records"

/-- The reference workspace and the strict build share the directory of the root package. -/
private def reference (file : FilePath) : FetchM FilePath :=
  return (← getRootPackage).dir / defaultBuildDir / file

private def checker : FetchM (Job FilePath) := do
  inputBinFile (← reference ("bin" / "omegaAudit"))

/-- Replay the declarations of a strict module over the checked environment of its imports. The
trace consists of the stored files of the module, the records of its imports and the checker. -/
module_facet replay (mod : Module) : FilePath := do
  let imports := (← (← mod.imports.fetch).await).filter fun dep => strictLibraries.contains dep.lib.name
  let inputs := (← imports.mapM fun dep => fetch <| dep.facet `replay).push (← checker)
  let records := recordDir mod.pkg
  let record := mod.filePath records "json"
  (← mod.leanArts.fetch).bindM fun arts => do
    newTrace s!"{mod.name}:replay"
    for art in #[some arts.olean, arts.oleanServer?, arts.oleanPrivate?, arts.irSig?, arts.ir?].filterMap id do
      unless art.path.parent == mod.oleanFile.parent do
        error s!"{mod.name} has not been restored to the build directory: {art.path}"
      addTrace art.trace
    (Job.collectArray inputs).mapM fun inputs => do
      let some exe := inputs.back? | error "missing checker"
      buildFileUnlessUpToDate' record do
        proc (quiet := true) {
          cmd := exe.toString
          args := #["--module", mod.pkg.leanLibDir.toString, records.toString, mod.name.toString] ++
            imports.map (·.name.toString)
          env := ← getAugmentedEnv }
      return record

/-- Compare the foundation modules listed in `records/foundations.txt` with the pinned Lean and
Mathlib. A record names the stored files of its module, so the records are the only library input. -/
target interfaces : FilePath := do
  let root ← getRootPackage
  let records := recordDir root
  let names := (← IO.FS.lines (records / "foundations.txt")).map String.toName
  let modules ← names.mapM fun name => do
    let some mod ← findModule? name | error s!"unknown foundation module {name}"
    fetch <| mod.facet `replay
  let inputs := modules ++ #[← inputTextFile (root.dir / defaultManifestFile), ← checker]
  -- The checker loads these modules of the reference workspace while it runs.
  let evidence ← #[`OmegaChecks.Interface.Equations, `OmegaChecks.InitCompiler.ProofRules].mapM fun name =>
    return modToFilePath (← reference ("lib" / "lean")) name "trace"
  let record := records / "interfaces.json"
  (Job.collectArray inputs).mapM fun inputs => do
    let some exe := inputs.back? | error "missing checker"
    addLeanTrace
    for file in evidence do
      let .ok data ← readTraceFile file | error s!"missing interface evidence {file}"
      addPureTrace data.depHash file.toString
    buildFileUnlessUpToDate' record do
      proc {
        cmd := exe.toString
        args := #["--foundations", root.leanLibDir.toString, records.toString, record.toString] ++
          names.map (·.toString)
        env := ← getAugmentedEnv }
    return record
