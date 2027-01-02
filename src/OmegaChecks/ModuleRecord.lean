import Lean
import OmegaChecks.AuditCache
import OmegaChecks.InitPort.NativeQuot
import OmegaChecks.InitPort.UnsafeRuntime
import OmegaChecks.StoredData

/-!
# Records of checked modules

Lake runs the kernel replay module by module. Each run writes a record. It names the files of the
module, the program that checked them and the records of the direct imports.

A module is replayed over the *stored* constants of its imports. The induction along the imports
therefore needs one fact at every step: the constants that a later module sees are the constants
that the kernel accepted. Later modules take these constants from the private part of a module, so
each replay compares that part with the kernel. Every constant in it must equal the one that the
kernel made, with the theorem copies checked apart, and every constant that the kernel added must be
in it. In the other parts only the lists of names and the support of quotients are checked. Comparing
names is not enough, since the kernel makes its own recursors and its own description of an
inductive type.

The files must also stay the same. A check takes the digests before it loads anything, follows the
records of all modules below its imports, compares them with the files and takes its own digests
again after the replay. `checkLibrary` finally compares every record with the files on disk.

What remains trusted: Lean's kernel and loader, this program, and that no other process puts other
files in place of the module or an import between the digest and the load that follows it, and the
first ones back before the final comparison. The kernel also relies on the hash and the flags that
Lean stores in every expression, for example the flag for universe parameters. `StoredData` computes
them again before the replay. The memory layout of the objects in a compiled file stays trusted.
-/

open Lean

namespace OmegaChecks.ModuleRecord

def isStrict (name : Name) : Bool :=
  [`OmegaInit, `OmegaMathlib, `OmegaMath].contains name.getRoot

/-- Strict modules import only strict modules of their own layer or of a lower one. -/
def checkLayer (owner : Name) (imports : Array Import) : IO Unit := do
  let allowed := if owner.getRoot == `OmegaInit then [`OmegaInit]
    else if owner.getRoot == `OmegaMathlib then [`OmegaInit, `OmegaMathlib]
    else [`OmegaInit, `OmegaMathlib, `OmegaMath]
  for dep in imports do
    unless allowed.contains dep.module.getRoot do
      throw <| IO.userError s!"forbidden strict import: {owner} imports {dep.module}"

/-- Axioms, partial functions and unsafe declarations outside the pinned runtime interface. -/
def inadmissible (info : ConstantInfo) : Bool :=
  (info.isUnsafe && !InitPort.UnsafeRuntime.isOriginal info true) || info.isPartial || info.isAxiom

structure Record where
  checker : String
  module : Name
  files : Array (String × String)
  imports : Array (Name × String)
  declarations : Nat
  deriving BEq, ToJson, FromJson

/-- Lean's 64-bit hash of a byte array. It has to notice that a file changed. For the ten thousand
files of the library the chance that some changed file keeps its digest is below 10^-15. It does not
resist files that were made to collide. Such files would have to come from the checkout itself, from
an archive or from the compiler cache. CI takes archives only from successful checks of `dev` and
from published releases. -/
def digestOf (data : ByteArray) : String := toString (hash data)

def digest (file : System.FilePath) : IO String := return digestOf (← IO.FS.readBinFile file)

def checker : IO String := do digest (← IO.appPath)

def path (records : System.FilePath) (name : Name) : System.FilePath :=
  modToFilePath records name "json"

private def fileDigests (name : Name) : IO (Array (String × String)) := do
  (← AuditCache.parts name).mapM fun (ext, file) => return (ext, ← digest file)

/-- The record that a successful check of the current files produces. -/
private def describe (records : System.FilePath) (checker : String) (name : Name) (data : ModuleData) : IO Record := do
  return {
    checker, module := name, files := ← fileDigests name
    imports := ← data.imports.mapM fun dep => return (dep.module, ← digest (path records dep.module))
    declarations := data.constNames.size }

def write (file : System.FilePath) [ToJson α] (record : α) : IO Unit := do
  if let some dir := file.parent then IO.FS.createDirAll dir
  IO.FS.writeFile file ((toJson record).compress ++ "\n")

private def parse [FromJson α] (data : ByteArray) : IO α := do
  let some text := String.fromUTF8? data | throw <| IO.userError "a record is not valid text"
  IO.ofExcept (Json.parse text >>= fromJson?)

/-- Follow the records from `modules` down. Each must be the record that its importer names and a
product of this checker, and its module must still have the files that it describes. -/
private def checkRecords (records : System.FilePath) (checker : String) (modules : Array (Name × String)) : IO Unit := do
  let mut seen : Std.HashMap Name String := {}
  let mut pending := modules
  repeat
    let some (name, named) := pending.back? | break
    pending := pending.pop
    if seen[name]? == some named then continue
    let data ← IO.FS.readBinFile (path records name)
    let current := digestOf data
    unless current == named do throw <| IO.userError s!"the record of {name} is not the one that its importer names"
    let record : Record ← parse data
    unless record.checker == checker do throw <| IO.userError s!"another program made the record of {name}"
    unless record.files == (← fileDigests name) do
      throw <| IO.userError s!"the record of {name} does not describe its current files"
    seen := seen.insert name current
    pending := pending ++ record.imports

/-- Does the proof of a theorem copy use the name of the theorem, directly or through the other
declarations of the module? The library would then contain no order in which to check them. A cycle
through the copies of several modules is left to the replay of the whole library. -/
private def dependsOnItself (stored : Std.HashMap Name ConstantInfo) (copy : TheoremVal) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut pending := copy.value.getUsedConstants.toList
  repeat
    let name :: rest := pending | break
    pending := rest
    if name == copy.name then return true
    if seen.contains name then continue
    seen := seen.insert name
    if let some info := stored[name]? then pending := info.getUsedConstantsAsSet.toList ++ pending
  return false

/-- Replay the constants of a module over the checked imports and compare the result with what the
module stores. Two modules may both contain a theorem that Lean generated on demand. Lean accepts
the second copy by its statement, so check its proof separately. -/
private def replay (imports : Kernel.Environment) (data : ModuleData) : IO Unit := do
  let mut constants := {}
  let mut copies := #[]
  for info in data.constants do
    match imports.find? info.name with
    | none => constants := constants.insert info.name info
    | some first =>
      let (.thmInfo old, .thmInfo new) := (first, info)
        | throw <| IO.userError s!"{info.name} is already declared by an import"
      unless old.type == new.type && old.levelParams == new.levelParams && old.all == new.all do
        throw <| IO.userError s!"{info.name} differs from the theorem declared by an import"
      copies := copies.push new
  let env ← InitPort.UnsafeRuntime.replay constants (some imports)
  for (name, info) in constants do
    unless env.find? name == some info do
      throw <| IO.userError s!"the kernel replay did not make the stored declaration {name}"
  -- The first map holds the constants of the imports, the second one the additions.
  for (name, _) in env.constants.map₂.toList do
    unless constants.contains name do
      throw <| IO.userError s!"the module does not store {name}, which the kernel replay made"
  let stored := copies.foldl (init := constants) fun stored copy => stored.insert copy.name (.thmInfo copy)
  for copy in copies do
    if dependsOnItself stored copy then
      throw <| IO.userError s!"the copy of '{copy.name}' depends on itself"
    let name := copy.name ++ `_copy
    if let .error e := env.addDeclCore 0 0 (.thmDecl {copy with name, all := [name]}) none then
      throw <| IO.userError s!"while replaying the copy of '{copy.name}':\n{← (e.toMessageData {}).toString}"

/-- Check the stored files of one module. `imports` lists the modules that already have a record. -/
def check (records : System.FilePath) (name : Name) (imports : Array Name) : IO Record := do
  let digests ← fileDigests name
  let files ← AuditCache.parts name
  let levels := (files.filter (·.1.startsWith "olean")).map (·.2)
  let load := fun files => return (← readModuleDataParts files).map (·.1)
  let some main := (← load (levels.extract 0 1)).back? | throw <| IO.userError s!"missing compiled module {name}"
  let parts ← if main.isModule then load levels else pure #[main]
  let data := parts.back?.getD main
  IO.ofExcept (StoredData.check name parts)
  checkLayer name data.imports
  for part in parts do
    unless part.constNames == part.constants.map (·.name) do
      throw <| IO.userError s!"the stored names of {name} differ from its declarations"
  for dep in data.imports do
    unless imports.contains dep.module do
      throw <| IO.userError s!"{name} imports {dep.module}, which has no record"
  if name == `OmegaInit.Prelude then
    InitPort.NativeQuot.checkSupport (← importModules #[{module := name}] {})
    InitPort.NativeQuot.checkSupport (← importModules #[{module := name}] {} (level := .server)) .exported
  else
    for part in parts do InitPort.NativeQuot.checkForeign name part
  for info in data.constants do
    if inadmissible info then throw <| IO.userError s!"inadmissible declaration {info.name}"
    -- The interface check covers the names of the two lower layers.
    unless ModuleSurface.isBasis name || isPrivateName info.name || info.name.isInternal ||
        info.name.getRoot == `Omega do
      throw <| IO.userError s!"public name outside Omega: {info.name} in {name}"
  let checker ← checker
  let record := {← describe records checker name data with files := digests}
  checkRecords records checker record.imports
  let env ← if data.imports.isEmpty then mkEmptyEnvironment
    else importModules (data.imports.map fun dep => {module := dep.module}) {}
  replay env.toKernelEnv data
  unless (← describe records checker name data) == record do
    throw <| IO.userError s!"the files of {name} or the records of its imports changed during the replay"
  return record

/-- The record of one comparison of foundation modules, given by their records, with Lean and the
Mathlib that `manifest` pins. -/
structure Interfaces where
  checker : String
  lean : String
  manifest : String
  modules : Array (Name × String)
  deriving BEq, ToJson, FromJson

private def describeInterfaces (records : System.FilePath) (modules : Array Name) : IO Interfaces := do
  return {
    checker := ← checker, lean := versionString
    manifest := ← digest ((← ModuleSurface.checkoutRoot) / "checks/mathlib/lake-manifest.json")
    modules := ← (modules.qsort Name.lt).mapM fun name => return (name, ← digest (path records name)) }

/-- Run a comparison between two looks at the files that it is about. -/
def compareInterfaces (records : System.FilePath) (modules : Array Name) (compare : IO Unit) : IO Interfaces := do
  let record ← describeInterfaces records modules
  checkRecords records record.checker record.modules
  compare
  unless (← describeInterfaces records modules) == record do
    throw <| IO.userError "the records of the foundation modules changed during the interface comparison"
  return record

/-- Import the roots together and require a current record for each module in their closure. -/
def checkLibrary (records interfaces : System.FilePath) (roots : Array Name) (expected : List String) : IO Unit := do
  let env ← importModules (roots.map fun name => {module := name}) {}
  let actual := env.allImportedModuleNames
  unless (actual.toList.map Name.toString).mergeSort == expected.mergeSort do
    throw <| IO.userError s!"module closure differs: found {actual}, expected {expected}"
  let checker ← checker
  for name in actual, data in env.header.moduleData do
    unless (← parse (← IO.FS.readBinFile (path records name))) == (← describe records checker name data) do
      throw <| IO.userError s!"the record of {name} does not describe its current files"
  let foundations := actual.filter (·.getRoot != `OmegaMath)
  unless foundations.isEmpty do
    let compared : Interfaces ← parse (← IO.FS.readBinFile interfaces)
    let names := compared.modules.map (·.1)
    unless foundations.all names.contains && compared == (← describeInterfaces records names) do
      throw <| IO.userError "the interface record does not describe the current foundation modules"
  let count := env.constants.map₂.foldl (fun n _ _ => n + 1) env.constants.map₁.size
  IO.println s!"Omega: {actual.size} modules, {count} declarations, zero axioms, kernel replay verified"

end OmegaChecks.ModuleRecord
