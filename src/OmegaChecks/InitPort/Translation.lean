module
public import Lean
public import OmegaChecks.InitCompiler.Translation

open Lean

namespace InitKernelPort

/-- Recover the pinned name, including private declarations in their lexical owner. -/
public def originalName (n : Name) : Name := Id.run do
  if let some user := privateToUserName? n then
    if let some lexical := privatePrefix? n then
      if (`_private.OmegaInit).isPrefixOf lexical && isPrivatePrefix lexical then
        return lexical.replacePrefix `_private.OmegaInit `_private.Init ++ user.replacePrefix `Omega .anonymous
  return n.replacePrefix `Omega .anonymous

/-- Matcher indices and smart-unfolding annotations describe a particular definition body. -/
public def exactDefinition (source : Environment) (target : Kernel.Environment) (name : Name) : Bool := Id.run do
  let some (.defnInfo original) := source.find? name | return false
  let some (.defnInfo installed) := target.find? (portName name) | return false
  return installed.levelParams == original.levelParams && installed.safety == original.safety &&
    installed.type.equal (translate portName original.type) && installed.value.equal (translate portName original.value)

/-- Serialize argument kinds for the congruence theorems emitted at this physical
definition site. Lean's extension exporter needs an environment containing their names. -/
public def congruenceEntries (source strict : Environment) (idx : ModuleIdx) (owner : Name)
    (available : NameSet) (level : OLeanLevel) : IO (Array (Name × Array EnvExtensionEntry)) := do
  let congr := Meta.congrKindsExt
  let mut env := strict.setMainModule owner
  for (name, kinds) in congr.getModuleEntries source idx (level := level) do
    let target := portName name
    if available.contains target then
      env := congr.addEntry (asyncDecl := target) env (target, kinds)
  let some ext := (← persistentEnvExtensionsRef.get).find? (·.name == congr.name)
    | throw <| IO.userError "congruence argument extension unavailable"
  let entries := (ext.exportEntriesFn env (ext.getState env)).get level
  return if entries.isEmpty then #[] else #[(ext.name, entries)]

end InitKernelPort
