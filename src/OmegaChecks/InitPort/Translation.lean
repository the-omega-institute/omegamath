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

end InitKernelPort
