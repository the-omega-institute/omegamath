module
public import OmegaChecks.InitCompiler.FloatArray
public import OmegaChecks.InitPort.NativeState
import OmegaChecks.InitPort.Translation
import OmegaChecks.InitPort.IndexedNative
import all Lean.Compiler.LCNF.MonoTypes
import all Lean.Compiler.LCNF.ToImpureType

open Lean Compiler.LCNF
namespace OmegaChecks.InitPort.FloatArrayNative

public def wrapper (source strict : Environment) (n : Name) (entry : String) : IO String := do
  let name := n.replacePrefix `Omega .anonymous
  let some ci := source.find? name | throw <| IO.userError s!"missing pinned float array entry {name}"
  let some di := strict.find? n | throw <| IO.userError s!"missing strict float array entry {n}"
  unless di.type == InitKernelPort.translate InitKernelPort.portName ci.type do
    throw <| IO.userError s!"different strict float array signature at {n}"
  IndexedNative.checkDataTypes source strict [`List]
  for t in [`Omega.Float, `Omega.Float.Model, `Omega.UInt64, `Omega.BitVec, `Omega.Fin, `Omega.Array] do
    unless (impureTrivialStructureInfoExt.find? strict t).join.any (·.fieldIdx == 0) do
      throw <| IO.userError s!"unexpected float array element representation in {t}"
  let some (pinned, args, ret, borrows, call) := spec? name
    | throw <| IO.userError s!"unknown float array entry {name}"
  let nat := IR.IRType.tobject
  let flt := IR.IRType.float
  let some (.extern _ upstream actualRet ⟨[.standard `all function]⟩) := IR.findEnvDecl source name
    | throw <| IO.userError s!"missing pinned native float array entry {name}"
  let some (.extern _ actual result ⟨[.standard `all target]⟩) := IR.findEnvDecl strict n
    | throw <| IO.userError s!"missing strict native float array entry {n}"
  let argTypes := if name == `FloatArray.mk then #[nat] else
    args.map fun t => if t == flt || t == .usize then nat else t
  unless function == pinned && upstream.map (·.ty) == args && upstream.map (·.borrow) == borrows &&
      actualRet == ret && target == entry && actual.map (·.ty) == argTypes &&
      actual.map (·.borrow) == borrows && result == (if ret == flt then nat else ret) do
    throw <| IO.userError s!"float array calling convention mismatch at {n}: {actual.map fun a => (a.ty,a.borrow)}"
  let params := (args.zipIdx.filterMap fun (t, i) => if t == .erased then none else some s!"lean_object *a{i}").toList
  return s!"\n#include \"strict_float_array.h\"\nLEAN_EXPORT lean_obj_res {entry}({String.intercalate ", " params}) \{ return {call}; }\n"

end OmegaChecks.InitPort.FloatArrayNative
