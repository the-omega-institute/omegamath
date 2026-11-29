module
public import Lean
import all Lean.Compiler.LCNF.MonoTypes
import all Lean.Compiler.LCNF.ToImpureType

open Lean Compiler.LCNF
namespace OmegaChecks.InitPort.FloatArrayNative

/-- Keep the public list field in slot zero. A distinct heap cell carries the runtime
identity, capacity, and linearity of each FloatArray, including empty arrays. -/
public def prepareLayout : CoreM Unit := do
  modifyEnv fun env =>
    impureTrivialStructureInfoExt.insert (trivialStructureInfoExt.insert env `Omega.FloatArray none) `Omega.FloatArray none

public def finishLayout : CoreM Unit := do
  let name := `Omega.FloatArray.mk
  let some l := ctorLayoutExt.find? (← getEnv) name | throwError "missing strict FloatArray constructor"
  let #[.object 0 _] := l.fieldInfo | throwError "unexpected strict FloatArray field"
  unless l.ctorInfo.size == 1 && l.ctorInfo.ssize == 0 && l.ctorInfo.usize == 0 && l.ctorInfo.cidx == 0 do
    throwError "unexpected strict FloatArray constructor layout"
  -- The compiler knows the whole allocation footprint when considering constructor reuse.
  modifyEnv fun env => ctorLayoutExt.insert env name {l with ctorInfo := {l.ctorInfo with usize := 2, ssize := 1}}

public def operations := [`FloatArray.mk, `FloatArray.emptyWithCapacity, `FloatArray.push,
  `FloatArray.get!, `FloatArray.set!, `FloatArray.set, `FloatArray.uset,
  `FloatArray.markLinear, `FloatArray.propagateMark]

public def boxed (env : Environment) : Bool :=
  (ctorLayoutExt.find? env `Omega.FloatArray.mk).any fun l =>
    l.ctorInfo.size == 1 && l.ctorInfo.usize == 2 && l.ctorInfo.ssize == 1

/-- Pinned symbol, argument types and borrowing, result, and strict C implementation. -/
public def spec? (name : Name) : Option (String × Array IR.IRType × IR.IRType × Array Bool × String) := do
  let obj := IR.IRType.object
  let nat := IR.IRType.tobject
  let flt := IR.IRType.float
  match name with
    | `FloatArray.mk => pure ("lean_float_array_mk", #[obj], obj, #[false], "omega_float_array_wrap_list(a0)")
    | `FloatArray.emptyWithCapacity => pure ("lean_mk_empty_float_array", #[nat], obj, #[true], "omega_float_array_empty(a0)")
    | `FloatArray.get! => pure ("lean_float_array_get", #[obj,nat], flt, #[true,true], "omega_float_list_get(lean_ctor_get(a0, 0), a1)")
    | `FloatArray.set! => pure ("lean_float_array_set", #[obj,nat,flt], obj, #[false,true,false], "omega_float_array_set(a0, a1, a2)")
    | `FloatArray.set => pure ("lean_float_array_fset", #[obj,nat,flt,.erased], obj, #[false,true,false,false], "omega_float_array_set(a0, a1, a2)")
    | `FloatArray.uset => pure ("lean_float_array_uset", #[obj,.usize,flt,.erased], obj, #[false,false,false,false], "omega_float_array_uset(a0, a1, a2)")
    | `FloatArray.push => pure ("lean_float_array_push", #[obj,flt], obj, #[false,false], "omega_float_array_push(a0, a1)")
    | `FloatArray.markLinear => pure ("lean_sarray_mark_linear", #[obj], obj, #[false], "omega_float_array_mark(a0)")
    | `FloatArray.propagateMark => pure ("lean_sarray_propagate_mark", #[obj,obj], obj, #[true,false], "omega_float_array_propagate(a0, a1)")
    | _ => none

end OmegaChecks.InitPort.FloatArrayNative
