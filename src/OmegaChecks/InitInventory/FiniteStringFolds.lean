module
import Init.Data.String.Lemmas.Iter
public import Init.Data.String.Iter.Basic
import all Init.Data.Iterators.Consumers.Collect
public import OmegaChecks.InitPort.Translation
public import Init.Data.Iterators.Consumers.Collect
open Std Std.Iterators

namespace OmegaChecks.InitInventory.FiniteStringFolds

@[expose] public def listReference {α β : Type} [Iterator α Id β] [ToString β]
    (it : Iter (α := α) β) [Finite α Id] : List String := it.toStringList

public theorem listAgreement : @listReference =
    (fun {α β : Type} [Iterator α Id β] [ToString β] (it : Iter (α := α) β) [Finite α Id] =>
      List.map toString (Iter.Total.toList ⟨it⟩)) := by
  funext α β iter render it fin
  exact Std.Iter.toList_map

@[expose] public def arrayReference {α β : Type} [Iterator α Id β] [ToString β]
    (it : Iter (α := α) β) [Finite α Id] : Array String := it.toStringArray

public theorem arrayAgreement : @arrayReference =
    (fun {α β : Type} [Iterator α Id β] [ToString β] (it : Iter (α := α) β) [Finite α Id] =>
      Array.map toString (Iter.Total.toArray ⟨it⟩)) := by
  funext α β iter render it fin
  exact Std.Iter.toArray_map

@[expose] public def joinReference {α β : Type} [Iterator α Id β] [ToString β]
    (it : Iter (α := α) β) [Finite α Id] : String := it.joinString

public theorem joinAgreement : @joinReference =
    (fun {α β : Type} [Iterator α Id β] [ToString β] (it : Iter (α := α) β) [Finite α Id] =>
      String.join (List.map toString (Iter.Total.toList ⟨it⟩))) := by
  funext α β iter display it fin
  exact Std.Iter.joinString_eq

@[expose] public def intercalateReference {α β : Type} [Iterator α Id β] [ToString β]
    (s : String.Slice) (it : Iter (α := α) β) [Finite α Id] : String := it.intercalateString s

public theorem intercalateAgreement : @intercalateReference =
    (fun {α β : Type} [Iterator α Id β] [ToString β] (s : String.Slice) (it : Iter (α := α) β)
      [Finite α Id] => s.copy.intercalate (List.map toString (Iter.Total.toList ⟨it⟩))) := by
  funext α β iter display s it fin
  exact Std.Iter.intercalateString_eq

public def owner := `Init.Data.String.Iter.Intercalate

public def ownerFor (helper : Lean.Name) : Lean.Name :=
  if helper == `Std.Iter._finiteToStringList || helper == `Std.Iter._finiteToStringArray then
    `Init.Data.String.Iter.Basic
  else owner

public def agreements : Array (Lean.Name × Lean.Name × Lean.Name) := #[
  (`Std.Iter._finiteToStringList, ``listReference, ``listAgreement),
  (`Std.Iter._finiteToStringArray, ``arrayReference, ``arrayAgreement),
  (`Std.Iter._finiteJoinString, ``joinReference, ``joinAgreement),
  (`Std.Iter._finiteIntercalateString, ``intercalateReference, ``intercalateAgreement)]

/-- The extra final argument of each terminating operator supplies finiteness. -/
public def specialization? : Lean.Name → Option (Lean.Name × Lean.Name × Nat)
  | `Std.Iter.joinString_eq => some (`Std.Iter.joinString, `Std.Iter._finiteJoinString, 5)
  | `Std.Iter.intercalateString_eq => some (`Std.Iter.intercalateString, `Std.Iter._finiteIntercalateString, 6)
  | _ => none

/-- Restore the original operator at each finite call, and let the public official
kernel convert the terminating list consumer back to the pinned expression. -/
public def specializedType? (visible strict : Lean.Environment) (moduleName : Lean.Name)
    (source : Lean.ConstantInfo) (pinned target : Lean.Expr) (missing : Array Lean.Name) :
    Option Lean.Expr := do
  let (op, helper, arity) ← specialization? source.name
  guard <| moduleName == `Init.Data.String.Lemmas.Iter && source.isTheorem &&
    missing.size == 2 && missing.contains (InitKernelPort.portName op) &&
    missing.contains (InitKernelPort.portName `Std.Iter.toList) &&
    visible.getModuleIdxFor? source.name == visible.getModuleIdx? moduleName &&
    (visible.find? source.name).any (fun ci => ci.type.equal source.type)
  let liftedHelper := InitKernelPort.portName helper
  guard <| strict.contains liftedHelper &&
    strict.getModuleIdxFor? liftedHelper == strict.getModuleIdx? (owner.replacePrefix `Init `OmegaInit) &&
    target.getUsedConstants.contains liftedHelper && target.getUsedConstants.contains (InitKernelPort.portName `Std.Iter.Total.toList)
  let natural := InitKernelPort.translate InitKernelPort.originalName target
  let recovered := natural.replace fun call => do
    guard (call.isAppOfArity helper (arity + 1))
    return Lean.mkAppN (Lean.mkConst op call.getAppFn.constLevels!) call.getAppArgs.pop
  guard <| !recovered.equal natural && (Lean.Kernel.check visible {} pinned).isOk &&
    (Lean.Kernel.check visible {} recovered).isOk && Lean.Kernel.isDefEqGuarded visible {} recovered pinned &&
    (Lean.Kernel.check strict {} target).isOk
  return target

end OmegaChecks.InitInventory.FiniteStringFolds
