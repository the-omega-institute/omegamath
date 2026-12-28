module
public import Init.System.ST
import Lean.Compiler.IR.CompilerM
import Lean.Elab.Command
meta import Lean.Elab.Command

namespace OmegaChecks.InitBoundaries.ReferenceReadErasure

/-! Each client uses a hypothetical safe replacement at its full official type.
The ordinary public reference constructor admits either singleton Boolean payload at a
fixed address. The returned subtype forces its bit even when the underlying address and
thread state are fixed. Lean erases the bit from each native call.
This constrains total safe executable candidates. The three official readers have unsafe
implementations, and their original safety level remains open. -/

private abbrev Bit (v : Bool) := {x : Bool // x = v}

public def observePrim (read : type_of% @ST.Prim.Ref.take) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : Bool :=
  (read (σ := Unit) (α := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ world).val.val

public def observeTake (read : type_of% @ST.Ref.take) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : Bool :=
  (read (m := ST Unit) (σ := Unit) (α := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ world).val.val

public def observeModify (read : type_of% @ST.Prim.Ref.modifyGetUnsafe) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : Bool :=
  (read (σ := Unit) (α := Bit v) (β := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ (fun x => (x, x)) world).val.val

public theorem primValue (read : type_of% @ST.Prim.Ref.take) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : observePrim read v r world = v :=
  (read (σ := Unit) (α := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ world).val.property

public theorem takeValue (read : type_of% @ST.Ref.take) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : observeTake read v r world = v :=
  (read (m := ST Unit) (σ := Unit) (α := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ world).val.property

public theorem modifyValue (read : type_of% @ST.Prim.Ref.modifyGetUnsafe) (v : Bool)
    (r : ST.RefPointed.type) (world : Void Unit) : observeModify read v r world = v :=
  (read (σ := Unit) (α := Bit v) (β := Bit v) ⟨r, ⟨⟨v, rfl⟩⟩⟩ (fun x => (x, x)) world).val.property

public def witnesses : Array (Lean.Name × Lean.Name × Lean.Name) := #[
  (``ST.Prim.Ref.take, ``observePrim, ``primValue),
  (``ST.Ref.take, ``observeTake, ``takeValue),
  (``ST.Prim.Ref.modifyGetUnsafe, ``observeModify, ``modifyValue)]

open Lean in
run_cmd
  let env ← getEnv
  for (original, client, _) in witnesses do
    unless (env.find? original).any (·.isUnsafe) && (IR.findEnvDecl env original).isSome do
      throwError "missing the pinned unsafe executable {original}"
    let some (.fdecl _ #[candidate, bit, address, world] .uint8
      (.vdecl boxed .tobject (.fap worker #[.var f, .var r, .erased])
        (.vdecl value .uint8 (.unbox source) (.dec consumed _ _ _ (.ret (.var result))))) _) :=
      IR.findEnvDecl env client | throwError "unexpected native reference observer {client}"
    unless bit.ty == .uint8 && world.ty == .void && candidate.x == f && address.x == r &&
        worker == client.str "_redArg" && source == boxed && consumed == boxed && result == value do
      throwError "native reference observer {client} must return the same worker's result for either bit"

end OmegaChecks.InitBoundaries.ReferenceReadErasure
