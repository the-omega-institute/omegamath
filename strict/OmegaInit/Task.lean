/-
Copyright (c) 2025 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich

Additional `Task` definitions.
-/
module
prelude
public import OmegaInit.Core
import OmegaInit.Data.List.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Prelude

port_private_declaration Task.mapList._sparseCasesOn_1 keeping_private_names
port_private_declaration Task.mapList.match_1 keeping_private_names
port_private_declaration Task.mapList.go._f keeping_private_names
/- The pinned partial _unsafe_rec is compiler-only. The strict kernel checks the native
constructor equations against the total mapList.go. -/
port_structural_code private Task.mapList.go on_arg 6 using
  fun {_ β} f prio sync tasks acc =>
    Omega.List.casesOn (motive := fun _ => Omega.Task β) tasks
      (Omega.ite (Omega.Eq sync Omega.Bool.true)
        (Omega.Task.pure (f (Omega.List.reverse acc)))
        (Omega.Task.spawn (fun _ => f (Omega.List.reverse acc)) prio))
      (fun task tail => Omega.List.casesOn (motive := fun _ => Omega.Task β) tail
        (Omega.Task.map (fun x => f (Omega.List.reverse (Omega.List.cons x acc))) task prio sync)
        (fun t ts => Omega.Task.bind task
          (fun x => Omega.Task.mapList.go f prio sync (Omega.List.cons t ts) (Omega.List.cons x acc)) prio sync)) keeping_private_names

port_private_declaration Task.mapList.go._sunfold keeping_private_names

namespace Omega.Task

@[irreducible] public def mapList {α : Type u} {β : Type v} (f : List α → β) (tasks : List (Task α))
    (prio := Priority.default) (sync := Bool.false) : Task β :=
  mapList.go f prio sync tasks List.nil

end Omega.Task

namespace Task
export _root_.Omega.Task (mapList)
end Task
