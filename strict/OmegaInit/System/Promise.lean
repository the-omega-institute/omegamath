/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner
-/
module
prelude
public import OmegaInit.System.IO

port_handle_model IO.PromisePointed

namespace Omega.IO
public structure Promise (α : Type) : Type where
  private prom : PromisePointed.type
  private h : Nonempty α

public instance [s : Nonempty α] : Nonempty (Promise α) :=
  ⟨⟨Promise.logicalToken.snd, s⟩⟩
end Omega.IO

port_handle_model IO.Promise.new

namespace Omega.IO
@[extern "omega_io_promise_resolve"]
public opaque Promise.resolve (value : α) (promise : @& Promise α) : BaseIO Unit :=
  ST.pure PUnit.unit

@[extern "lean_io_promise_result_opt"]
public opaque Promise.result? (promise : @& Promise α) : Task (Option α) :=
  Task.pure Option.none

/- Open: applying the private Option.getOrBlock! to none would select an element
of any nonempty type. For Promise.result!, the same private handle pairs with
any witness h : Nonempty α. Reading (IO.Promise.result! ⟨Promise.logicalToken.snd, h⟩).get
would therefore select an α from h, which requires choice. -/
end Omega.IO

port_definition IO.Promise.resultD with_native_code
port_definition IO.Promise.isResolved with_native_code with_pinned_visibility

set_option allowUnsafeReducibility true in
attribute [irreducible] Omega.IO.Promise.noConfusionType Omega.IO.Promise.noConfusion
  Omega.IO.Promise.casesOn Omega.IO.Promise.recOn Omega.IO.Promise.ctorIdx
