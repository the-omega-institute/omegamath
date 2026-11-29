/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module
prelude
public import OmegaInit.System.Promise
import all OmegaInit.System.ST

namespace Omega.IO

public structure CancelToken where
  private promise : IO.Promise Unit
  private setRef : IO.Ref Bool

public instance : Nonempty CancelToken :=
  Nonempty.rec (motive := fun _ => Nonempty CancelToken)
    (fun promise => Nonempty.rec (motive := fun _ => Nonempty CancelToken)
      (fun ref => ⟨⟨promise, ref⟩⟩) (@ST.instNonemptyRef IO.RealWorld Bool ⟨Bool.false⟩))
    (@IO.instNonemptyPromise Unit ⟨PUnit.unit⟩)

end Omega.IO

port_cancel_method IO.CancelToken.new
port_cancel_method IO.CancelToken.set
port_cancel_method IO.CancelToken.isSet
port_cancel_method IO.CancelToken.onSet
port_private_declaration IO.CancelToken.isSetExport keeping_private_names

set_option allowUnsafeReducibility true in
attribute [irreducible] Omega.IO.CancelToken.noConfusionType Omega.IO.CancelToken.noConfusion
  Omega.IO.CancelToken.casesOn Omega.IO.CancelToken.recOn Omega.IO.CancelToken.ctorIdx
