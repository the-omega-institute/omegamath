/-
Copyright (c) 2022 Henrik Böving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import OmegaInit.Prelude
import OmegaInit.Data.Fin.Log2
import OmegaInit.Data.Nat.Log2
import OmegaInit.Data.UInt.BasicAux

namespace Omega

/- The pinned native entry points hide the finite logarithm from callers. -/
@[irreducible, noinline] public def UInt8.log2 (a : UInt8) : UInt8 := ⟨⟨Fin.log2 (UInt8.toFin a)⟩⟩

@[irreducible, noinline] public def UInt16.log2 (a : UInt16) : UInt16 := ⟨⟨Fin.log2 (UInt16.toFin a)⟩⟩

@[irreducible, noinline] public def UInt32.log2 (a : UInt32) : UInt32 := ⟨⟨Fin.log2 (UInt32.toFin a)⟩⟩

@[irreducible, noinline] public def UInt64.log2 (a : UInt64) : UInt64 := ⟨⟨Fin.log2 (UInt64.toFin a)⟩⟩

@[irreducible, noinline] public def USize.log2 (a : USize) : USize := ⟨⟨Fin.log2 (USize.toFin a)⟩⟩

end Omega
