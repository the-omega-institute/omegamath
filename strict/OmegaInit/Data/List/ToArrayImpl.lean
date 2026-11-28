/-
Copyright (c) 2024 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module
prelude
public import OmegaInit.Prelude
import OmegaInit.Data.List.Basic

port_private_declaration List.toArrayAux.match_1
port_definition List.toArrayAux._f
namespace Omega.List

public noncomputable def toArrayAux {α : Type u} : List α → Array α → Array α :=
  fun as acc => List.brecOn (motive := fun _ => Array α → Array α) as toArrayAux._f acc

attribute [irreducible] toArrayAux

end Omega.List

port_structural_code List.toArrayAux on_arg 2
port_definition List.toArrayImpl with_native_code
