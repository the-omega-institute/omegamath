/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
import all OmegaInit.Data.Nat.Bitwise.Lemmas
import all OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Div.Basic
import all OmegaInit.Prelude
import OmegaInit.Meta.Defs
import OmegaInit.Data.ToString.Name
public import OmegaInit.Data.ToString.Basic
import OmegaInit.Data.Format.Instances
import OmegaInit.Data.Format.Macro

port_private_declaration Lean.Syntax.formatInfo._sparseCasesOn_1 by_sparse_cases keeping_private_names
port_private_declaration Lean.Syntax.formatInfo._sparseCasesOn_2 by_sparse_cases keeping_private_names
port_private_declaration Lean.Syntax.formatInfo.match_1 by_constructive_rules keeping_private_names with_native_code
port_private_declaration Lean.Syntax.formatInfo keeping_private_names

namespace Omega.Lean.Syntax
private def renderSource (showInfo : Bool) (info : SourceInfo) (f : Std.Format) : Std.Format :=
  Bool.casesOn (motive := fun _ => Std.Format) showInfo f
    (SourceInfo.casesOn (motive := fun _ => Std.Format) info
      (fun lead pos trail endPos => f!"{repr lead.toString}:{pos}:{f}:{endPos}:{repr trail.toString}")
      (fun pos endPos canonical => Bool.casesOn (motive := fun _ => Std.Format) canonical
        (f!"{pos}:{f}:{endPos}") (f!"{pos}!:{f}:{endPos}"))
      f)

private theorem renderSource_eq (showInfo : Bool) (info : SourceInfo) (f : Std.Format) :
    Eq (formatInfo showInfo info f) (renderSource showInfo info f) :=
  Bool.casesOn (motive := fun b => ∀ i, Eq (formatInfo b i f) (renderSource b i f)) showInfo
    (fun _ => Eq.refl _)
    (fun i => SourceInfo.casesOn (motive := fun t => Eq (formatInfo Bool.true t f) (renderSource Bool.true t f)) i
      (fun _ _ _ _ => Eq.refl _)
      (fun pos endPos canon => Bool.casesOn (motive := fun b =>
        Eq (formatInfo Bool.true (.synthetic pos endPos b) f) (renderSource Bool.true (.synthetic pos endPos b) f)) canon
        (Eq.refl _) (Eq.refl _))
      (Eq.refl _)) info
end Omega.Lean.Syntax

port_pointwise_code private Lean.Syntax.formatInfo using Omega.Lean.Syntax.renderSource_eq
port_private_declaration Lean.Syntax.formatStxAux.match_1 by_constructive_rules keeping_private_names
/- The safe opaque declaration keeps the pinned kernel fallback. The compiler uses
Lean.Syntax.formatStxAux._unsafe_rec as executable code for that declaration. -/
port_partial_definition Lean.Syntax.formatStxAux
port_definition Lean.Syntax.formatStx with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.instToFormat with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.instToString with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.instToFormatTSyntax with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.instToStringTSyntax with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Lean.Syntax.instToFormat Omega.Lean.Syntax.instToString
  Omega.Lean.Syntax.instToFormatTSyntax Omega.Lean.Syntax.instToStringTSyntax
