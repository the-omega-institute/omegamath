/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Range.Polymorphic.Instances
public import OmegaInit.Data.Nat.Basic
import OmegaInit.Data.Nat.Lemmas

port_definition Std.PRange.instUpwardEnumerableNat with_native_code
attribute [instance] Omega.Std.PRange.instUpwardEnumerableNat
port_definition Std.PRange.instLeast?Nat with_native_code
attribute [instance] Omega.Std.PRange.instLeast?Nat

public theorem Omega.Std.PRange.instInfinitelyUpwardEnumerableNat :
    InfinitelyUpwardEnumerable Nat :=
  @InfinitelyUpwardEnumerable.mk Nat instUpwardEnumerableNat (fun _ => Omega.rfl)

public section
namespace Omega.Std.PRange
theorem instLawfulUpwardEnumerableNat : LawfulUpwardEnumerable Nat :=
  LawfulUpwardEnumerable.mk (fun a _ h eq => h.elim (fun n hn =>
    have same := (congrArg (fun x => Option.getD x a) hn).trans eq.symm
    have positive : Eq (Nat.succ n) Nat.zero := Nat.add_left_cancel same
    Nat.succ_ne_zero _ positive)) (fun _ => Omega.rfl) (fun _ _ => Omega.rfl)
end Omega.Std.PRange

attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableNat
attribute [instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableNat

port_definition Std.PRange.instHasSizeNat with_native_code
attribute [instance] Omega.Std.PRange.instHasSizeNat
port_definition Std.PRange.instHasSizeNat_1 with_native_code
attribute [instance] Omega.Std.PRange.instHasSizeNat_1

port_definition Std.instHasRcoIntersectionNat_5 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_2 with_native_code keeping_private_names with_pinned_visibility


port_definition Std.instHasRcoIntersectionNat_6 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_3 with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.Std.instHasRcoIntersectionNat_2
attribute [instance] Omega.Std.instHasRcoIntersectionNat_3
attribute [instance] Omega.Std.instHasRcoIntersectionNat_5
attribute [instance] Omega.Std.instHasRcoIntersectionNat_6
