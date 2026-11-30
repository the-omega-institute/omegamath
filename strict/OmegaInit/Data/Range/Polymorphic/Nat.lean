/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Nat.MinMax
public import OmegaInit.Data.Range.Polymorphic.Instances
public import OmegaInit.Data.Nat.Basic
import OmegaInit.Data.Nat.Lemmas

port_definition Std.PRange.instUpwardEnumerableNat with_native_code
attribute [local instance] Omega.Std.PRange.instUpwardEnumerableNat
port_definition Std.PRange.instLeast?Nat with_native_code
attribute [local instance] Omega.Std.PRange.instLeast?Nat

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

attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableNat
attribute [local instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableNat

port_definition Std.PRange.instHasSizeNat with_native_code
attribute [local instance] Omega.Std.PRange.instHasSizeNat
port_definition Std.PRange.instHasSizeNat_1 with_native_code
attribute [local instance] Omega.Std.PRange.instHasSizeNat_1

port_definition Std.instHasRcoIntersectionNat_5 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_2 with_native_code keeping_private_names with_pinned_visibility


port_definition Std.instHasRcoIntersectionNat_6 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_3 with_native_code keeping_private_names with_pinned_visibility

attribute [local instance] Omega.Std.instHasRcoIntersectionNat_2
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_3
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_5
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_6

port_alternative_proof Std.PRange.instIsAlwaysFiniteNat from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instIsAlwaysFiniteNat_1 from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instLawfulHasSizeNat from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instLawfulHasSizeNat_1 from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instLawfulUpwardEnumerableLENat from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_proof Std.PRange.instLawfulUpwardEnumerableLTNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.PRange.instLawfulUpwardEnumerableLeast?Nat by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_4 with_native_code keeping_private_names with_pinned_visibility
port_definition Std.instHasRcoIntersectionNat_7 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Std.instLawfulRcoIntersectionNat from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_1 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_2 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_3 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_4 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_5 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_6 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names
port_alternative_proof Std.instLawfulRcoIntersectionNat_7 from OmegaChecks.InitPort.Alternatives.Range.Intersections by_constructive_rules keeping_private_names

attribute [local instance] Omega.Std.PRange.instUpwardEnumerableNat
attribute [local instance] Omega.Std.PRange.instLeast?Nat
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableLeast?Nat
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableLENat
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableNat
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableLTNat
attribute [local instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableNat
attribute [local instance] Omega.Std.PRange.instHasSizeNat
attribute [local instance] Omega.Std.PRange.instHasSizeNat_1
attribute [local instance] Omega.Std.PRange.instLawfulHasSizeNat
attribute [local instance] Omega.Std.PRange.instIsAlwaysFiniteNat
attribute [local instance] Omega.Std.PRange.instLawfulHasSizeNat_1
attribute [local instance] Omega.Std.PRange.instIsAlwaysFiniteNat_1
attribute [local instance] Omega.Std.instHasRcoIntersectionNat
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_1
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_1
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_2
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_2
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_3
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_3
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_4
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_4
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_5
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_5
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_6
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_6
attribute [local instance] Omega.Std.instHasRcoIntersectionNat_7
attribute [local instance] Omega.Std.instLawfulRcoIntersectionNat_7

port_proof Std.PRange.instLinearlyUpwardEnumerableNat by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.Std.PRange.instUpwardEnumerableNat
attribute [instance] Omega.Std.PRange.instLeast?Nat
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableLeast?Nat
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableLENat
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableNat
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableLTNat
attribute [instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableNat
attribute [instance] Omega.Std.PRange.instHasSizeNat
attribute [instance] Omega.Std.PRange.instHasSizeNat_1
attribute [instance] Omega.Std.PRange.instLawfulHasSizeNat
attribute [instance] Omega.Std.PRange.instIsAlwaysFiniteNat
attribute [instance] Omega.Std.PRange.instLawfulHasSizeNat_1
attribute [instance] Omega.Std.PRange.instIsAlwaysFiniteNat_1
attribute [instance] Omega.Std.PRange.instLinearlyUpwardEnumerableNat
attribute [instance] Omega.Std.instHasRcoIntersectionNat
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat
attribute [instance] Omega.Std.instHasRcoIntersectionNat_1
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_1
attribute [instance] Omega.Std.instHasRcoIntersectionNat_2
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_2
attribute [instance] Omega.Std.instHasRcoIntersectionNat_3
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_3
attribute [instance] Omega.Std.instHasRcoIntersectionNat_4
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_4
attribute [instance] Omega.Std.instHasRcoIntersectionNat_5
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_5
attribute [instance] Omega.Std.instHasRcoIntersectionNat_6
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_6
attribute [instance] Omega.Std.instHasRcoIntersectionNat_7
attribute [instance] Omega.Std.instLawfulRcoIntersectionNat_7
