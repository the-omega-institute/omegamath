/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
import OmegaInit.Data.Int.Order
public import OmegaInit.Data.Range.Polymorphic.Instances
public import OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Lemmas

port_definition Std.PRange.instUpwardEnumerableInt with_native_code
attribute [local instance] Omega.Std.PRange.instUpwardEnumerableInt

public theorem Omega.Std.PRange.instInfinitelyUpwardEnumerableInt :
    InfinitelyUpwardEnumerable Int :=
  @InfinitelyUpwardEnumerable.mk Int instUpwardEnumerableInt (fun _ => Omega.rfl)

public section
namespace Omega.Std.PRange
theorem instLawfulUpwardEnumerableInt : LawfulUpwardEnumerable Int :=
  LawfulUpwardEnumerable.mk (fun a _ h eq => h.elim (fun n hn =>
    have same := (congrArg (fun x => Option.getD x a) hn).trans eq.symm
    have positive : Eq (Int.ofNat (Nat.succ n)) (Int.ofNat 0) :=
      Int.add_left_cancel (same.trans (Int.add_zero a).symm)
    Nat.succ_ne_zero _ (congrArg Int.toNat positive)))
    (fun a => congrArg Option.some (Int.add_zero a))
    (fun n a => congrArg Option.some (Int.add_assoc a (Int.ofNat n) (Int.ofNat 1)).symm)
end Omega.Std.PRange

attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableInt
attribute [local instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableInt

port_definition Std.PRange.instHasSizeInt with_native_code
attribute [local instance] Omega.Std.PRange.instHasSizeInt
port_definition Std.PRange.instHasSizeInt_1 with_native_code
attribute [local instance] Omega.Std.PRange.instHasSizeInt_1

port_alternative_proof Std.PRange.instIsAlwaysFiniteInt from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instIsAlwaysFiniteInt_1 from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instLawfulUpwardEnumerableLEInt from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_proof Std.PRange.instLawfulUpwardEnumerableLTInt by_constructive_rules keeping_private_names with_pinned_visibility

attribute [local instance] Omega.Std.PRange.instUpwardEnumerableInt
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableInt
attribute [local instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableInt
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableLEInt
attribute [local instance] Omega.Std.PRange.instLawfulUpwardEnumerableLTInt
attribute [local instance] Omega.Std.PRange.instHasSizeInt
attribute [local instance] Omega.Std.PRange.instIsAlwaysFiniteInt
attribute [local instance] Omega.Std.PRange.instHasSizeInt_1
attribute [local instance] Omega.Std.PRange.instIsAlwaysFiniteInt_1


port_alternative_proof Std.PRange.instLawfulHasSizeInt from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names
port_alternative_proof Std.PRange.instLawfulHasSizeInt_1 from OmegaChecks.InitPort.Alternatives.Range.Enumeration by_constructive_rules keeping_private_names

attribute [instance] Omega.Std.PRange.instUpwardEnumerableInt
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableInt
attribute [instance] Omega.Std.PRange.instInfinitelyUpwardEnumerableInt
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableLEInt
attribute [instance] Omega.Std.PRange.instLawfulUpwardEnumerableLTInt
attribute [instance] Omega.Std.PRange.instHasSizeInt
attribute [instance] Omega.Std.PRange.instLawfulHasSizeInt
attribute [instance] Omega.Std.PRange.instIsAlwaysFiniteInt
attribute [instance] Omega.Std.PRange.instHasSizeInt_1
attribute [instance] Omega.Std.PRange.instLawfulHasSizeInt_1
attribute [instance] Omega.Std.PRange.instIsAlwaysFiniteInt_1

port_proof Std.PRange.UpwardEnumerable.LE.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Std.PRange.UpwardEnumerable.LT.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags
