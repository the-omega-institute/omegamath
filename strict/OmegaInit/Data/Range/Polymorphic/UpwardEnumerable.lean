/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Option.Lemmas
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Nat.Basic

port_native_records Std.PRange.UpwardEnumerable
port_definition Std.PRange.UpwardEnumerable.LT
port_prop_record Std.PRange.LawfulUpwardEnumerable
port_prop_record Std.PRange.InfinitelyUpwardEnumerable
port_proof Std.PRange.UpwardEnumerable.isSome_succ?
port_definition Std.PRange.UpwardEnumerable.succ with_native_code

private theorem allSuccessorsExist {α : Type u} [e : Omega.Std.PRange.UpwardEnumerable α]
    [l : Omega.Std.PRange.LawfulUpwardEnumerable α] [i : Omega.Std.PRange.InfinitelyUpwardEnumerable α]
    {n : Nat} {a : α} : Omega.Eq (Omega.Option.isSome (e.succMany? n a)) Bool.true :=
  Nat.rec (motive := fun k => Omega.Eq (Omega.Option.isSome (e.succMany? k a)) Bool.true)
    ((Omega.congrArg Omega.Option.isSome (l.succMany?_zero a)).trans Omega.rfl)
    (fun k ih => (Omega.congrArg Omega.Option.isSome (l.succMany?_add_one k a)).trans
      (Omega.Option.rec (motive := fun t => Omega.Eq (Omega.Option.isSome t) Bool.true →
          Omega.Eq (Omega.Option.isSome (Omega.Option.bind t e.succ?)) Bool.true)
        (fun h => Omega.False.elim (Omega.Bool.noConfusion h))
        (fun x _ => i.isSome_succ? x) (e.succMany? k a) ih)) n

port_proof Std.PRange.UpwardEnumerable.isSome_succMany? using allSuccessorsExist
port_definition Std.PRange.UpwardEnumerable.succMany with_native_code

public section
namespace Omega.Std.PRange
export _root_.Omega.Std.PRange.UpwardEnumerable (succ? succMany? isSome_succ? succ isSome_succMany? succMany)
end Omega.Std.PRange

port_native_records Std.PRange.Least?

public section
namespace Omega.Std.PRange
export _root_.Omega.Std.PRange.Least? (least?)
end Omega.Std.PRange

port_definition Std.PRange.UpwardEnumerable.LE with_pinned_visibility
port_prop_record Std.PRange.LawfulUpwardEnumerableLE
port_prop_record Std.PRange.LawfulUpwardEnumerableLT
port_prop_record Std.PRange.LawfulUpwardEnumerableLeast?

port_prop_record Std.PRange.LinearlyUpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.le_iff_exists by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_iff_exists by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.le_of_lt by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_zero by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_add_one by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_succ? by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_one by_constructive_casts
port_alternative_proof Std.PRange.UpwardEnumerable.succMany?_add from OmegaChecks.InitPort.Alternatives.Range.Enumeration
port_proof Std.PRange.UpwardEnumerable.succMany?_add_one_eq_succ?_bind_succMany? by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_succ?_eq_succ?_bind_succMany? by_constructive_casts
port_proof Std.PRange.LawfulUpwardEnumerable.succMany?_succ_eq_succ?_bind_succMany? by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.le_refl by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_irrefl by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_succ? by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.ne_of_lt by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.le_trans by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.le_of_succ?_eq by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_of_lt_of_le by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_of_le_of_lt by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_trans by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_of_le_of_ne by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.not_gt_of_le by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.not_ge_of_lt by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.not_gt_of_lt by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ?_inj by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ_eq_get by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ?_eq_some by_constructive_casts
namespace Omega.Std.PRange.UpwardEnumerable

private theorem sameSuccessor {α : Type u} [UpwardEnumerable α] [InfinitelyUpwardEnumerable α]
    [LinearlyUpwardEnumerable α] {a b : α} : Iff (Eq (succ a) (succ b)) (Eq a b) :=
  Iff.intro (fun h => LinearlyUpwardEnumerable.eq_of_succ?_eq a b
    (succ?_eq_some.trans ((congrArg Option.some h).trans succ?_eq_some.symm)))
    (congrArg succ)

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.succ_inj using Omega.Std.PRange.UpwardEnumerable.sameSuccessor
port_proof Std.PRange.UpwardEnumerable.succ_eq_succ_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_eq_get by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_eq_some by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany?_eq_some_iff_succMany by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_zero by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_one by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ.congr_simp
port_proof Std.PRange.UpwardEnumerable.succMany_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_add_one_eq_succMany_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_succ_eq_succ_succMany by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany_add by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ_le_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ_le_succ_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ_lt_succ by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succ_lt_succ_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.le_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_iff by_constructive_casts
port_alternative_proof Std.PRange.UpwardEnumerable.le_iff_lt_or_eq from OmegaChecks.InitPort.Alternatives.Range.Enumeration
port_proof Std.PRange.UpwardEnumerable.succ_le_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.lt_succ_iff by_constructive_casts
namespace Omega.Std.PRange.UpwardEnumerable

private theorem lawfulOrder {α : Type u} [s : Omega.LT α] [w : Omega.LE α] [UpwardEnumerable α]
    [LawfulUpwardEnumerable α] [LawfulUpwardEnumerableLT α] [LawfulUpwardEnumerableLE α] :
    Omega.Std.LawfulOrderLT α where
  lt_iff a b := Iff.intro
    (fun h => And.intro ((UpwardEnumerable.le_iff).mpr (UpwardEnumerable.le_of_lt ((UpwardEnumerable.lt_iff).mp h)))
      (fun ba => UpwardEnumerable.not_ge_of_lt ((UpwardEnumerable.lt_iff).mp h) ((UpwardEnumerable.le_iff).mp ba)))
    (fun h => (UpwardEnumerable.lt_iff).mpr (UpwardEnumerable.lt_of_le_of_ne ((UpwardEnumerable.le_iff).mp h.left) (fun eq =>
      h.right (eq.rec (motive := fun x _ => w.le x a) ((UpwardEnumerable.le_iff).mpr (UpwardEnumerable.le_refl a))))))

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.instLawfulOrderLTOfLawfulUpwardEnumerableLT using Omega.Std.PRange.UpwardEnumerable.lawfulOrder
port_proof Std.PRange.UpwardEnumerable.least?_le by_constructive_casts
port_alternative_proof Std.PRange.UpwardEnumerable.isSome_least? from OmegaChecks.InitPort.Alternatives.Range.Enumeration
port_definition Std.PRange.UpwardEnumerable.least with_native_code
port_proof Std.PRange.UpwardEnumerable.least_le by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.least?_eq_some by_constructive_casts
namespace Omega.Std.PRange.UpwardEnumerable

private theorem leastNonempty {α : Type u} [UpwardEnumerable α] [L : Least? α]
    [LawfulUpwardEnumerableLeast? α] : Iff (Eq L.least?.isSome Bool.true) (Nonempty α) :=
  Iff.intro (fun h => Nonempty.intro (L.least?.get h)) (fun hn => @isSome_least? α _ _ _ hn)

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.isSome_least?_iff using Omega.Std.PRange.UpwardEnumerable.leastNonempty
namespace Omega.Std.PRange.UpwardEnumerable

private theorem noLeast {α : Type u} [UpwardEnumerable α] [L : Least? α]
    [LawfulUpwardEnumerableLeast? α] : Iff (Eq L.least? Option.none) (Not (Nonempty α)) :=
  Iff.intro (fun h hn => Bool.noConfusion
    ((congrArg Option.isSome h).symm.trans (@isSome_least? α _ _ _ hn)))
    (fun hn => Option.rec (motive := fun s : Option α => Eq s Option.none)
      rfl (fun a => False.elim (hn (Nonempty.intro a))) L.least?)

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.least?_eq_none_iff using Omega.Std.PRange.UpwardEnumerable.noLeast

namespace Omega.Std.PRange.UpwardEnumerable

private theorem transLT {α : Type u}
    [order : Omega.LT α] [UpwardEnumerable α] [LawfulUpwardEnumerable α]
    [LawfulUpwardEnumerableLT α] {a b c : α} (ab : order.lt a b) (bc : order.lt b c) :
    order.lt a c :=
  (UpwardEnumerable.lt_iff).mpr (UpwardEnumerable.lt_trans
    ((UpwardEnumerable.lt_iff).mp ab) ((UpwardEnumerable.lt_iff).mp bc))

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.instLTTransOfLawfulUpwardEnumerableLT._proof_2 using Omega.Std.PRange.UpwardEnumerable.transLT
port_definition Std.PRange.UpwardEnumerable.instLTTransOfLawfulUpwardEnumerableLT with_native_code
port_definition Std.PRange.Least?.noConfusionType with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.noConfusionType with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.noConfusion with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.mk.noConfusion with_pinned_visibility
port_definition Std.PRange.Least?.noConfusion with_pinned_visibility
port_definition Std.PRange.Least?.mk.noConfusion with_pinned_visibility
port_proof Std.PRange.UpwardEnumerable.ext by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.ext_iff by_constructive_casts
namespace Omega.Std.PRange.UpwardEnumerable

private theorem transLE {α : Type u}
    [order : Omega.LE α] [UpwardEnumerable α] [LawfulUpwardEnumerable α]
    [LawfulUpwardEnumerableLE α] {a b c : α} (ab : order.le a b) (bc : order.le b c) :
    order.le a c :=
  (UpwardEnumerable.le_iff).mpr (UpwardEnumerable.le_trans
    ((UpwardEnumerable.le_iff).mp ab) ((UpwardEnumerable.le_iff).mp bc))

end Omega.Std.PRange.UpwardEnumerable

port_proof Std.PRange.UpwardEnumerable.instLETransOfLawfulUpwardEnumerableLE._proof_2 using Omega.Std.PRange.UpwardEnumerable.transLE
port_definition Std.PRange.UpwardEnumerable.instLETransOfLawfulUpwardEnumerableLE with_native_code
port_proof Std.PRange.UpwardEnumerable.succMany.eq_1 by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.succMany.congr_simp by_constructive_casts
port_proof Std.PRange.instAsymmLTOfLawfulUpwardEnumerable by_constructive_casts
port_definition Std.PRange.UpwardEnumerable.ctorIdx with_native_code
port_definition Std.PRange.Least?.ctorIdx with_native_code

/- Exists.choose.congr_simp
The original endpoints use Exists.choose. Its type yields Classical.choice by
choiceFromExistsChoose. -/
