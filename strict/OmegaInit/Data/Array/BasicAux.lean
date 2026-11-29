/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
import all OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.Set
public import OmegaInit.Util
import OmegaInit.Data.Nat.Internal.Linear

namespace Omega.Array
private theorem pushed {α : Type u} {a b : α} {as bs : Array α} (h : Eq (push as a) (push bs b)) :
    And (Eq as bs) (Eq a b) :=
  let parts := List.of_concat_eq_concat (congrArg Array.toList h)
  ⟨congrArg Array.mk parts.left, parts.right⟩
end Omega.Array

port_proof Array.of_push_eq_push using Omega.Array.pushed
namespace Omega.Array.mapM'.go._unary

private theorem _proof_1 {α : Type u} (as : Array α) (i : Nat)
    (hle : Nat.le i as.size) (h : Not (Eq i as.size)) : Nat.lt i as.size :=
  Nat.lt_of_le_of_ne hle h

private theorem _proof_2 {β : Type u} (i : Nat) (acc : Subtype (fun bs : Array β => Eq bs.size i))
    (b : β) : Eq (size (push acc.val b)) (Nat.succ i) :=
  (Array.size_push b).trans (congrArg Nat.succ acc.property)

private theorem _proof_3 {α : Type u} {β : Type v} (as : Array α) (i : Nat)
    (acc : Subtype (fun bs : Array β => Eq bs.size i)) (hlt : Nat.lt i as.size) (b : β) :
    Nat.le (Nat.succ i) as.size := hlt

private theorem _proof_4 {β : Type u} (i : Nat) (acc : Subtype (fun bs : Array β => Eq bs.size i))
    (b : β) : Eq (size (push acc.val b)) (Nat.succ i) := _proof_2 i acc b

private theorem _proof_5 {α : Type u} {β : Type v} (as : Array α) (i : Nat)
    (acc : Subtype (fun bs : Array β => Eq bs.size i)) (hlt : Nat.lt i as.size) (b : β) :
    Nat.le (Nat.succ i) as.size := _proof_3 as i acc hlt b

private theorem _proof_6.{v,u} {α : Type u} {β : Type v} (as : Array α) (i : Nat)
    (acc : Subtype (fun bs : Array β => Eq bs.size i)) (hle : Nat.le i as.size)
    (hlt : Nat.lt i as.size) (b : β) :
    Nat.lt (Nat.sub as.size (Nat.succ i)) (Nat.sub as.size i) := Nat.sub_succ_lt_self _ _ hlt

private theorem _proof_7 {α : Type u} (as : Array α) (i : Nat)
    (hle : Nat.le i as.size) (h : Not (Eq i as.size)) : Nat.lt i as.size :=
  _proof_1 as i hle h

private theorem _proof_8 {β : Type u} (i : Nat) (acc : Subtype (fun bs : Array β => Eq bs.size i))
    (b : β) : Eq (size (push acc.val b)) (Nat.succ i) := _proof_2 i acc b

end Omega.Array.mapM'.go._unary

port_private_declaration Array.mapM'.go._unary keeping_private_names
namespace Omega.Array

@[noinline, nospecialize, irreducible] private def mapM'.go
    {m : Type u → Type v} {α : Type w} {β : Type u} [Monad m] (f : α → m β)
    (as : Array α) (i : Nat) (acc : Subtype (fun bs : Array β => Eq bs.size i))
    (hle : Nat.le i as.size) : m (Subtype (fun bs : Array β => Eq bs.size as.size)) :=
  mapM'.go._unary f as ⟨i, acc, hle⟩

@[irreducible] public def mapM' {m : Type u → Type v} {α : Type w} {β : Type u} [Monad m]
    (f : α → m β) (as : Array α) : m (Subtype (fun bs : Array β => Eq bs.size as.size)) :=
  mapM'.go f as Nat.zero ⟨mkEmpty as.size, rfl⟩ (Nat.zero_le _)

end Omega.Array
namespace Omega.Array

@[irreducible, extern "omega_word_Array_mapMonoM"] public def mapMonoM.{u_1,u_2} {m : Type u_1 → Type u_2} {α : Type u_1} [Monad m]
    (as : Array α) (f : α → m α) : m (Array α) := Array.mapM f as

@[irreducible, extern "omega_word_Array_mapMono"] public def mapMono.{u_1} {α : Type u_1} (as : Array α) (f : α → α) : Array α :=
  @mapMonoM Id α _ as (fun a => @Pure.pure Id _ α (f a))

end Omega.Array

namespace Omega.List

/- Unported: List.toArray_eq_toArray_eq has the same proposition-equality obligation as Array.mk.injEq
after unfolding List.toArray. Its pinned proof uses propext. Projecting toList gives the forward
implication, and applying the constructor gives the reverse implication. -/
private theorem toArrayEquality {α : Type u} {xs ys : List α} :
    Iff (Eq (List.toArray xs) (List.toArray ys)) (Eq xs ys) :=
  Iff.intro (congrArg Array.toList) (congrArg Array.mk)

private theorem toArrayConstructor {α : Type u} :
    Iff (∀ {xs ys : List α}, Eq (Eq (List.toArray xs) (List.toArray ys)) (Eq xs ys))
      (∀ xs ys : List α, Eq (Eq (Array.mk xs) (Array.mk ys)) (Eq xs ys)) :=
  Iff.intro (fun rule xs ys => @rule xs ys) (fun rule {xs ys} => rule xs ys)

end Omega.List
