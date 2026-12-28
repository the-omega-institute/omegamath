/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.Array.OfFn
public import OmegaInit.Data.Vector.Basic
import all OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Vector.Lemmas
import OmegaInit.GetElem
import OmegaInit.Data.Fin.Lemmas

port_proof Vector.ofFn.eq_1 by_reflexivity
namespace Omega.Vector

private theorem generatedIndex {i : Nat} {α : Type u} {n : Nat} {f : Fin n → α} (h : Nat.lt i n) :
    Eq (@GetElem.getElem _ _ _ _ instGetElemNatLt (ofFn f) i h) (f ⟨i,h⟩) :=
  (@getElem_congr_coll _ _ _ _ List.instGetElemNatLtLength _ _ i _
    (Array.toList_ofFn (f := f))).trans (List.getElem_ofFn _)

private theorem mappedEnumeration {n : Nat} {α : Type u} {β : Type v} {f : Fin n → α} {g : α → β} :
    Eq ((ofFn f).map g) (ofFn (fun j => g (f j))) := toArray_inj.mp Array.map_ofFn

private theorem memberEnumeration {α : Type u} {n : Nat} {f : Fin n → α} {a : α} :
    Iff (@Membership.mem _ _ instMembership (ofFn f) a) (Exists (fun i => Eq (f i) a)) :=
  Iff.intro (fun h => Array.mem_ofFn.mp h.val) (fun h => ⟨Array.mem_ofFn.mpr h⟩)

private theorem lastIndexOfFn {n : Nat} [h : NeZero n] : Nat.lt (Nat.sub n 1) n := Nat.sub_one_lt h.out

private theorem lastEntry {α : Type u} {n : Nat} [NeZero n] {f : Fin n → α} :
    Eq (back (ofFn f)) (f ⟨Nat.sub n 1, lastIndexOfFn⟩) := generatedIndex _

private theorem splitFirstOfFn {n : Nat} {α : Type u} {f : Fin n.succ → α} :
    Eq (ofFn f) (Vector.cast (Nat.add_comm 1 n)
      (Vector.append (Vector.mk (Array.push Array.empty (f 0)) Omega.rfl) (ofFn (fun i => f i.succ)))) :=
  toArray_inj.mp Array.ofFn_succ'

private theorem splitLastOfFn {n : Nat} {α : Type u} {f : Fin n.succ → α} :
    Eq (ofFn f) ((ofFn (fun i : Fin n => f i.castSucc)).push (f ⟨n,Nat.lt_succ_self _⟩)) :=
  toArray_inj.mp Array.ofFn_succ

private theorem splitOfFn {α : Type u} {n m : Nat} {f : Fin (Nat.add n m) → α} :
    Eq (ofFn f) (Vector.append (ofFn (fun i => f (Fin.castLE (Nat.le_add_right n m) i)))
      (ofFn (fun i => f (Fin.natAdd n i)))) := toArray_inj.mp Array.ofFn_add

end Omega.Vector

port_proof Vector.getElem_ofFn using Omega.Vector.generatedIndex
port_proof Vector.map_ofFn using Omega.Vector.mappedEnumeration
port_proof Vector.mem_ofFn using Omega.Vector.memberEnumeration
port_proof Vector.back_ofFn._proof_2 using Omega.Vector.lastIndexOfFn
port_proof Vector.back_ofFn using Omega.Vector.lastEntry

public theorem Omega.Vector.ofFn_succ._proof_2 {n : Omega.Nat} : Omega.Nat.lt n (Omega.Nat.succ n) :=
  Omega.Nat.lt_succ_self n
public theorem Omega.Vector.ofFn_succ'._proof_2 {n : Omega.Nat} :
    Omega.Eq (Omega.Nat.add 1 n) (Omega.Nat.add n 1) := Omega.Nat.add_comm _ _
port_proof Vector.ofFn_succ using Omega.Vector.splitLastOfFn
port_proof Vector.ofFn_succ' using Omega.Vector.splitFirstOfFn
port_proof Vector.ofFn_add using Omega.Vector.splitOfFn

public theorem Omega.Vector.ofFn_getElem._proof_1 {n : Omega.Nat} (i : Omega.Fin n) :
    Omega.Nat.lt i.val n := i.isLt

namespace Omega.Vector

private theorem rebuildIndexed {α : Type u} {n : Nat} {xs : Vector α n} :
    Eq (ofFn (fun i : Fin n => @GetElem.getElem _ _ _ _ instGetElemNatLt xs i.val i.isLt)) xs :=
  Vector.casesOn xs (fun a h => Eq.rec (motive := fun n' h =>
    Eq (ofFn (fun i : Fin n' => @GetElem.getElem _ _ _ _ instGetElemNatLt (Vector.mk a h) i.val i.isLt))
      (Vector.mk a h)) (toArray_inj.mp Array.ofFn_getElem) h)

end Omega.Vector
port_proof Vector.ofFn_getElem using Omega.Vector.rebuildIndexed
namespace Omega.Vector
private theorem optionalEntry {i : Nat} {α : Type u} {n : Nat} {f : Fin n → α} :
    Eq (@GetElem?.getElem? _ _ _ _ (@instGetElem?OfGetElemOfDecidable _ _ _ _ instGetElemNatLt (fun _ j => Nat.decLt j n))
      (ofFn f) i)
      (@dite _ (Nat.lt i n) (Nat.decLt i n) (fun h => Option.some (f ⟨i,h⟩)) (fun _ => Option.none)) :=
  let idx := fun h : Nat.lt i n => Option.some (@GetElem.getElem _ _ _ _ instGetElemNatLt (ofFn f) i h)
  let value := fun h : Nat.lt i n => Option.some (f ⟨i,h⟩)
  let d := Nat.decLt i n
  let _ : Decidable (Nat.lt i n) := d
  Decidable.byCases (p := Nat.lt i n)
    (fun h => (@dite_eq_left _ d h _ idx (fun _ => Option.none)).trans
      ((congrArg Option.some (generatedIndex (f := f) h)).trans
        (@dite_eq_left _ d h _ value (fun _ => Option.none)).symm))
    (fun h => (@dite_eq_right _ d h _ idx (fun _ => Option.none)).trans
      (@dite_eq_right _ d h _ value (fun _ => Option.none)).symm)
end Omega.Vector
port_proof Vector.getElem?_ofFn using Omega.Vector.optionalEntry

namespace Omega.Vector.ofFnM.go._unary

private theorem _proof_1 {α : Type u} {n : Nat} (i : Nat) (acc : Array α)
    (w : Eq acc.size i) (h : Nat.lt i n) : Nat.le i.succ n := h
private theorem _proof_3 {α : Type u} {n : Nat} (i : Nat) (h' : Nat.le i n) (acc : Array α)
    (w : Eq acc.size i) (h : Nat.lt i n) (_ : α) :
    Nat.lt (Nat.sub n i.succ) (Nat.sub n i) := Nat.sub_succ_lt_self _ _ h
private theorem _proof_4 {α : Type u} {n : Nat} (i : Nat) (h' : Nat.le i n) (acc : Array α)
    (w : Eq acc.size i) (h : Not (Nat.lt i n)) : Eq acc.size n := w.trans (Nat.le_antisymm h' (Nat.le_of_not_lt h))
end Omega.Vector.ofFnM.go._unary

namespace Omega.Vector.ofFnM.go._unary
private theorem pushedLength {α : Type u} (i : Nat) (acc : Array α) (w : Eq acc.size i) (a : α) :
    Eq (acc.push a).size i.succ := (Array.size_push a).trans (congrArg Nat.succ w)

private theorem _proof_2 {α : Type u} (i : Nat) (acc : Array α) (w : Eq acc.size i) :
    type_of% (pushedLength i acc w ·) := pushedLength i acc w
end Omega.Vector.ofFnM.go._unary
port_private_declaration Vector.ofFnM.go._unary keeping_private_names

port_private_declaration Vector.ofFnM.go keeping_private_names

namespace Omega.Vector
private theorem ofFnM._proof_4 {n : Nat} : Nat.le 0 n := Nat.zero_le n
private theorem ofFnM._proof_5 {α : Type u} {n : Nat} :
    Eq (Array.emptyWithCapacity (α := α) n).size (Array.emptyWithCapacity (α := α) n).size := Omega.rfl

@[irreducible] public def ofFnM.{u_1, u_2} {m : Type u_1 → Type u_2} {α : Type u_1} {n : Nat} [Monad m]
    (f : Fin n → m α) : m (Vector α n) := ofFnM.go f 0 ofFnM._proof_4 (Array.emptyWithCapacity n) ofFnM._proof_5
end Omega.Vector

namespace Omega.Vector
attribute [local semireducible] ofFnM ofFnM.go
private theorem emptyEffect {m : Type u → Type v} {α : Type u} [Monad m] {f : Fin Nat.zero → m α} :
    Eq (ofFnM f) (Pure.pure (f := m) (Vector.mk (Array.empty : Array α) Omega.rfl)) :=
  Omega.rfl
end Omega.Vector
port_proof Vector.ofFnM_zero using Omega.Vector.emptyEffect
port_alternative_proof Vector.ofFnM_pure_comp from OmegaChecks.InitPort.Alternatives.MonadicLists with_private_proofs Vector.ofFnM._proof_4, Vector.ofFnM._proof_5, Vector.ofFnM.go._unary._proof_1, Vector.ofFnM.go._unary._proof_2, Vector.ofFnM.go._unary._proof_3, Vector.ofFnM.go._unary._proof_4
port_proof Vector.ofFnM_pure
port_alternative_proof Vector.idRun_ofFnM from OmegaChecks.InitPort.Alternatives.MonadicLists

/- Open at the pinned types: Vector.ofFnM_succ, Vector.ofFnM_succ', and
Vector.ofFnM_add split successive effects in an arbitrary lawful monad.
Vector.toArray_ofFnM and Vector.toList_ofFnM compare the result with separate
effectful array and list traversals. Together with Array.toList_ofFnM,
any two of these three projection statements imply the third at its full
pinned type. FiniteSequence.Vectors proves all three implications. -/
