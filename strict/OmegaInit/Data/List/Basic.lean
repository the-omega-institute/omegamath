/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module
prelude
import OmegaInit.Grind.Util
import all OmegaInit.Prelude
public import OmegaInit.Data.List.Notation
public import OmegaInit.Data.Zero
public import OmegaInit.Prelude
public import OmegaInit.Tactics
public import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Basic
public import OmegaInit.Core

noncomputable section

@[expose] public section

namespace Omega.List

protected def singleton {α : Type u} (a : α) : List α := cons a nil

def isEmpty {α : Type u} : List α → Bool :=
  fun xs => List.casesOn (motive := fun _ => Bool) xs Bool.true (fun _ _ => Bool.false)

def head? {α : Type u} : List α → Option α :=
  fun xs => List.casesOn (motive := fun _ => Option α) xs Option.none (fun x _ => Option.some x)

def headD {α : Type u} (as : List α) (fallback : α) : α :=
  List.casesOn (motive := fun _ => α) as fallback (fun x _ => x)

def tail {α : Type u} : List α → List α :=
  fun xs => List.casesOn (motive := fun _ => List α) xs nil (fun _ rest => rest)

def tail? {α : Type u} : List α → Option (List α) :=
  fun xs => List.casesOn (motive := fun _ => Option (List α)) xs Option.none
    (fun _ rest => Option.some rest)

def tailD {α : Type u} (l fallback : List α) : List α :=
  List.casesOn (motive := fun _ => List α) l fallback (fun _ rest => rest)

def modifyHead {α : Type u} (f : α → α) : List α → List α :=
  fun xs => List.casesOn (motive := fun _ => List α) xs nil (fun x rest => cons (f x) rest)

theorem head?_cons {α : Type u} {a : α} {l : List α} :
    Eq (List.head? (List.cons a l)) (Option.some a) := Omega.rfl

theorem head?_nil {α : Type u} :
    Eq (List.head? (List.nil : List α)) Option.none := Omega.rfl

theorem headD_cons {α : Type u} {a : α} {l : List α} {d : α} :
    Eq (List.headD (List.cons a l) d) a := Omega.rfl

theorem headD_nil {α : Type u} {d : α} :
    Eq (List.headD (List.nil : List α) d) d := Omega.rfl

theorem isEmpty_cons {α : Type u} {x : α} {xs : List α} :
    Eq (List.isEmpty (List.cons x xs)) Bool.false := Omega.rfl

theorem isEmpty_nil {α : Type u} :
    Eq (List.isEmpty (List.nil : List α)) Bool.true := Omega.rfl

theorem modifyHead_cons {α : Type u} {a : α} {l : List α} {f : α → α} :
    Eq (List.modifyHead f (List.cons a l)) (List.cons (f a) l) := Omega.rfl

theorem modifyHead_nil {α : Type u} {f : α → α} :
    Eq (List.modifyHead f (List.nil : List α)) List.nil := Omega.rfl

theorem tail?_cons {α : Type u} {a : α} {l : List α} :
    Eq (List.tail? (List.cons a l)) (Option.some l) := Omega.rfl

theorem tail?_nil {α : Type u} :
    Eq (List.tail? (List.nil : List α)) Option.none := Omega.rfl

theorem tailD_cons {α : Type u} {a : α} {l l' : List α} :
    Eq (List.tailD (List.cons a l) l') l := Omega.rfl

theorem tailD_nil {α : Type u} {l' : List α} :
    Eq (List.tailD (List.nil : List α) l') l' := Omega.rfl

theorem tail_cons {α : Type u} {a : α} {as : List α} :
    Eq (List.tail (List.cons a as)) as := Omega.rfl

theorem tail_nil {α : Type u} :
    Eq (List.tail (List.nil : List α)) List.nil := Omega.rfl

end Omega.List

port_proof List.modifyHead.eq_1 by_reflexivity
port_proof List.modifyHead.eq_2 by_reflexivity

namespace Omega.List

def reverseAux {α : Type u} : List α → List α → List α := fun xs acc =>
  List.brecOn (motive := fun _ : List α => List α → List α) xs (fun ys below acc =>
    List.casesOn (motive := fun ys =>
        List.below (motive := fun _ : List α => List α → List α) ys → List α)
      ys (fun _ => acc) (fun a _ prior => prior.fst (cons a acc)) below) acc

end Omega.List

port_definition List.reverseAux.match_1 with_native_code
port_structural_code List.reverseAux on_arg 2 using
  fun {α} xs acc => Omega.List.casesOn (motive := fun _ => Omega.List α) xs acc
    (fun x tail => Omega.List.reverseAux tail (Omega.List.cons x acc))

namespace Omega.List

def reverse {α : Type u} (as : List α) : List α := reverseAux as nil

theorem append_assoc {α : Type u} (as bs cs : List α) :
    Eq (List.append (List.append as bs) cs) (List.append as (List.append bs cs)) :=
  List.rec (motive := fun xs => Eq (List.append (List.append xs bs) cs) (List.append xs (List.append bs cs)))
    Omega.rfl (fun a _ ih => congrArg (cons a) ih) as

theorem length_nil {α : Type u} : Eq (length (nil : List α)) Nat.zero := Omega.rfl

theorem length_singleton {α : Type u} {a : α} :
    Eq (length (cons a nil)) (Nat.succ Nat.zero) := Omega.rfl

theorem length_cons {α : Type u} {a : α} {as : List α} :
    Eq (length (cons a as)) (Nat.succ (length as)) := Omega.rfl

theorem nil_append {α : Type u} (as : List α) : Eq (List.append nil as) as := Omega.rfl

theorem cons_append {α : Type u} {a : α} {as bs : List α} :
    Eq (List.append (cons a as) bs) (cons a (List.append as bs)) := Omega.rfl

theorem append_nil {α : Type u} (as : List α) : Eq (List.append as nil) as :=
  List.rec (motive := fun xs => Eq (List.append xs nil) xs)
    Omega.rfl (fun a _ ih => congrArg (cons a) ih) as

theorem length_append {α : Type u} {as bs : List α} :
    Eq (length (List.append as bs)) (Nat.add (length as) (length bs)) :=
  List.rec (motive := fun xs => Eq (length (List.append xs bs)) (Nat.add (length xs) (length bs)))
    (Nat.zero_add (length bs)).symm
    (fun _ xs ih => (congrArg Nat.succ ih).trans (Nat.succ_add (length xs) (length bs)).symm) as

theorem append_cons {α : Type u} (as : List α) (b : α) (bs : List α) :
    Eq (List.append as (cons b bs)) (List.append (List.append as (cons b nil)) bs) :=
  (append_assoc as (cons b nil) bs).symm

theorem reverse_nil {α : Type u} : Eq (reverse (nil : List α)) nil := Omega.rfl

theorem reverseAux_eq_append {α : Type u} {as bs : List α} :
    Eq (reverseAux as bs) (List.append (reverseAux as nil) bs) :=
  List.rec (motive := fun xs => ∀ ys, Eq (reverseAux xs ys) (List.append (reverseAux xs nil) ys))
    (fun _ => Omega.rfl)
    (fun a xs ih ys => (ih (cons a ys)).trans
      (((congrArg (fun ts => List.append ts ys) (ih (cons a nil))).trans
        (append_assoc (reverseAux xs nil) (cons a nil) ys)).symm))
    as bs

theorem reverse_cons {α : Type u} {a : α} {as : List α} :
    Eq (reverse (cons a as)) (List.append (reverse as) (cons a nil)) :=
  reverseAux_eq_append (as := as) (bs := cons a nil)

end Omega.List

port_proof List.reverseAux_nil by_reflexivity
port_proof List.reverseAux_cons by_reflexivity

namespace Omega.List

@[no_expose] def appendTR {α : Type u} (as bs : List α) : List α := List.append as bs
attribute [irreducible] appendTR

def foldr {α : Type u} {β : Type v} (f : α → β → β) (init : β) (l : List α) : β :=
  List.brecOn (motive := fun _ : List α => β) l (fun xs below =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List α => β) xs → β)
      xs (fun _ => init) (fun a _ prior => f a prior.fst) below)

def filter {α : Type u} (p : α → Bool) (l : List α) : List α :=
  List.brecOn (motive := fun _ : List α => List α) l (fun xs below =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List α => List α) xs → List α)
      xs (fun _ => nil) (fun a _ prior =>
        Bool.casesOn (motive := fun _ => List α) (p a) prior.fst (cons a prior.fst)) below)

def filterMap {α : Type u} {β : Type v} (f : α → Option β) : List α → List β := fun l =>
  List.brecOn (motive := fun _ : List α => List β) l (fun xs below =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List α => List β) xs → List β)
      xs (fun _ => nil) (fun a _ prior =>
        Option.casesOn (motive := fun _ => List β) (f a) prior.fst (fun b => cons b prior.fst)) below)

end Omega.List

port_structural_code List.filterMap on_arg 4 using
  fun {α β} f xs => Omega.List.casesOn (motive := fun _ => Omega.List β) xs Omega.List.nil
    (fun a as => Omega.Option.casesOn (motive := fun _ => Omega.List β) (f a)
      (Omega.List.filterMap f as) (fun b => Omega.List.cons b (Omega.List.filterMap f as)))

port_proof List.foldr_nil by_reflexivity
port_proof List.foldr_cons by_reflexivity
port_proof List.filter_nil by_reflexivity
port_proof List.filterMap_nil by_reflexivity

namespace Omega.List

@[implicit_reducible] def replicate {α : Type u} : (n : Nat) → (a : α) → List α := fun n a =>
  Nat.brecOn (motive := fun _ => α → List α) n (fun i below a =>
    Nat.casesOn (motive := fun i => Nat.below (motive := fun _ => α → List α) i → List α)
      i (fun _ => nil) (fun _ prior => cons a (prior.fst a)) below) a

theorem replicate_zero {α : Type u} {a : α} : Eq (replicate Nat.zero a) nil := Omega.rfl

theorem replicate_succ {α : Type u} {a : α} {n : Nat} :
    Eq (replicate (Nat.succ n) a) (cons a (replicate n a)) := Omega.rfl

theorem length_replicate {α : Type u} {n : Nat} {a : α} : Eq (length (replicate n a)) n :=
  Nat.rec (motive := fun i => Eq (length (replicate i a)) i) Omega.rfl
    (fun _ ih => congrArg Nat.succ ih) n

theorem concat_eq_append {α : Type u} {as : List α} {a : α} :
    Eq (concat as a) (List.append as (cons a nil)) :=
  List.rec (motive := fun xs => Eq (concat xs a) (List.append xs (cons a nil))) Omega.rfl
    (fun x _ ih => congrArg (cons x) ih) as

theorem length_concat {α : Type u} {as : List α} {a : α} : Eq (length (concat as a)) (Nat.succ (length as)) :=
  (congrArg length concat_eq_append).trans (length_append.trans (Nat.add_one (length as)))

theorem flatMap_cons {α : Type u} {β : Type v} {x : α} {xs : List α} {f : α → List β} :
    Eq (flatMap f (cons x xs)) (List.append (f x) (flatMap f xs)) := Omega.rfl

theorem flatMap_append {α : Type u} {β : Type v} {xs ys : List α} {f : α → List β} :
    Eq (flatMap f (List.append xs ys)) (List.append (flatMap f xs) (flatMap f ys)) :=
  List.rec (motive := fun l => Eq (flatMap f (List.append l ys)) (List.append (flatMap f l) (flatMap f ys)))
    Omega.rfl (fun a as ih => (congrArg (List.append (f a)) ih).trans
      (append_assoc (f a) (flatMap f as) (flatMap f ys)).symm) xs

theorem length_add_eq_lengthTRAux {α : Type u} {as : List α} {n : Nat} :
    Eq (Nat.add (length as) n) (lengthTRAux as n) :=
  List.rec (motive := fun xs => ∀ k, Eq (Nat.add (length xs) k) (lengthTRAux xs k))
    Nat.zero_add (fun _ xs ih k => (Nat.succ_add (length xs) k).trans
      ((Nat.add_succ (length xs) k).symm.trans (ih (Nat.succ k)))) as n

theorem reverseAux_reverseAux {α : Type u} {as bs cs : List α} :
    Eq (reverseAux (reverseAux as bs) cs) (reverseAux bs (reverseAux (reverseAux as nil) cs)) :=
  List.rec (motive := fun xs => ∀ ys zs,
    Eq (reverseAux (reverseAux xs ys) zs) (reverseAux ys (reverseAux (reverseAux xs nil) zs)))
    (fun _ _ => Omega.rfl) (fun a _ ih ys zs => (ih (cons a ys) zs).trans
      (congrArg (reverseAux ys) (ih (cons a nil) zs).symm)) as bs cs

end Omega.List

port_proof List.map_nil by_reflexivity
port_proof List.map_cons by_reflexivity
port_proof List.flatten_nil by_reflexivity
port_proof List.flatMap_nil by_reflexivity
port_proof List.foldl_nil by_reflexivity
port_proof List.foldl_cons by_reflexivity

port_definition List.instBEq with_native_code
attribute [local instance] Omega.List.instBEq

port_proof List.instReflBEq by_constructive_casts
attribute [local instance] Omega.List.instReflBEq
port_alternative_proof List.instLawfulBEq from OmegaChecks.InitPort.Alternatives.List
attribute [local instance] Omega.List.instLawfulBEq

port_inductive List.Lex
port_definition List.decidableLex.match_1 with_native_code
port_definition List.decidableLex.match_3
port_definition List.decidableLex.match_5
port_definition List.decidableLex.match_7
port_definition List.decidableLex.match_9
port_definition List.decidableLex.match_11
port_definition List.decidableLex.match_13
port_definition List.decidableLex._f
port_definition List.decidableLex
port_structural_code List.decidableLex on_arg 5
attribute [local instance] Omega.List.decidableLex

port_definition List.lt
port_definition List.instLT with_native_code
port_definition List.le
port_definition List.instLE with_native_code
attribute [local instance] Omega.List.instLT
port_definition List.decidableLT with_native_code
attribute [local instance] Omega.List.decidableLT Omega.List.instLE

port_inductive List.Mem
port_definition List.instMembership with_native_code

namespace Omega.List

theorem mem_append_left {α : Type u} {a : α} {as : List α} (bs : List α) :
    Mem a as → Mem a (List.append as bs) :=
  fun h => Mem.rec (motive := fun xs _ => Mem a (List.append xs bs))
    (fun xs => Mem.head (List.append xs bs)) (fun b {_} _ ih => Mem.tail b ih) h

theorem mem_append_right {α : Type u} {b : α} (as : List α) {bs : List α} :
    Mem b bs → Mem b (List.append as bs) :=
  fun h => List.rec (motive := fun xs => Mem b (List.append xs bs)) h (fun x _ ih => Mem.tail x ih) as

end Omega.List

port_inductive List.Perm

namespace Omega.List
def instAppend {α : Type u} : Append (List α) := Append.mk List.append
attribute [local instance] instAppend
end Omega.List

attribute [local instance] Omega.List.instMembership

port_proof List.append_eq by_reflexivity
port_proof List.flatten_cons by_reflexivity

port_definition List.eraseIdx.match_1 with_native_code
namespace Omega.List

def eraseIdx {α : Type u} : (l : List α) → (i : Nat) → List α := fun l i =>
  List.brecOn (motive := fun _ : List α => Nat → List α) l (fun x f index =>
    eraseIdx.match_1 (fun x _ =>
        List.below (motive := fun _ : List α => Nat → List α) x → List α) x index
      (fun _ _ => nil) (fun _ tail _ => tail) (fun a _ n below => cons a (below.fst n)) f) i

end Omega.List

port_structural_code List.eraseIdx on_arg 2
port_proof List.eraseIdx_nil by_reflexivity
port_proof List.eraseIdx_cons_zero by_reflexivity

port_definition List.take.match_1 with_native_code
port_definition List.drop._f
port_definition List.drop
port_structural_code List.drop on_arg 2
port_proof List.drop_nil

namespace Omega.List

public theorem drop_eq_nil_of_le {α : Type u} {as : List α} {i : Nat} (h : Nat.le (length as) i) :
    Eq (drop i as) nil :=
  List.rec (motive := fun l => ∀ k, Nat.le (length l) k → Eq (drop k l) nil)
    (fun k _ => drop_nil (i := k))
    (fun a l ih k => Nat.casesOn
      (motive := fun n => Nat.le (length (cons a l)) n → Eq (drop n (cons a l)) nil) k
      (fun bound => False.elim (Nat.not_succ_le_zero _ bound))
      (fun n bound => ih n (Nat.le_of_succ_le_succ bound))) as i h

end Omega.List

port_definition List.filter.match_1 with_native_code
port_definition List.getLast?.match_1 with_native_code
port_structural_code List.filter on_arg 3
port_definition List.find?._f
port_definition List.find?
port_structural_code List.find? on_arg 3
port_proof List.find?_cons by_reflexivity
port_proof List.find?_nil by_reflexivity
port_definition List.findSome?.match_1 with_native_code
port_definition List.findSome?._f
port_definition List.findSome?
port_structural_code List.findSome? on_arg 4
port_proof List.findSome?_cons by_reflexivity
port_proof List.findSome?_nil by_reflexivity
port_definition List.findRev?._f
port_definition List.findRev?
port_structural_code List.findRev? on_arg 3
port_definition List.findSomeRev?._f
port_definition List.findSomeRev?
port_structural_code List.findSomeRev? on_arg 4
port_definition List.findIdx.go.match_1 with_native_code
port_definition List.findIdx.go._f
port_definition List.findIdx.go
port_structural_code List.findIdx.go on_arg 3
port_definition List.findIdx with_native_code
port_proof List.findIdx_nil by_reflexivity
port_definition List.idxOf with_native_code
port_proof List.idxOf_nil by_reflexivity
port_definition List.findIdx?.go._f
port_definition List.findIdx?.go
port_structural_code List.findIdx?.go on_arg 3
port_definition List.findIdx? with_native_code
port_definition List.idxOf? with_native_code
port_proof List.findFinIdx?._proof_4 by_reflexivity

namespace Omega.List.findFinIdx?

private theorem indexBound {α : Type u} (l : List α) (a : α) (tail : List α) (i : Nat)
    (h : Eq (Nat.add (length (cons a tail)) i) (length l)) : Nat.lt i (length l) :=
  Eq.subst (motive := Nat.lt i) ((Nat.succ_add (length tail) i).symm.trans h)
    (Nat.succ_le_succ (Nat.le_add_left i (length tail)))

private theorem nextLength {α : Type u} (l : List α) (a : α) (tail : List α) (i : Nat)
    (h : Eq (Nat.add (length (cons a tail)) i) (length l)) :
    Eq (Nat.add (length tail) (Nat.succ i)) (length l) :=
  (Nat.succ_add (length tail) i).symm.trans h

end Omega.List.findFinIdx?

port_proof List.findFinIdx?._proof_1 using Omega.List.findFinIdx?.indexBound
port_proof List.findFinIdx?._proof_3 using Omega.List.findFinIdx?.nextLength
port_definition List.findFinIdx?.go.match_1 with_native_code
port_definition List.findFinIdx?.go._f
port_definition List.findFinIdx?.go
port_structural_code List.findFinIdx?.go on_arg 4
port_definition List.findFinIdx? with_native_code
port_definition List.finIdxOf? with_native_code

port_definition List.lookup.match_1 with_native_code
port_definition List.lookup._f
port_definition List.lookup
port_structural_code List.lookup on_arg 5
port_proof List.lookup_nil by_reflexivity
port_proof List.lookup_cons by_reflexivity

port_structural_code List.replicate on_arg 2 using
  fun {α} n a => Omega.Nat.casesOn (motive := fun _ => Omega.List α) n Omega.List.nil
    (fun k => Omega.List.cons a (Omega.List.replicate k a))

port_definition List.replicate.match_1 with_native_code



port_definition List.IsPrefix
port_definition List.isEqv.match_1 with_native_code
port_definition List.isEqv._f
port_definition List.isEqv
port_structural_code List.isEqv on_arg 2
port_definition List.take._f
port_definition List.take
port_structural_code List.take on_arg 2
port_definition List.lex.match_1 with_native_code
port_definition List.lex._f
port_definition List.lex._auto_1
port_definition List.lex
port_structural_code List.lex on_arg 3
port_proof List.cons_lex_cons by_reflexivity

port_definition List.countP.go._f
port_definition List.countP.go
port_structural_code List.countP.go on_arg 3
port_definition List.countP with_native_code
port_definition List.count with_native_code

port_proof List.length.eq_2 by_reflexivity
port_proof List.length.eq_1 by_reflexivity

port_definition List.filterMap.match_1
port_inductive List.Sublist
port_definition List.IsSuffix
port_definition List.IsInfix
port_structural_code List.foldr on_arg 5
port_definition List.sum with_native_code
port_definition List.prod with_native_code
port_proof List.prod_nil by_reflexivity
port_proof List.prod_cons by_reflexivity
port_proof List.prod_eq_foldr by_reflexivity

port_proof List.filterMap_cons by_reflexivity

port_proof List.replicate.eq_2 by_reflexivity

port_definition List.getLastD.match_1
port_definition List.erase._f
port_definition List.erase
port_structural_code List.erase on_arg 2
port_proof List.erase_cons by_constructive_casts

port_inductive List.Lex.below
port_proof List.Lex.brecOn
port_inductive List.Perm.below
port_proof List.Perm.brecOn

port_inductive List.Sublist.below
port_proof List.Sublist.brecOn

port_proof List.filter.eq_2 by_reflexivity

port_definition List.any.match_1 with_native_code
port_definition List.any._f
port_definition List.any
port_structural_code List.any on_arg 2
port_proof List.any_nil by_reflexivity
port_proof List.any_cons by_reflexivity
port_definition List.all._f
port_definition List.all
port_structural_code List.all on_arg 2
port_proof List.all_nil by_reflexivity
port_proof List.all_cons by_reflexivity

port_inductive List.Pairwise
port_definition List.zipWith.match_1 with_native_code
port_definition List.zipWith._f
port_definition List.zipWith
port_structural_code List.zipWith on_arg 5
port_proof List.zipWith_nil_left by_reflexivity
private theorem zipNilRight {α : Type u} {β : Type v} {γ : Type w} {xs : Omega.List α} {f : α → β → γ} :
    Omega.Eq (Omega.List.zipWith f xs Omega.List.nil) Omega.List.nil :=
  Omega.List.casesOn (motive := fun ys => Omega.Eq (Omega.List.zipWith f ys Omega.List.nil) Omega.List.nil)
    xs Omega.rfl (fun _ _ => Omega.rfl)

port_proof List.zipWith_nil_right using zipNilRight

port_definition List.zipWithAll.match_1 with_native_code with_pinned_visibility
port_definition List.zipWithAll._f with_pinned_visibility
port_definition List.zipWithAll with_pinned_visibility
port_structural_code List.zipWithAll on_arg 5
port_proof List.nil_zipWithAll by_reflexivity
port_proof List.zipWithAll_nil by_constructive_casts
port_proof List.zipWithAll_cons_cons by_reflexivity

port_proof List.length_set by_constructive_casts

port_alternative_proof List.of_concat_eq_concat from OmegaChecks.InitPort.Alternatives.List

port_definition List.eraseIdx._f
port_definition List.takeWhile._f
port_definition List.takeWhile with_pinned_visibility
port_structural_code List.takeWhile on_arg 3
port_definition List.eraseP._f
port_definition List.eraseP with_pinned_visibility
port_structural_code List.eraseP on_arg 3
port_definition List.replace.match_1 with_native_code
port_definition List.replace._f
port_definition List.replace with_pinned_visibility
port_structural_code List.replace on_arg 3
port_definition List.zipIdx._f
port_definition List.zipIdx with_pinned_visibility
port_structural_code List.zipIdx on_arg 2
port_definition List.modifyTailIdx.go._f
port_definition List.modifyTailIdx.go with_pinned_visibility
port_structural_code List.modifyTailIdx.go on_arg 3
port_definition List.modifyTailIdx with_native_code with_pinned_visibility
port_definition List.modify with_native_code with_pinned_visibility
port_definition List.insertIdx with_native_code with_pinned_visibility

port_definition List.head.match_1
port_definition List.head with_pinned_visibility
port_structural_code List.head on_arg 2 using
  fun {α} xs h => Omega.List.casesOn (motive := fun ys => Omega.Ne ys Omega.List.nil → α) xs
    (fun invalid => False.casesOn (fun _ => α) (invalid Omega.rfl)) (fun a _ _ => a) h

theorem Omega.List.getLast._proof_1 {α : Type u_1} :
    Omega.Eq (Omega.List.nil : Omega.List α) Omega.List.nil := Omega.rfl

port_definition List.getLast.match_1
port_definition List.getLast._f
port_definition List.getLast with_pinned_visibility
port_structural_code List.getLast on_arg 2 using
  fun {α} xs h => Omega.List.casesOn (motive := fun ys => Omega.Ne ys Omega.List.nil → α) xs
    (fun invalid => False.casesOn (fun _ => α) (invalid Omega.rfl))
    (fun a tail _ => Omega.List.casesOn (motive := fun _ => α) tail a (fun b rest =>
      Omega.List.getLast (Omega.List.cons b rest) (fun same =>
        Omega.Bool.ne_true_of_eq_false Omega.rfl (Omega.congrArg Omega.List.isEmpty same)))) h

port_proof List.drop_zero by_reflexivity

port_proof List.nil_lex_nil by_reflexivity
port_proof List.cons_lex_nil by_reflexivity
port_proof List.lex_nil by_constructive_casts

port_definition List.extract with_native_code with_pinned_visibility
port_proof List.take_zero by_reflexivity
port_proof List.take_nil by_constructive_casts

port_definition List.elem._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.elem keeping_private_names with_pinned_visibility
port_structural_code List.elem on_arg 4
port_definition List.contains with_native_code by_constructive_casts with_pinned_visibility
port_definition List.insert with_native_code by_constructive_casts with_pinned_visibility
port_proof List.elem_eq_true_of_mem by_constructive_rules
port_private_declaration List.mem_of_elem_eq_true.match_1_1 keeping_private_names
port_definition List.mem_of_elem_eq_true._f by_constructive_casts
port_proof List.mem_of_elem_eq_true by_constructive_rules
port_proof List.instDecidableMemOfLawfulBEq._proof_1 by_constructive_rules
port_definition List.instDecidableMemOfLawfulBEq with_native_code by_constructive_casts with_pinned_visibility
attribute [local instance] Omega.List.instDecidableMemOfLawfulBEq
port_equation_metadata List.elem
port_equation_metadata List.insert

port_inductive List.Mem.below
port_proof List.Mem.brecOn
port_inductive List.Pairwise.below
port_proof List.Pairwise.brecOn
port_definition List.Subset by_constructive_casts with_pinned_visibility
port_definition List.instHasSubset with_native_code by_constructive_casts with_pinned_visibility
port_definition List.decidableBEx.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.decidableBEx.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition List.decidableBEx.match_5 with_native_code keeping_private_names with_pinned_visibility
port_definition List.decidableBEx.match_7 with_native_code keeping_private_names with_pinned_visibility
port_definition List.decidableBEx._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.decidableBEx keeping_private_names with_pinned_visibility
port_structural_code List.decidableBEx on_arg 4
attribute [local instance] Omega.List.decidableBEx
port_definition List.decidableBAll.match_1 with_native_code
port_definition List.decidableBAll.match_3 with_native_code
port_definition List.decidableBAll.match_5 with_native_code
port_definition List.decidableBAll._f by_constructive_casts
port_definition List.decidableBAll by_constructive_casts

port_structural_code List.decidableBAll on_arg 4
attribute [local instance] Omega.List.decidableBAll

attribute [local instance] Omega.List.instHasSubset
port_definition List.Nodup by_constructive_casts with_pinned_visibility
port_proof List.pairwise_cons by_constructive_rules

port_definition List.min? with_native_code with_pinned_visibility
port_definition List.min with_pinned_visibility
port_structural_code List.min on_arg 3 using
  fun {α} inst xs h => Omega.List.casesOn (motive := fun ys => Omega.Ne ys Omega.List.nil → α) xs
    (fun invalid => False.casesOn (fun _ => α) (invalid Omega.rfl))
    (fun a tail _ => Omega.List.foldl (@Omega.Min.min α inst) a tail) h
port_definition List.max? with_native_code with_pinned_visibility
port_definition List.max with_pinned_visibility
port_structural_code List.max on_arg 3 using
  fun {α} inst xs h => Omega.List.casesOn (motive := fun ys => Omega.Ne ys Omega.List.nil → α) xs
    (fun invalid => False.casesOn (fun _ => α) (invalid Omega.rfl))
    (fun a tail _ => Omega.List.foldl (@Omega.Max.max α inst) a tail) h

port_proof List.sum_cons by_reflexivity
port_proof List.sum_nil by_reflexivity

port_proof List.drop_succ_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.dropLast.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.intersperse._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.intersperse keeping_private_names with_pinned_visibility
port_structural_code List.intersperse on_arg 3 keeping_private_names
port_definition List.intercalate with_native_code keeping_private_names with_pinned_visibility

port_definition List.range'.match_1 with_native_code with_pinned_visibility
port_definition List.range'._f with_pinned_visibility
port_definition List.range' with_pinned_visibility
port_structural_code List.range' on_arg 2
port_proof List.range'_zero by_reflexivity
port_proof List.range'_one by_reflexivity
port_proof List.range'_succ by_reflexivity

port_definition List.splitAt.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.splitAt.go._f keeping_private_names with_pinned_visibility
port_definition List.splitAt.go keeping_private_names with_pinned_visibility
port_structural_code List.splitAt.go on_arg 3
port_proof List.take_succ_cons by_reflexivity with_pinned_visibility
port_definition List.splitAt with_native_code keeping_private_names with_pinned_visibility

port_definition List.dropLast._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.dropLast keeping_private_names with_pinned_visibility
port_structural_code List.dropLast on_arg 2
port_proof List.dropLast_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.head.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.length_dropLast_cons.match_1_1 by_constructive_rules keeping_private_names
port_proof List.length_dropLast_cons._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_dropLast_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.dropLast.match_1.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.dropLast.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.intersperse.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.leftpad with_native_code keeping_private_names with_pinned_visibility
port_definition List.rightpad with_native_code keeping_private_names with_pinned_visibility
port_proof List.eraseIdx_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility

theorem Omega.List.getLast._proof_2 {α : Type u} (b : α) (as : Omega.List α)
    (h : Eq (Omega.List.cons b as) Omega.List.nil) :
    Omega.List.noConfusionType Omega.False (Omega.List.cons b as) (Omega.List.nil (α := α)) :=
  Omega.List.noConfusion rfl (Omega.heq_of_eq h)
port_definition List.getLast? with_native_code keeping_private_names with_pinned_visibility

port_proof List.flatMap.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_definition List.zip with_native_code keeping_private_names with_pinned_visibility
port_proof List.zip_nil_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zip.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.unzip.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.unzip.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition List.unzip._f keeping_private_names with_pinned_visibility
port_definition List.unzip keeping_private_names with_pinned_visibility
port_structural_code List.unzip on_arg 3 keeping_private_names
port_definition List.range.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.range.loop._f keeping_private_names with_pinned_visibility
port_definition List.range.loop keeping_private_names with_pinned_visibility
port_structural_code List.range.loop on_arg 1 keeping_private_names
port_definition List.range with_native_code keeping_private_names with_pinned_visibility
port_proof List.zipIdx_cons by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.map.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.replace_cons by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.dropLast.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility

port_definition List.isPrefixOf.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.isPrefixOf._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.isPrefixOf keeping_private_names with_pinned_visibility
port_structural_code List.isPrefixOf on_arg 3
port_definition List.isInfixOf_internal._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.isInfixOf_internal keeping_private_names with_pinned_visibility
port_structural_code List.isInfixOf_internal on_arg 4

port_definition List.Sublist.cons₂ with_native_code keeping_private_names with_pinned_visibility
port_definition List.and with_native_code keeping_private_names with_pinned_visibility
port_proof List.and_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.and_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverseAux.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
/- Open in Init.Data.List.Basic. The upstream backward_defeq rules for
List.appendTR.eq_1, List.filterTR.eq_1, List.leftpadTR.eq_1,
List.lengthTR.eq_1 and List.mapTR.eq_1
require conversion to their accumulator or fold bodies. The pointwise proofs in
OmegaChecks.InitPort.Alternatives.List.Implementations establish equality for
each input. Restoring reflexivity with those bodies also requires constructive
proofs of the corresponding whole-function compiler equations. -/
port_alternative_proof List.append_eq_appendTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.beq.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.beq.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.beq.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_cons_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_cons₂ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_nil_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_nil_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.decidableLE._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.decidableLE with_native_code keeping_private_names with_pinned_visibility
port_proof List.dropLast.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_cons₂ by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.dropWhile._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.dropWhile keeping_private_names with_pinned_visibility
port_structural_code List.dropWhile on_arg 3 keeping_private_names
port_proof List.dropWhile_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.elem.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.instEmptyCollection with_native_code keeping_private_names with_pinned_visibility
port_proof List.empty_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.erase.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.erase.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLastD.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.erase.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.eraseDupsBy.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseDupsBy.loop keeping_private_names with_pinned_visibility
port_structural_code List.eraseDupsBy.loop on_arg 3 keeping_private_names
port_definition List.eraseDupsBy with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseDups with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseRepsBy.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseRepsBy.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseRepsBy.loop keeping_private_names with_pinned_visibility
port_structural_code List.eraseRepsBy.loop on_arg 4 keeping_private_names
port_definition List.eraseRepsBy with_native_code keeping_private_names with_pinned_visibility
port_definition List.eraseReps with_native_code keeping_private_names with_pinned_visibility
port_proof List.erase_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.extract_eq_take_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.extract_eq_drop_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.filter._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.filter.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.filterTR.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.filterTR.loop keeping_private_names with_pinned_visibility
port_structural_code List.filterTR.loop on_arg 3 keeping_private_names
port_alternative_definition List.filterTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_private_declaration List.filter.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.filterTR_loop_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterTR.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterTR.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.reverseAux.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.filterTR.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filter_eq_filterTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.getLast?_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.getLastD with_native_code keeping_private_names with_pinned_visibility
port_proof List.getLastD_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLastD_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.instAssociativeHAppend by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.instDecidablePairwise.match_5 with_native_code keeping_private_names with_pinned_visibility
port_definition List.instDecidablePairwise.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition List.instDecidablePairwise.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.instDecidablePairwise._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.instDecidablePairwise keeping_private_names with_pinned_visibility
port_structural_code List.instDecidablePairwise on_arg 4 keeping_private_names
port_definition List.instDecidableRelSubsetOfDecidableEq with_native_code keeping_private_names with_pinned_visibility
port_proof List.instLawfulIdentityHAppendNil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.intersperseTR.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.intersperseTR with_native_code keeping_private_names with_pinned_visibility
port_proof List.intersperseTR.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperseTR.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse_cons₂ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperseTR.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
/- Open: List.intersperse_eq_intersperseTR equates the two complete functions. The pinned
proof uses funext, and a constructive proof for the pinned definitions is pending. -/
port_proof List.intersperse_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse_single by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intersperse_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv_cons_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv_cons₂ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv_nil_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv_nil_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.isPerm._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.isPerm keeping_private_names with_pinned_visibility
port_structural_code List.isPerm on_arg 3 keeping_private_names
port_proof List.isPrefixOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.isPrefixOf.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.isPrefixOf.match_1.eq_2 by_constructive_rules keeping_private_names
port_proof List.isPrefixOf.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPrefixOf.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPrefixOf.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.isPrefixOf?._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.isPrefixOf? keeping_private_names with_pinned_visibility
port_structural_code List.isPrefixOf? on_arg 3 keeping_private_names
port_proof List.isPrefixOf_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPrefixOf_cons_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPrefixOf_cons₂ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPrefixOf_nil_left by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.isSublist.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.isSublist._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.isSublist keeping_private_names with_pinned_visibility
port_structural_code List.isSublist on_arg 3 keeping_private_names
port_definition List.isSuffixOf with_native_code keeping_private_names with_pinned_visibility
port_proof List.isSuffixOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.isSuffixOf? with_native_code keeping_private_names with_pinned_visibility
port_proof List.isSuffixOf_nil_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.leftpad.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.replicateTR.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.replicateTR.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.replicateTR.loop keeping_private_names with_pinned_visibility
port_structural_code List.replicateTR.loop on_arg 3 keeping_private_names
port_alternative_definition List.leftpadTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_proof List.replicateTR_loop_replicate_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replicateTR.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.replicateTR_loop_eq.match_1_1 by_constructive_rules keeping_private_names
port_proof List.replicate.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.replicateTR_loop_eq._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.replicateTR_loop_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.leftpad_eq_leftpadTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.lengthTRAux.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.lengthTRAux.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.length_eq_lengthTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.map.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.mapTR.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.mapTR.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.mapTR.loop keeping_private_names with_pinned_visibility
port_structural_code List.mapTR.loop on_arg 4 keeping_private_names
port_alternative_definition List.mapTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_proof List.mapTR_loop_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapTR.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mapTR.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mapTR.loop.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.mapTR.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.map_eq_mapTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.modifyTailIdx_succ_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.modifyTailIdx_succ_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.modifyTailIdx_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nil_lex_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.removeAll with_native_code keeping_private_names with_pinned_visibility
port_proof List.nil_removeAll by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.nodupDecidable with_native_code keeping_private_names with_pinned_visibility
port_definition List.or with_native_code keeping_private_names with_pinned_visibility
port_proof List.or_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.or_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.partition.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.partition.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.partition.loop keeping_private_names with_pinned_visibility
port_structural_code List.partition.loop on_arg 3 keeping_private_names
port_definition List.partition with_native_code keeping_private_names with_pinned_visibility
port_definition List.range'TR.go.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.range'TR.go._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.range'TR.go keeping_private_names with_pinned_visibility
port_structural_code List.range'TR.go on_arg 2 keeping_private_names
port_alternative_definition List.range'TR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_proof List.range'TR.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.range'TR.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.range'TR.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.range'TR.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.range'_eq_range'TR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.range_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replace_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.replicate.match_1.splitter by_constructive_rules keeping_private_names
port_definition List.replicate._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.replicate.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_definition List.replicateTR from OmegaChecks.InitPort.Alternatives.List.Implementations keeping_private_names
port_proof List.replicateTR.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.replicateTR.loop.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.replicateTR.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.replicate_eq_replicateTR from OmegaChecks.InitPort.Alternatives.List.Implementations by_constructive_rules keeping_private_names
port_proof List.reverse.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverseAux.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.reverseAux._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.reverseAux.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.rightpad.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.rotateLeft with_native_code keeping_private_names with_pinned_visibility
port_proof List.rotateLeft_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.rotateRight with_native_code keeping_private_names with_pinned_visibility
port_proof List.rotateRight_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.set.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.set.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.span.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.span.loop keeping_private_names with_pinned_visibility
port_structural_code List.span.loop on_arg 3 keeping_private_names
port_definition List.span with_native_code keeping_private_names with_pinned_visibility
port_definition List.splitBy.loop.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.splitBy.loop._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.splitBy.loop keeping_private_names with_pinned_visibility
port_structural_code List.splitBy.loop on_arg 3 keeping_private_names
port_definition List.splitBy with_native_code keeping_private_names with_pinned_visibility
port_proof List.sum_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.takeWhile_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.unzipTR.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.unzipTR with_native_code keeping_private_names with_pinned_visibility
port_proof List.unzip_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.unzipTR.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
/- Open: List.unzip_eq_unzipTR equates the two complete functions. The pinned
proof uses funext, and a constructive proof for the pinned definitions is pending. -/
port_proof List.unzip_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipIdx_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWith.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.zipWith.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.zipWith.match_1.eq_2 by_constructive_rules keeping_private_names
port_proof List.zipWith.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWith.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zipWith_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zip_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.zip_nil_left by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.«term_<+:_» with_native_code keeping_private_names with_pinned_visibility
port_definition List.«term_<+_» with_native_code keeping_private_names with_pinned_visibility
port_definition List.«term_<:+:_» with_native_code keeping_private_names with_pinned_visibility
port_definition List.«term_<:+_» with_native_code keeping_private_names with_pinned_visibility
port_definition List.«term_~_» with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.List.instBEq
attribute [instance] Omega.List.instReflBEq
attribute [instance] Omega.List.instLawfulBEq
attribute [instance] Omega.List.decidableLex
attribute [instance] Omega.List.instLT
attribute [instance] Omega.List.decidableLT
attribute [instance] Omega.List.instLE
attribute [instance] Omega.List.decidableLE
attribute [instance] Omega.List.instAppend
attribute [instance] Omega.List.instLawfulIdentityHAppendNil
attribute [instance] Omega.List.instAssociativeHAppend
attribute [instance] Omega.List.instEmptyCollection
attribute [instance] Omega.List.instMembership
attribute [instance] Omega.List.instDecidableMemOfLawfulBEq
attribute [instance] Omega.List.decidableBEx
attribute [instance] Omega.List.decidableBAll
attribute [instance] Omega.List.instHasSubset
attribute [instance] Omega.List.instDecidableRelSubsetOfDecidableEq
attribute [instance] Omega.List.instDecidablePairwise
attribute [instance] Omega.List.nodupDecidable

port_alternative_proof List.append.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.concat.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.length.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.lengthTRAux.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.map.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.length_nil
port_grind_pattern List.length_cons
port_grind_pattern List.length_set
port_grind_pattern List.foldl_nil
port_grind_pattern List.foldl_cons
port_grind_pattern List.isEqv_nil_nil
port_grind_pattern List.isEqv_nil_cons
port_grind_pattern List.isEqv_cons_nil
port_grind_pattern List.isEqv_cons_cons
port_grind_pattern List.getLast?_nil
port_grind_pattern List.head_cons
port_grind_pattern List.head?_nil
port_grind_pattern List.head?_cons
port_grind_pattern List.tail_nil
port_grind_pattern List.tail_cons
port_grind_pattern List.tail?_nil
port_grind_pattern List.tail?_cons
port_grind_pattern List.map_nil
port_grind_pattern List.map_cons
port_grind_pattern List.filter_nil
port_grind_pattern List.filterMap_nil
port_grind_pattern List.filterMap_cons
port_grind_pattern List.foldr_nil
port_grind_pattern List.foldr_cons
port_grind_pattern List.reverse_nil
port_grind_pattern List.nil_append
port_grind_pattern List.cons_append
port_grind_pattern List.append_nil
port_grind_pattern List.length_append
port_grind_pattern List.append_assoc
port_grind_pattern List.concat_eq_append
port_grind_pattern List.reverse_cons
port_grind_pattern List.flatten_nil
port_grind_pattern List.flatten_cons
port_grind_pattern List.flatMap_nil
port_grind_pattern List.flatMap_cons
port_grind_pattern List.flatMap_append
port_grind_pattern List.replicate_zero
port_grind_pattern List.replicate_succ
port_grind_pattern List.length_replicate
port_grind_pattern List.leftpad.eq_1
port_grind_pattern List.rightpad.eq_1
port_grind_pattern List.isEmpty_nil
port_grind_pattern List.isEmpty_cons
port_grind_pattern List.elem_nil
port_grind_pattern List.take_nil
port_grind_pattern List.take_zero
port_grind_pattern List.take_succ_cons
port_grind_pattern List.drop_nil
port_grind_pattern List.drop_zero
port_grind_pattern List.drop_succ_cons
port_grind_pattern List.dropLast_nil
port_grind_pattern List.dropLast_singleton
port_grind_pattern List.dropLast_cons_cons
port_grind_pattern List.isPrefixOf_nil_left
port_grind_pattern List.isPrefixOf_cons_nil
port_grind_pattern List.isPrefixOf_cons_cons
port_grind_pattern List.isSuffixOf_nil_left
port_grind_pattern List.replace_nil
port_grind_pattern List.replace_cons
port_grind_pattern List.erase_nil
port_grind_pattern List.erase_cons
port_grind_pattern List.eraseIdx_nil
port_grind_pattern List.eraseIdx_cons_zero
port_grind_pattern List.eraseIdx_cons_succ
port_grind_pattern List.find?_nil
port_grind_pattern List.find?_cons
port_grind_pattern List.findSome?_nil
port_grind_pattern List.findSome?_cons
port_grind_pattern List.findIdx_nil
port_grind_pattern List.lookup_nil
port_grind_pattern List.lookup_cons
port_grind_pattern List.any_nil
port_grind_pattern List.any_cons
port_grind_pattern List.all_nil
port_grind_pattern List.all_cons
port_grind_pattern List.sum_nil
port_grind_pattern List.sum_cons
port_grind_pattern List.prod_nil
port_grind_pattern List.prod_cons
port_grind_pattern List.range_zero
port_grind_pattern List.range'_zero
port_grind_pattern List.range'_one
