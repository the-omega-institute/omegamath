/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison
-/
module
prelude
import all OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.DecidableEq
import OmegaInit.Data.List.Nat.Basic
import OmegaInit.Data.List.Nat.Modify
import OmegaInit.Data.Nat.Internal.Linear
import OmegaInit.Data.Prod
import OmegaInit.TacticsExtra
import OmegaInit.Grind.Util
import OmegaInit.Omega
import OmegaInit.Data.Nat.Simproc
import OmegaInit.ByCases
import all OmegaInit.Data.List.Control
import OmegaInit.Ext
import OmegaInit.Data.List.Nat.TakeDrop
import OmegaInit.Data.List.Zip
import OmegaInit.Data.List.Find
import OmegaInit.Data.List.Range
import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.ToArray
public import OmegaInit.Core
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.List.BasicAux
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.List.TakeDrop
public import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.BEq
public import OmegaInit.Data.Nat.MinMax
import OmegaInit.Control.Lawful.Basic
import OmegaInit.Data.Bool
import OmegaInit.Data.Option.Lemmas
import all OmegaInit.Data.Array.Basic

noncomputable section

@[expose] public section

namespace Omega.Array

attribute [local semireducible] Array.eraseIdxIfInBounds

/- Open original function equalities: Array.filterMap_some_fun, Array.map_const_fun,
Array.map_id_fun and Array.map_id_fun'. Their pointwise statements are available as
Array.filterMap_some, Array.map_const and Array.map_id.

Array.foldlM_congr and Array.foldrM_congr each imply function extensionality.
Array.isEqv_eq implies ContainerEquality.ArrayEquality. On a singleton input,
Array.findM?_toList and Array.findSomeM?_toList require the Boolean and optional fusion
equations in MonadicTraversal.SingletonSearch.

Array.mapM_eq_mapM_toList, Array.toList_mapM and List.mapM_toArray are equivalent at
their original universes by the two representation changes below. Array.mapM_eq_foldlM
also remains open for an arbitrary lawful monad. List.foldlM_push_eq_append and
List.foldrM_push_eq_append are equivalent by reversing the input. -/
private theorem mapMRep {m : Type u → Type v} [Monad m] [LawfulMonad m] {β : Type u}
    (a : m (Array β)) (l : m (List β)) :
    Iff (Eq (Functor.map Array.toList a) l) (Eq a (Functor.map List.toArray l)) :=
  Iff.intro
    (fun h => (id_map a).symm.trans ((Functor.map_map Array.toList List.toArray a).symm.trans
      (congrArg (Functor.map List.toArray) h)))
    (fun h => (congrArg (Functor.map Array.toList) h).trans
      ((Functor.map_map List.toArray Array.toList l).trans (id_map l)))

private theorem mapMListOutputIff {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β : Type u} (f : α → m β) (xs : Array α) :
    Iff (Eq (Functor.map Array.toList (Array.mapM f xs)) (List.mapM f xs.toList))
      (Eq (Array.mapM f xs) (Functor.map List.toArray (List.mapM f xs.toList))) :=
  mapMRep _ _

private theorem mapMListInputIff {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β : Type u} (f : α → m β) :
    Iff (∀ l : List α, Eq (Array.mapM f l.toArray) (Functor.map List.toArray (List.mapM f l)))
      (∀ xs : Array α, Eq (Array.mapM f xs) (Functor.map List.toArray (List.mapM f xs.toList))) :=
  Iff.intro (fun h xs => h xs.toList) (fun h l => h l.toArray)

private theorem foldAppendIff {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w}
    {β : Type u} (f : α → m β) (start : Array β) :
    Iff (∀ l : List α, Eq
          (List.foldrM (fun a xs => Functor.map (Array.push xs) (f a)) start l)
          (Bind.bind (List.mapM f l.reverse) (fun ys => Pure.pure (Array.append start ys.toArray))))
        (∀ l : List α, Eq
          (List.foldlM (fun xs a => Functor.map (Array.push xs) (f a)) start l)
          (Bind.bind (List.mapM f l) (fun ys => Pure.pure (Array.append start ys.toArray)))) :=
  Iff.intro (fun h l => List.foldrM_reverse.symm.trans
    ((h l.reverse).trans (congrArg
      (fun xs => Bind.bind (List.mapM f xs) (fun ys => Pure.pure (Array.append start ys.toArray)))
      (List.reverse_reverse l))))
    (fun h l => List.foldlM_reverse.symm.trans (h l.reverse))

theorem toList_inj {α : Type u_1} {xs ys : Array α} :
    Iff (Eq (Array.toList xs) (Array.toList ys)) (Eq xs ys) :=
  Iff.intro ext' (congrArg Array.toList)

theorem toList_eq_nil_iff {α : Type u_1} {xs : Array α} :
    Iff (Eq (Array.toList xs) List.nil) (Eq xs Array.empty) :=
  toList_inj

set_option relaxedAutoImplicit true in
theorem eq_empty_of_size_eq_zero (h : Eq (Array.size xs) Nat.zero) :
    Eq xs Array.empty := ext' (List.eq_nil_of_length_eq_zero h)

set_option relaxedAutoImplicit true in
theorem size_eq_zero_iff : Iff (Eq (Array.size xs) Nat.zero) (Eq xs Array.empty) :=
  Iff.intro eq_empty_of_size_eq_zero (congrArg Array.size)

set_option relaxedAutoImplicit true in
theorem eq_empty_iff_size_eq_zero : Iff (Eq xs Array.empty) (Eq (Array.size xs) Nat.zero) :=
  size_eq_zero_iff.symm

theorem toList_eraseIdxIfInBounds {α : Type u_1} {xs : Array α} {i : Nat} :
    Eq (Array.toList (Array.eraseIdxIfInBounds xs i)) (List.eraseIdx (Array.toList xs) i) := Omega.rfl

private theorem mapSection {α : Type u} {β : Type v} (pack : α → β) (unpack : β → α)
    (h : ∀ x, Eq (pack (unpack x)) x) (xs : List β) :
    Eq (List.map pack (List.map unpack xs)) xs := List.map_map.trans (List.map_id'' h xs)

theorem array₂_induction {α : Type u_1} (P : Array (Array α) → Prop)
    (of : ∀ (xss : List (List α)), P (List.toArray (List.map List.toArray xss)))
    (xss : Array (Array α)) : P xss :=
  let roundtrip := mapSection List.toArray Array.toList (fun _ => Omega.rfl) (Array.toList xss)
  Eq.subst (motive := P) (congrArg List.toArray roundtrip) (of (List.map Array.toList (Array.toList xss)))

theorem array₃_induction {α : Type u_1} (P : Array (Array (Array α)) → Prop)
    (of : ∀ (xss : List (List (List α))),
      P (List.toArray (List.map List.toArray (List.map (List.map List.toArray) xss))))
    (xss : Array (Array (Array α))) : P xss :=
  array₂_induction P (fun lists =>
    let roundtrip := mapSection (List.map List.toArray) (List.map Array.toList)
      (mapSection List.toArray Array.toList (fun _ => Omega.rfl)) lists
    Eq.subst (motive := fun ys => P (List.toArray (List.map List.toArray ys))) roundtrip
      (of (List.map (List.map Array.toList) lists))) xss

end Omega.Array

port_proof Array.length_toList by_reflexivity
port_proof Array.singleton_eq_toArray_singleton by_reflexivity

port_proof Option.getD.eq_1 by_reflexivity
port_proof Option.getD.eq_2 by_reflexivity

port_alternative_proof Array.toList_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.size_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.map_push from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof List.map_toArray from OmegaChecks.InitPort.Alternatives.MonadicLists
port_alternative_proof Array.map_id'' from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.map_empty by_reflexivity
port_alternative_proof Array.map_eq_empty_iff from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.eq_empty_of_map_eq_empty

namespace Omega.Array

public theorem map_id {α : Type u_1} (xs : Array α) : Eq (map id xs) xs :=
  map_id'' (fun _ => Omega.rfl) xs

public theorem map_map {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : α → β} {g : β → γ} {as : Array α} :
    Eq (map g (map f as)) (map (fun x => g (f x)) as) :=
  ext' (toList_map.trans ((congrArg (List.map g) toList_map).trans (List.map_map.trans toList_map.symm)))

public theorem size_append {α : Type u_1} {xs ys : Array α} :
    Eq (size (Array.append xs ys)) (Nat.add (size xs) (size ys)) :=
  (congrArg List.length toList_append).trans List.length_append

public theorem map_append {α : Type u_1} {β : Type u_2} {f : α → β} {xs ys : Array α} :
    Eq (map f (Array.append xs ys)) (Array.append (map f xs) (map f ys)) :=
  let right := congrArg (List.append (List.map f xs.toList)) (toList_map (xs := ys) (f := f)).symm
  let left := congrArg (fun l => List.append l (map f ys).toList) (toList_map (xs := xs) (f := f)).symm
  ext' (toList_map.trans ((congrArg (List.map f) toList_append).trans
    (List.map_append.trans (right.trans (left.trans toList_append.symm)))))

public theorem toArray_eq_append_iff {α : Type u_1} {xs : List α} {as bs : Array α} :
    Iff (Eq (List.toArray xs) (Array.append as bs)) (Eq xs (List.append as.toList bs.toList)) :=
  Iff.intro (fun h => (congrArg Array.toList h).trans toList_append) (fun h => ext' (h.trans toList_append.symm))

public theorem append_eq_toArray_iff {α : Type u_1} {xs ys : Array α} {as : List α} :
    Iff (Eq (Array.append xs ys) (List.toArray as)) (Eq (List.append xs.toList ys.toList) as) :=
  Iff.intro (fun h => toList_append.symm.trans (congrArg Array.toList h)) (fun h => ext' (toList_append.trans h))

public theorem append_eq_empty_iff {α : Type u_1} {xs ys : Array α} :
    Iff (Eq (Array.append xs ys) Array.empty) (And (Eq xs Array.empty) (Eq ys Array.empty)) :=
  Iff.intro (fun h =>
    let e := List.append_eq_nil_iff.mp (toList_append.symm.trans (congrArg Array.toList h))
    And.intro (ext' e.left) (ext' e.right))
    (fun h => ext' (toList_append.trans (List.append_eq_nil_iff.mpr (And.intro (congrArg Array.toList h.left)
      (congrArg Array.toList h.right)))))

public theorem empty_eq_append_iff {α : Type u_1} {xs ys : Array α} :
    Iff (Eq Array.empty (Array.append xs ys)) (And (Eq xs Array.empty) (Eq ys Array.empty)) :=
  Iff.intro (fun h => append_eq_empty_iff.mp h.symm) (fun h => (append_eq_empty_iff.mpr h).symm)

end Omega.Array

port_proof Array.map_singleton by_reflexivity
port_proof Array.map_id' using Omega.Array.map_id


/- Open: Array.eq_or_ne_mem_of_mem and Array.eq_push_append_of_mem each imply
equality cases for all element types. In the first law, membership of a in
#[a].push b yields a = b or a ≠ b. In the second, a split at the first a in
#[b, a] decides the same equality from its prefix. Conversely, comparison in
the chosen carrier suffices for each conclusion. See
FiniteMembership.arrayMemberIffEqualityCases and
FiniteMembership.firstArrayMemberIffEqualityCases. -/

/- Open monadic predicates. Array.allM_toList, List.allM_toArray and List.allM_toArray'
imply SingletonAll.ReaderEquality on the one-element input. The list branches on the
Boolean predicate, and the array negates a search for failure. The reader functions
agree on both Boolean constructors. Their equality as functions remains open. -/

/- Open monadic searches. Array.findSomeRevM?_eq_findSomeM?_reverse is equivalent to
List.findSomeM?_toArray. Array.findRevM?_eq_findM?_reverse is equivalent to
List.findM?_toArray given List.findRevM?_toArray. That premise is equivalent to
List.findM?_eq_findSomeM?, which changes the Boolean branch into a search for
a tagged option. ReverseSearch.optionIff, boolIff and predicateIff prove these
relations using the ported reverse search and the involution on lists. -/

port_alternative_proof Array.beq_empty_eq from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.empty_beq_eq from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.size_eq_of_beq from OmegaChecks.InitPort.Alternatives.Array

port_alternative_proof Array.push_beq_push from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.replicate_beq_replicate from OmegaChecks.InitPort.Alternatives.Array

port_proof Array.size_empty by_reflexivity
port_proof Array.size_singleton by_reflexivity
port_proof Array.size_pos_iff
port_proof Array.push_empty by_reflexivity
port_proof Array.isEmpty_empty by_reflexivity

port_alternative_proof Array.push_eq_append from OmegaChecks.InitPort.Alternatives.Extract
port_proof Array.append_singleton by_reflexivity
port_proof Array.push_eq_append_singleton by_reflexivity
port_proof Array.append_singleton_assoc
port_proof Array.eq_empty_of_append_eq_empty

port_proof Array.size_replicate
port_proof Array.toList_replicate by_reflexivity
port_proof Array.replicate_zero by_reflexivity
port_proof Array.replicate_one by_reflexivity

namespace Omega.Array

private theorem replicatePush {n : Nat} {α : Type u} {a : α} :
    Eq (replicate (Nat.add n (Nat.succ Nat.zero)) a) ((replicate n a).push a) :=
  ext' (List.replicate_succ'.trans toList_push.symm)

private theorem replicateCons {n : Nat} {α : Type u} {a : α} :
    Eq (replicate (Nat.add n (Nat.succ Nat.zero)) a) (Array.append (Array.push Array.empty a) (replicate n a)) :=
  ext' (List.replicate_succ.trans (toList_append (xs := Array.push Array.empty a) (ys := replicate n a)).symm)

private theorem replicateAppend {n : Nat} {α : Type u} {a : α} {m : Nat} :
    Eq (Array.append (replicate n a) (replicate m a)) (replicate (Nat.add n m) a) :=
  ext' (toList_append.trans List.replicate_append_replicate)

private theorem mapReplicate {n : Nat} {α : Type u} {a : α} {β : Type v} {f : α → β} :
    Eq (map f (replicate n a)) (replicate n (f a)) :=
  ext' (toList_map.trans List.map_replicate)

end Omega.Array

port_proof Array.replicate_succ' using Omega.Array.replicateCons
port_proof Array.replicate_succ using Omega.Array.replicatePush
port_proof Array.replicate_append_replicate using Omega.Array.replicateAppend
port_proof Array.map_replicate using Omega.Array.mapReplicate

namespace Omega.Array

public theorem getElem_singleton {α : Type u_1} {a : α} {i : Nat} (h : Nat.lt i (Nat.succ Nat.zero)) :
    Eq (@GetElem.getElem _ _ _ _ Array.instGetElemNatLtSize (List.toArray (List.cons a List.nil)) i h) a :=
  let xs := List.toArray (List.cons a List.nil)
  Nat.casesOn (motive := fun j => ∀ hj : Nat.lt j (Nat.succ Nat.zero),
    Eq (@GetElem.getElem _ _ _ _ Array.instGetElemNatLtSize xs j hj) a) i
    (fun _ => Omega.rfl) (fun j hj => False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hj))) h

end Omega.Array
port_proof Array.lt_of_getElem by_reflexivity

port_proof Array.anyM.eq_1 by_reflexivity

port_alternative_proof Array.any_toList from OmegaChecks.InitPort.Alternatives.ArrayPredicates
port_proof Array.all_eq_not_any_not by_reflexivity

port_alternative_proof Array.mem_map from OmegaChecks.InitPort.Alternatives.MonadicLists
port_proof Array.mem_map_of_mem

port_alternative_proof Array.toList_filter' from OmegaChecks.InitPort.Alternatives.Array
port_proof Array.toList_filter by_constructive_casts
port_alternative_proof Array.toList_filterMap' from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.toList_filterMap from OmegaChecks.InitPort.Alternatives.Array

port_proof Array.getElem_set_ne._proof_1 by_constructive_casts
port_proof Array.getElem_set_ne by_constructive_casts
port_proof Array.getElem?_set_ne by_constructive_casts
port_proof Array.getElem_set_self._proof_1 by_constructive_casts
port_proof Array.getElem_set_self by_constructive_casts
port_proof Array.getElem?_set_self by_constructive_casts
port_proof Array.getElem?_set by_constructive_casts
port_proof Array.getElem?_swap by_constructive_casts
port_proof Array.getElem?_eq_getElem by_constructive_casts
port_alternative_proof Array.toList_reverse from OmegaChecks.InitPort.Alternatives.ArrayReverse

namespace Omega.Array
private theorem enumerationSize {α : Type u} {n : Nat} {f : Fin n → α} : Eq (ofFn f).size n :=
  let go : ∀ (i : Nat) (h : Nat.le i n) (acc : Array α), Eq (ofFn.go f acc i h).size (Nat.add acc.size i) :=
    fun i => Nat.rec (motive := fun i => ∀ (h : Nat.le i n) (acc : Array α),
      Eq (ofFn.go f acc i h).size (Nat.add acc.size i))
      (fun _ _ => Omega.rfl) (fun j ih h acc =>
        (ih (Nat.le_of_succ_le h) _).trans
          ((congrArg (fun z => Nat.add z j) (size_push _)).trans (Nat.succ_add acc.size j))) i
  (go n (Nat.le_refl _) (Array.emptyWithCapacity n)).trans (Nat.zero_add n)
end Omega.Array
port_proof Array.size_ofFn using Omega.Array.enumerationSize

port_alternative_proof Array.size_reverse from OmegaChecks.InitPort.Alternatives.ArrayReverse
port_proof Array.extract.loop.eq_def by_pointwise_recursion
port_proof Array.extract.loop.eq_1 by_constructive_casts
port_proof Array.extract_loop_zero by_constructive_casts
port_proof Array.extract_loop_succ by_constructive_casts
port_proof Array.extract_loop_of_ge by_constructive_casts

port_alternative_proof Array.toList_extract from OmegaChecks.InitPort.Alternatives.Extract
port_proof List.extract_toArray by_constructive_casts

port_proof Array.getElem_push_lt._proof_3 by_constructive_casts
port_proof Array.getElem_push_lt by_constructive_casts
port_proof Array.getElem_push_eq._proof_1 by_constructive_casts
namespace Omega.Array
private theorem lastPushed {α : Type u} {xs : Array α} {x : α} :
    Eq (@GetElem.getElem _ _ _ _ instGetElemNatLtSize (xs.push x) xs.size ((size_push x).symm ▸ Nat.lt_succ_self xs.size)) x :=
  let appendList := List.append xs.toList (List.cons x List.nil)
  let position : Nat.lt xs.size (xs.push x).size := (size_push x).symm ▸ Nat.lt_succ_self xs.size
  let inList := @getElem_congr_coll _ _ _ _ List.instGetElemNatLtLength _ appendList xs.size position
    (toList_push (xs := xs) (x := x))
  inList.trans ((List.getElem_append_right (Nat.le_refl _)).trans (@getElem_congr_idx _ _ _ _ List.instGetElemNatLtLength _ _ _ _ (Nat.sub_self xs.size)))
end Omega.Array
port_proof Array.getElem_push_eq using Omega.Array.lastPushed
port_alternative_proof Array.extract_size from OmegaChecks.InitPort.Alternatives.Extract

port_proof Array.extract_empty_of_size_le_start by_constructive_casts

port_proof Array.size_extract_loop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_extract_aux by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_extract from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules
port_proof Array.extract_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.extract_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append_left by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.getElem_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_append._proof_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.append_push by_constructive_rules

port_alternative_proof Array.toList_eraseIdx from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof List.any_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_toArray' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_toArray' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.mem_iff_getElem.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.mem_iff_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_toList_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_toArray' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_eq_true_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_contains_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.elem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableMemOfLawfulBEq with_native_code keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_ne' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.instDecidableExistsAndMemOfDecidablePred.match_1 by_constructive_rules keeping_private_names
port_proof Array.instDecidableExistsAndMemOfDecidablePred._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableExistsAndMemOfDecidablePred with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Array.anyM_loop_iff_exists from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.any_iff_exists from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.any_eq_true from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names

port_proof Array.extract_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_pop._proof_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_pop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.extract_empty_of_stop_le_start by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverse_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_reverse._proof_2 from OmegaChecks.InitPort.Alternatives.ArrayReverse by_constructive_rules keeping_private_names
port_alternative_proof Array.getElem_reverse from OmegaChecks.InitPort.Alternatives.ArrayReverse by_constructive_rules keeping_private_names
port_proof Array.getElem_set._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_push._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem?_extract._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.getElem?_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_map._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_inj by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.append_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_inj' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_inj_left' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_left_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_right_inj by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.foldl_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldlM_start_stop from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.foldl_eq_foldl_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ne_empty_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replicate_succ_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replicate_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility

private theorem Omega.Array.nonemptyOfSuccessorSize {n : Omega.Nat} {α : Type u} {xs : Omega.Array α}
    (h : Omega.Eq xs.size (Omega.Nat.add n (Omega.Nat.succ Omega.Nat.zero))) :
    Omega.Ne xs Omega.Array.empty :=
  fun empty => Omega.Nat.zero_ne_add_one n ((Omega.congrArg Omega.Array.size empty).symm.trans h)

port_proof Array.ne_empty_of_size_eq_add_one using Omega.Array.nonemptyOfSuccessorSize

port_proof Array.foldr_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.prod_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.prod_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.prod_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.prod_eq_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.prod_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.prod_reverse._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.prod_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.sum_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.sum_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.sum_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.sum_eq_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.sum_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.sum_reverse._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.sum_reverse by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Array.toList_zipWith from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.size_zipWith from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_private_declaration Array.getElem_zipWith._proof_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_zipWith._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_zipWith._proof_3 by_constructive_rules keeping_private_names
port_proof Array.getElem_zipWith._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_zipWith from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.size_zip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_zip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_push_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_push_eq_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.fst_unzip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.snd_unzip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.unzip_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.take_toArray by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.getElem?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_push_of_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_push_of_size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_push_of_size_eq_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_eq_push by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Array.findRev?_eq_find?_reverse from OmegaChecks.InitPort.Alternatives.ArrayFind by_constructive_rules keeping_private_names
port_alternative_proof Array.findSomeRev?_eq_findSome?_reverse from OmegaChecks.InitPort.Alternatives.ArrayFind by_constructive_rules keeping_private_names
port_proof Array.find?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.findSome?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.toList_flatten from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.flatten_toArray_map_toArray from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.anyM_congr from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.allM_congr from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.all_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.all_iff_forall from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.all_eq_true from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.all_toList from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof List.all_toArray' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_eq_none by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_filter_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.elem_eq_contains by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.elem_eq_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_eq_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_ofFn from OmegaChecks.InitPort.Alternatives.Range.ListSize by_constructive_rules keeping_private_names
port_proof Array.toList_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.toArray_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_range' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.toArray_range' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_range' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_range' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_iff_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_range by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_inj_right from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.mem_push_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toArray_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_back? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.mem_of_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.mem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_eq_of_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_eq_of_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.reverse_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_congr_left by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_const from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.map_const' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.erase.match_1.splitter by_constructive_rules keeping_private_names
port_proof Array.size_replace by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Array.size_shrink_loop._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration Array.size_shrink_loop by_constructive_rules keeping_private_names
port_private_declaration Array.getElem_shrink_loop._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.getElem_shrink_loop by_constructive_rules keeping_private_names
port_private_declaration Array.size_shrink._proof_1_2 by_constructive_rules keeping_private_names
port_proof Array.size_shrink by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_shrink._proof_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_shrink._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_shrink by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.shrink_eq_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_swapAt! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_swapIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.allM_eq_not_anyM_not from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules keeping_private_names
port_proof Array.all_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_bne by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.all_bne' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.all_eq_true' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.all_eq_false from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.all_eq_false' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_private_declaration Array.all_eq_true_iff_forall_mem._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.all_eq_true_iff_forall_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_flatMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_flatten' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_push' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.and_any_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.and_any_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM_loop_cons._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.anyM_loop_cons._proof_1_4 by_constructive_rules keeping_private_names
port_proof Array.anyM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM_loop_cons._unary by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM_loop_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM.loop.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM_eq_anyM_loop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM_stop_le_start by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.anyM_toList from OmegaChecks.InitPort.Alternatives.BoolSearch by_constructive_rules keeping_private_names
port_proof Array.any_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.any_beq' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.any_eq_true' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.any_eq_false' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.any_eq_not_all_not from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.any_flatMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_flatten' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_push' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.append_eq_append_iff from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.filterMap_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_eq_map by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.map_eq_append_iff._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.map_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.flatten_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.flatten_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_eq_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_push by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.back?_eq_none_iff from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_alternative_proof Array.back?_flatMap from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Array.flatten_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_append_left._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.back_append_left from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.back_append_of_size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.back_append_right._proof_1 by_constructive_rules keeping_private_names
port_proof Array.back_append_right._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.back_append_right from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.isEmpty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_iff_size_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_append._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.back_append._proof_3 by_constructive_rules keeping_private_names
port_proof Array.back_append._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.back_append from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_private_declaration Array.back_eq_getElem._proof_1 by_constructive_rules keeping_private_names
port_proof Array.back_eq_getElem._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.back_pop._proof_1 by_constructive_rules keeping_private_names
port_proof Array.back_pop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_eq_any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_iff_exists_mem_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.empty_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_iff_flatten_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_replicate_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_mem_iff_exists_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.finIdxOf?_toList._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.finIdxOf?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.findFinIdx?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatMap_assoc from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.flatMap_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_push by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatMap_reverse from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.append_left_eq_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_singleton' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_eq_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatten_reverse from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_append from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.foldl.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldlM_pure by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldlM_push from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_reverse from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldl_append from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_reverse from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_flatMap from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_flatten from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_map_hom' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldl_push from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_push' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_rel from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_reverse from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldrM_append from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldrM_start_stop from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.foldr.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldrM_pure by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldrM_push from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldrM_reverse from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_append from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_flatMap from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldr_flatten from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_map_hom' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_push from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldr_push' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_rel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_iff_forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem?_eq_none_iff from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.getElem?_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem?_push from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.getElem?_replace by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_setIfInBounds._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_setIfInBounds._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_setIfInBounds_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_setIfInBounds_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_replace._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_replace from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.getElem_replace_of_ne from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.getElem_swap._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_swap from OmegaChecks.InitPort.Alternatives.ArrayReverse by_constructive_rules keeping_private_names
port_proof Array.replicate_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_eq_flatMap from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.map_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_eq_push_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_flatMap from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.map_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_set._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_mem_push_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_or_eq_of_mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.none_eq_getElem?_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.not_all_eq_any_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.not_any_eq_all_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.or_all_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.or_all_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_append_of_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ne_empty_of_size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.prod_push._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.prod_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_eq_push_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.reverse_flatMap from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.reverse_flatten from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.reverse_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_eq_of_size_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.set_append_left._proof_1 by_constructive_rules keeping_private_names
port_proof Array.set_append_left._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.set_append_left from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_private_declaration Array.set_append_right._proof_1 by_constructive_rules keeping_private_names
port_proof Array.set_append_right._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.set_append_right from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_private_declaration Array.set_append._proof_1 by_constructive_rules keeping_private_names
port_proof Array.set_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.set_append from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.set_comm._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_comm._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_getElem_self by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.set_push from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.set_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_set._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_eq_one_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.sum_push._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.sum_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swap_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swap_swap by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.all_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.all_eq from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.instDecidableForallForallMemOfDecidablePred._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instDecidableForallForallMemOfDecidablePred with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Array.all_eq' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.all_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.any_eq_false from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.any_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.any_eq' from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.any_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.append_eq_append_iff_of_size_eq_left from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_alternative_proof Array.append_eq_append_iff_of_size_eq_right from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.append_eq_filterMap_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.append_eq_push_iff from OmegaChecks.InitPort.Alternatives.ArrayAppend by_constructive_rules keeping_private_names
port_proof Array.append_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_inj_right' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_ne_empty_of_left_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_ne_empty_of_right_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_right_eq_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back?_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_id by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.back?_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Array.back_replicate._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_singleton._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_iff_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.decide_exists_mem from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_alternative_proof Array.decide_forall_mem from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.elem_push_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.empty_eq_flatten_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.empty_of_isEmpty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_empty_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_of_mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_of_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.eq_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.exists_mem_empty.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.exists_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_mem_of_ne_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.mem_flatMap.match_1_4 by_constructive_rules keeping_private_names
port_private_declaration Array.mem_flatMap.match_1_2 by_constructive_rules keeping_private_names
port_proof Array.mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_of_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_of_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_of_mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ext_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.extract.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.extract_loop_eq_aux by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.extract_loop_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_eq_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_eq_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_push_none by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.filterMap_push.match_1 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.filterMap_push.match_1.splitter by_constructive_rules keeping_private_names
port_proof Array.filterMap_push_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_push_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_push_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_size_eq_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_id' using Omega.Array.flatMap_id
port_proof Array.flatMap_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_toArray_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_induction._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.foldlM.loop.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration Array.foldl_induction.go._unary by_constructive_rules keeping_private_names
port_private_declaration Array.foldl_induction.go by_constructive_rules keeping_private_names
port_proof Array.foldl_induction by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.forall_mem_empty.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.forall_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_push_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.eq_push_of_size_ne_zero from OmegaChecks.InitPort.Alternatives.ArrayErase by_constructive_rules keeping_private_names
port_proof Array.not_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatten_eq_push_iff from OmegaChecks.InitPort.Alternatives.ArrayErase by_constructive_rules keeping_private_names
port_proof Array.flatten_map_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatten_map_toArray_toArray from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.flatten_ne_empty_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.flatten_toArray_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldlM.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldlM_append' from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_loop_empty from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_empty from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_push' from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldlM_reverse' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldl_append' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.foldl_eq_apply_foldr._simp_1_1 by_constructive_rules keeping_private_names
port_private_declaration Array.foldl_eq_apply_foldr._simp_1_2 by_constructive_rules keeping_private_names
port_proof Array.foldl_eq_apply_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_eq_foldlM by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_reverse' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_eq_foldr_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.foldl_filterMap'.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldl_flatten' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_flip_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldl_reverse' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldl_toList_eq_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_toList_eq_map by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldrM_append' from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_private_declaration Array.isEqvAux.match_1.splitter by_constructive_rules keeping_private_names
port_proof Array.foldrM_fold_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldrM_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldrM_push' from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.foldrM_reverse' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof Array.foldr_append' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.foldr_eq_apply_foldl._simp_1_2 by_constructive_rules keeping_private_names
port_private_declaration Array.foldr_eq_apply_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.foldr_eq_apply_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_eq_foldl_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_eq_foldrM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_eq_foldr_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.foldr_flatten' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.foldr_flip_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.foldr_induction.go from OmegaChecks.InitPort.Alternatives.Array
port_alternative_proof Array.foldr_induction from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.foldr_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_push_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forIn'_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forIn_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.mem_filter from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.forall_mem_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.mem_filterMap from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules keeping_private_names
port_proof Array.forall_mem_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getD_eq_getD_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getD_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getD_getElem?_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem!_eq_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_eq_some_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_eq_some_getElem! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_eq_some_getElem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_ofFn by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem?_of_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.getElem?_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_push_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_push_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_range' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_replace_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_setIfInBounds_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_setIfInBounds_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_setIfInBounds_self_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_size_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append_left'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append_left' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append_right'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_append_right' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_eq_getElem?_get._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_eq_getElem?_get by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_eq_getElem_reverse._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.getElem_eq_getElem_reverse._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_eq_getElem_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_extract_loop_ge_aux by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_extract_loop_lt_aux by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_extract_loop_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_extract_loop_ge from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.getElem_fin_eq_getElem_toList._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_fin_eq_getElem_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_mem_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.getElem_of_append._proof_1_1 by_constructive_rules keeping_private_names
port_alternative_proof Array.getElem_of_append._proof_1 from OmegaChecks.InitPort.Alternatives.ArrayErase by_constructive_rules keeping_private_names
port_proof Array.getElem_of_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds_of_ne_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds_of_size_le_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds_of_size_le_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap_left._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap_of_ne._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swap_right._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.getElem_swap_right from OmegaChecks.InitPort.Alternatives.ArrayReverse by_constructive_rules keeping_private_names
port_proof Array.id_run_foldlM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.id_run_foldrM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.instBEq.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_eq_false_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mapM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_eq_foldl from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_proof Array.map_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_filter_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_inj from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_alternative_proof Array.mem_dite_empty_left from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.mem_dite_empty_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_flatMap_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_flatten_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.mem_iff_append.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.mem_iff_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.mem_ite_empty_left from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.mem_ite_empty_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_mem_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_of_ne_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_or_eq_of_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_or_eq_of_mem_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_push_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mem_singleton_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.modifyM.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ne_and_not_mem_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.ne_empty_iff_exists_push.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.ne_empty_iff_exists_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ne_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_ne_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ne_push_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.not_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.not_mem_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.not_mem_push_of_ne_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ofFn.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ofFn.go.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ofFn.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.ofFn.go.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.ofFn.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof Array.ofFn.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.pop_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.prod_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.prod_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.prod_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.push_eq_flatten_iff from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Array.push_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.push_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_replicate_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replace_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replicate.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.replicate_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.reverse_ne_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.self_eq_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.self_eq_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set!_eq_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.setIfInBounds_append_right._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.setIfInBounds_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.set_pop._proof_1 by_constructive_rules keeping_private_names
port_proof Array.set_pop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.singleton_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_filterMap_le by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.size_leftpad._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.size_leftpad by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.size_pos_iff_exists_push.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.size_pos_iff_exists_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_pos_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.size_rightpad._proof_1_1 by_constructive_rules keeping_private_names
port_proof Array.size_rightpad by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_swapAt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.uset_eq_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_uset by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.some_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.some_getElem_eq_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.some_getElem_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.sum_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.sum_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.sum_eq_sum_toList with_native_code keeping_private_names with_pinned_visibility
port_proof Array.sum_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swapAt!.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swapAt!_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swapAt.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swapAt_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.swapIfInBounds_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toArray_append by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.toListRev with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.toListRev.eq_1 by_reflexivity exposing_proof
port_proof Array.toListRev_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_fst_unzip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_shrink by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_snd_unzip by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.toList_zipWithAll from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_proof Array.ugetElem_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.uset.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.uset.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.anyM_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.anyM_toArray' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_push_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_push_eq_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.toListRev_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.uset_toArray by_constructive_rules keeping_private_names with_pinned_visibility
attribute [instance] Omega.Array.instDecidableForallForallMemOfDecidablePred
attribute [instance] Omega.Array.instDecidableExistsAndMemOfDecidablePred
attribute [instance] Omega.Array.instDecidableMemOfLawfulBEq

port_private_declaration Array.filterMap_replicate_of_isSome.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.isEmpty_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_filter' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_filterMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_eq_false_iff_exists_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.appendList_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mapM.map.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.filterMap_replicate._auto_7 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration List.filterMap_replicate.match_1.splitter by_constructive_rules keeping_private_names
port_proof Array.filterMap_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_replicate_of_none by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_filter_pos_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.all_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_modify by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.exists_mem_of_size_eq_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.toList_modify from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_proof List.modify_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isEmpty_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_swapIfInBounds_right by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.filterMap_flatMap from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_private_declaration List.firstM_toArray._proof_1_6 by_constructive_rules keeping_private_names
port_private_declaration Array.size_pos_iff_exists_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.exists_mem_of_size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.size_pos_iff_exists_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_filter_of_pos._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_filter_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify_of_ne._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back!_eq_back? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back!_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatten_filter_not_isEmpty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.flatten_filter_ne_empty from OmegaChecks.InitPort.Alternatives.ArrayErase by_constructive_rules
port_alternative_proof Array.filter_flatMap from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_proof Array.contains_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.firstM_toArray._proof_1_3 by_constructive_rules keeping_private_names
port_proof Array.singleton_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_filterMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_cons_eq_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mapM_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_size_eq_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.map_filterMap_some_eq_filterMap_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.setIfInBounds_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_replicate_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_filterMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_filterMap' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_cons_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.map_filterMap_of_inv from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_proof Array.foldl_cons_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.flatMap_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_filter' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.any_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.firstM_toArray._proof_1_4 by_constructive_rules keeping_private_names
port_proof Array.filterMap_replicate_of_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filterMap_replicate_of_some by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.filter_eq_push_iff._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.filterMap_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldl_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem?_modify by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forall_none_of_filterMap_eq_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_replicate_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify_self._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.append_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.appendList_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.set_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.filter_eq_self by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.filterMap_eq_push_iff._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.foldl_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.modify.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.toArray_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.contains_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.foldr_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem_modify_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.eq_push_pop_back!_of_size_ne_zero._simp_1_1 by_constructive_rules keeping_private_names
port_proof Array.eq_push_pop_back!_of_size_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Array.singleton_eq_append_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.flatten_replicate_empty from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.flatten_replicate_singleton from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.flatten_replicate_replicate from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.flatMap_replicate from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.size_filterMap_pos_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.size_filterMap_lt_size_iff_exists from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.filter_eq_append_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.size_filter_lt_size_iff_exists from OmegaChecks.InitPort.Alternatives.ArrayPredicates by_constructive_rules
port_proof Array.map_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.isPrefixOf_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.toList_takeWhile by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_filterMap_of_eq_some._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.back_filterMap_of_eq_some by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Array.filterMap_eq_push_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.filter_eq_push_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules

port_alternative_proof Array.reflBEq_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules
port_alternative_proof Array.lawfulBEq_iff from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules

port_alternative_proof List.firstM_toArray from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules

port_proof Array.getElem_eq_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem!_set!_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem!_set!_ne by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Array.mem_toList_iff
port_grind_pattern Array.length_toList
port_grind_pattern Array.size_empty
port_grind_pattern Array.eq_empty_of_size_eq_zero
port_grind_pattern Array.size_pos_of_mem
port_grind_pattern Array.getElem?_eq_none
port_grind_pattern Array.getElem_push
port_grind_pattern Array.getElem?_push
port_grind_pattern Array.getElem?_singleton
port_grind_pattern Array.getElem_pop
port_grind_pattern Array.getElem?_pop
port_grind_pattern Array.size_replicate
port_grind_pattern Array.replicate_zero
port_grind_pattern Array.replicate_succ
port_grind_pattern Array.getElem_replicate
port_grind_pattern Array.getElem?_replicate
port_grind_pattern Array.not_mem_empty
port_grind_pattern Array.mem_push
port_grind_pattern Array.mem_or_eq_of_mem_push
port_grind_pattern Array.isEmpty_empty
port_grind_pattern Array.isEmpty_push
port_grind_pattern Array.isEmpty_toList
port_grind_pattern Array.empty_of_isEmpty
port_grind_pattern Array.anyM_toList
port_grind_pattern Array.any_toList
port_grind_pattern Array.all_toList
port_grind_pattern List.anyM_toArray
port_grind_pattern List.any_toArray
port_grind_pattern List.all_toArray
port_grind_pattern Array.any_eq
port_grind_pattern Array.all_eq
port_grind_pattern List.contains_toArray
port_grind_pattern Array.contains_empty
port_grind_pattern Array.contains_iff_mem
port_grind_pattern Array.contains_eq_mem
port_grind_pattern Array.any_empty
port_grind_pattern Array.all_empty
port_grind_pattern Array.any_push'
port_grind_pattern Array.all_push'
port_grind_pattern Array.getElem_set
port_grind_pattern Array.getElem?_set
port_grind_pattern Array.set_pop
port_grind_pattern Array.mem_or_eq_of_mem_set
port_grind_pattern Array.setIfInBounds_empty
port_grind_pattern Array.set!_eq_setIfInBounds
port_grind_pattern Array.setIfInBounds_def
port_grind_pattern Array.size_setIfInBounds
port_grind_pattern Array.getElem_setIfInBounds
port_grind_pattern Array.getElem?_setIfInBounds
port_grind_pattern Array.toList_setIfInBounds
port_grind_pattern Array.beq_empty_eq
port_grind_pattern Array.empty_beq_eq
port_grind_pattern Array.push_beq_push
port_grind_pattern Array.back_singleton
port_grind_pattern Array.back_eq_getElem
port_grind_pattern Array.back?_empty
port_grind_pattern Array.back?_eq_getElem?
port_grind_pattern List.map_toArray
port_grind_pattern Array.size_map
port_grind_pattern Array.getElem_map
port_grind_pattern Array.getElem?_map
port_grind_pattern Array.map_empty
port_grind_pattern Array.map_push
port_grind_pattern Array.mem_map
port_grind_pattern Array.back?_map
port_grind_pattern Array.filter_empty
port_grind_pattern Array.toList_filter
port_grind_pattern List.filter_toArray
port_grind_pattern Array.filter_push
port_grind_pattern Array.size_filter_le
port_grind_pattern Array.mem_filter
port_grind_pattern Array.getElem_filter
port_grind_pattern Array.getElem?_filter
port_grind_pattern Array.filter_append
port_grind_pattern Array.filterMap_empty
port_grind_pattern Array.toList_filterMap
port_grind_pattern List.filterMap_toArray
port_grind_pattern Array.filterMap_push
port_grind_pattern Array.filterMap_some
port_grind_pattern Array.size_filterMap_le
port_grind_pattern Array.filterMap_filterMap
port_grind_pattern Array.map_filterMap
port_grind_pattern Array.filterMap_map
port_grind_pattern Array.mem_filterMap
port_grind_pattern Array.filterMap_append
port_grind_pattern Array.forall_none_of_filterMap_eq_empty
port_grind_pattern Array.size_append
port_grind_pattern Array.push_append
port_grind_pattern Array.mem_append
port_grind_pattern Array.getElem_append
port_grind_pattern Array.getElem?_append
port_grind_pattern Array.set_append
port_grind_pattern Array.setIfInBounds_append
port_grind_pattern Array.map_append
port_grind_pattern Array.flatten_empty
port_grind_pattern Array.toList_flatten
port_grind_pattern Array.flatten_map_toArray_toArray
port_grind_pattern Array.size_flatten
port_grind_pattern Array.flatten_singleton
port_grind_pattern Array.map_flatten
port_grind_pattern Array.filterMap_flatten
port_grind_pattern Array.filter_flatten
port_grind_pattern Array.flatten_append
port_grind_pattern Array.flatten_push
port_grind_pattern Array.toList_flatMap
port_grind_pattern Array.mem_flatMap
port_grind_pattern Array.flatMap_push
port_grind_pattern Array.flatMap_append
port_grind_pattern Array.mem_replicate
port_grind_pattern Array.eq_of_mem_replicate
port_grind_pattern Array.filter_replicate
port_grind_pattern Array.getElem?_swap
port_grind_pattern Array.size_reverse
port_grind_pattern Array.reverse_empty
port_grind_pattern List.reverse_toArray
port_grind_pattern Array.reverse_push
port_grind_pattern Array.mem_reverse
port_grind_pattern Array.getElem_reverse
port_grind_pattern Array.getElem?_reverse
port_grind_pattern Array.reverse_reverse
port_grind_pattern Array.filter_reverse
port_grind_pattern Array.filterMap_reverse
port_grind_pattern Array.reverse_append
port_grind_pattern Array.reverse_flatMap
port_grind_pattern Array.flatMap_reverse
port_grind_pattern Array.reverse_replicate
port_grind_pattern Array.size_extract
port_grind_pattern Array.getElem_extract
port_grind_pattern Array.extract_empty
port_grind_pattern Array.extract_zero
port_grind_pattern List.extract_toArray
port_grind_pattern Array.foldrM_empty
port_grind_pattern Array.foldl_empty
port_grind_pattern Array.foldr_empty
port_grind_pattern Array.foldl_push'
port_grind_pattern Array.foldr_push'
port_grind_pattern Array.foldl_push_eq_append
port_grind_pattern Array.foldl_cons_eq_append
port_grind_pattern Array.foldr_cons_eq_append
port_grind_pattern Array.foldr_cons_eq_append'
port_grind_pattern List.foldr_push_eq_append
port_grind_pattern List.foldr_push_eq_append'
port_grind_pattern List.foldl_push_eq_append
port_grind_pattern List.foldl_push_eq_append'
port_grind_pattern Array.foldr_append_eq_append
port_grind_pattern Array.foldl_append_eq_append
port_grind_pattern Array.foldr_flip_append_eq_append
port_grind_pattern Array.foldl_flip_append_eq_append
port_grind_pattern Array.foldl_append
port_grind_pattern Array.foldr_append
port_grind_pattern Array.foldl_flatten
port_grind_pattern Array.foldr_flatten
port_grind_pattern Array.foldl_reverse
port_grind_pattern Array.foldr_reverse
port_grind_pattern Array.back_append
port_grind_pattern Array.back?_append
port_grind_pattern Array.contains_iff_exists_mem_beq
port_grind_pattern Array.contains_toList
port_grind_pattern Array.contains_map
port_grind_pattern Array.contains_filter
port_grind_pattern Array.contains_filterMap
port_grind_pattern Array.contains_append
port_grind_pattern Array.contains_flatten
port_grind_pattern Array.contains_reverse
port_grind_pattern Array.contains_flatMap
port_grind_pattern Array.pop_replicate
port_grind_pattern Array.any_append
port_grind_pattern Array.all_append
port_grind_pattern Array.any_flatten
port_grind_pattern Array.all_flatten
port_grind_pattern Array.any_flatMap
port_grind_pattern Array.all_flatMap
port_grind_pattern Array.any_reverse
port_grind_pattern Array.all_reverse
port_grind_pattern Array.size_modify
port_grind_pattern Array.getElem_modify
port_grind_pattern Array.toList_modify
port_grind_pattern Array.getElem?_modify
port_grind_pattern Array.getElem_swap
port_grind_pattern Array.swapIfInBounds_def
port_grind_pattern Array.size_swapIfInBounds
port_grind_pattern Array.getElem_swapIfInBounds
port_grind_pattern Array.swapAt_def
port_grind_pattern Array.swapAt!_def
port_grind_pattern Array.replace_empty
port_grind_pattern Array.replace_singleton
port_grind_pattern Array.size_replace
port_grind_pattern Array.getElem?_replace
port_grind_pattern Array.getElem_replace
port_grind_pattern Array.replace_append
port_grind_pattern Array.replace_push
port_grind_pattern Array.size_range'
port_grind_pattern Array.toList_range'
port_grind_pattern Array.getElem_range'
port_grind_pattern Array.getElem?_range'
port_grind_pattern List.toArray_range'
port_grind_pattern Array.size_range
port_grind_pattern Array.toList_range
port_grind_pattern Array.getElem_range
port_grind_pattern Array.getElem?_range
port_grind_pattern List.toArray_range
port_grind_pattern Array.sum_empty
port_grind_pattern Array.sum_toList
port_grind_pattern Array.sum_append
port_grind_pattern Array.sum_singleton
port_grind_pattern Array.sum_push
port_grind_pattern Array.sum_reverse
port_grind_pattern Array.prod_empty
port_grind_pattern Array.prod_toList
port_grind_pattern Array.prod_append
port_grind_pattern Array.prod_singleton
port_grind_pattern Array.prod_push
port_grind_pattern Array.prod_reverse
port_grind_pattern Array.uset_eq_set
port_grind_pattern Array.back?_push
port_grind_pattern Array.forIn_toList
port_grind_pattern Array.forIn'_toList
port_grind_pattern Array.isPrefixOf_toList
port_grind_pattern Array.getElem_zipWith
port_grind_pattern Array.findSome?_toList
port_grind_pattern Array.find?_toList
port_grind_pattern Array.finIdxOf?_toList
port_grind_pattern Array.findFinIdx?_toList
port_grind_pattern List.take_toArray
port_grind_pattern List.modify_toArray
port_grind_pattern List.unzip_toArray
port_grind_pattern List.firstM_toArray
