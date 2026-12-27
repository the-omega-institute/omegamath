/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Constructions
public import OmegaMath.Data.Enumeration.Constructions
public import OmegaMath.Data.Enumeration

/-!
Omega original.

Finite sums over lists in a commutative group whose laws hold up to an equivalence relation:
additivity, exchange of two sums, terms selected by a test, and sums over a finite type.
-/

noncomputable section

@[expose] public section

namespace Omega.GroupOps

variable {A : Type u} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The sum of the values of `v` over the entries of a list. -/
def sum {I : Type v} (xs : List I) (v : I → A) : A :=
  List.rec (motive := fun _ => A) G.zero (fun i _ total => G.add (v i) total) xs

/-- The value `a` if the test succeeds and zero otherwise. -/
def pick (b : Bool) (a : A) : A := Bool.rec (motive := fun _ => A) G.zero a b

/-- The value `a` at the index `i` and zero at every other index. -/
def single {I : Type v} (T : EqTest I) (i : I) (a : A) : I → A := fun j => G.pick (T.same i j) a

/-- The sum of the values of `v` over the entries that pass a test. -/
def sumWhere {I : Type v} (xs : List I) (p : I → Bool) (v : I → A) : A :=
  G.sum xs (fun i => G.pick (p i) (v i))

/-- A subgroup contains the sums of its elements. -/
theorem IsSubgroup.sum {G : GroupOps A relation} {P : A → Prop} (h : G.IsSubgroup P) {I : Type v}
    (xs : List I) {v : I → A} (value : ∀ i, P (v i)) : P (G.sum xs v) :=
  List.rec (motive := fun xs => P (G.sum xs v)) h.right.left
    (fun i _ ih => h.right.right.left _ _ (value i) ih) xs

/-- A subgroup contains the selected values of its elements. -/
theorem IsSubgroup.pick {G : GroupOps A relation} {P : A → Prop} (h : G.IsSubgroup P) (b : Bool)
    {a : A} (value : P a) :
    P (G.pick b a) :=
  Bool.rec (motive := fun b => P (G.pick b a)) h.right.left value b

/-- A sum of functions is computed index by index. -/
theorem sum_functionsOn {I : Type v} {J : Type w} (P : J → Prop) (xs : List I) (v : I → J → A)
    (j : J) : Eq ((G.functionsOn P).sum xs v j) (G.sum xs (fun i => v i j)) :=
  List.rec (motive := fun xs => Eq ((G.functionsOn P).sum xs v j) (G.sum xs (fun i => v i j))) rfl
    (fun i _ ih => congrArg (G.add (v i j)) ih) xs

namespace CommLaws

variable {G} (law : G.CommLaws) {I : Type v} {J : Type w}
include law

/-! ## Selected terms -/

/-- Selecting related values with the same test gives related values. -/
theorem pick_congr (b : Bool) {a a' : A} (h : G.eqv a a') : G.eqv (G.pick b a) (G.pick b a') :=
  Bool.rec (motive := fun b => G.eqv (G.pick b a) (G.pick b a')) (law.refl G.zero) h b

/-- Selected values are related as soon as they are related when the test succeeds. -/
theorem pick_congr_of {b : Bool} {a a' : A} (h : Eq b .true → G.eqv a a') :
    G.eqv (G.pick b a) (G.pick b a') :=
  Bool.rec (motive := fun b => (Eq b Bool.true → G.eqv a a') → G.eqv (G.pick b a) (G.pick b a'))
    (fun _ => law.refl G.zero) (fun h => h rfl) b h

/-- Selecting zero gives zero. -/
theorem pick_zero (b : Bool) : G.eqv (G.pick b G.zero) G.zero :=
  Bool.rec (motive := fun b => G.eqv (G.pick b G.zero) G.zero) (law.refl _) (law.refl _) b

/-- Selection is additive. -/
theorem pick_add (b : Bool) (a a' : A) :
    G.eqv (G.pick b (G.add a a')) (G.add (G.pick b a) (G.pick b a')) :=
  Bool.rec (motive := fun b => G.eqv (G.pick b (G.add a a')) (G.add (G.pick b a) (G.pick b a')))
    (law.symm (law.zero_add G.zero)) (law.refl _) b

/-- Selecting twice does not depend on the order of the two tests. -/
theorem pick_comm (b c : Bool) (a : A) :
    G.eqv (G.pick b (G.pick c a)) (G.pick c (G.pick b a)) :=
  Bool.rec (motive := fun b => G.eqv (G.pick b (G.pick c a)) (G.pick c (G.pick b a)))
    (law.symm (law.pick_zero c)) (law.refl _) b

/-- Selection by a fixed test is a homomorphism. -/
theorem pick_isHom (b : Bool) : G.IsHom G (G.pick b) :=
  And.intro (fun _ _ => law.pick_congr b) (law.pick_add b)

/-- A homomorphism takes a selected value to the selected image. -/
theorem map_pick {B : Type w} {other : B → B → Prop} {H : GroupOps B other} (law' : H.CommLaws)
    {f : A → B} (hom : G.IsHom H f) (b : Bool) (a : A) :
    H.eqv (f (G.pick b a)) (H.pick b (f a)) :=
  Bool.rec (motive := fun b => H.eqv (f (G.pick b a)) (H.pick b (f a)))
    (hom.map_zero law law') (law'.refl (f a)) b

/-! ## Sums over lists -/

/-- Sums of related values are related. -/
theorem sum_congr (xs : List I) {v w : I → A} (h : ∀ i, G.eqv (v i) (w i)) :
    G.eqv (G.sum xs v) (G.sum xs w) :=
  List.rec (motive := fun xs => G.eqv (G.sum xs v) (G.sum xs w)) (law.refl G.zero)
    (fun i _ ih => law.add_congr (h i) ih) xs

/-- A sum of zeros is zero. -/
theorem sum_zero (xs : List I) {v : I → A} (h : ∀ i, G.eqv (v i) G.zero) :
    G.eqv (G.sum xs v) G.zero :=
  List.rec (motive := fun xs => G.eqv (G.sum xs v) G.zero) (law.refl G.zero)
    (fun i _ ih => law.trans (law.add_congr (h i) ih) (law.zero_add G.zero)) xs

/-- Sums are additive. -/
theorem sum_add (xs : List I) (v w : I → A) :
    G.eqv (G.sum xs (fun i => G.add (v i) (w i))) (G.add (G.sum xs v) (G.sum xs w)) :=
  List.rec
    (motive := fun xs => G.eqv (G.sum xs (fun i => G.add (v i) (w i)))
      (G.add (G.sum xs v) (G.sum xs w)))
    (law.symm (law.zero_add G.zero))
    (fun i xs ih => law.trans (law.add_congr (law.refl _) ih)
      (law.add_interchange (v i) (w i) (G.sum xs v) (G.sum xs w))) xs

/-- A homomorphism takes a sum to the sum of the images. -/
theorem map_sum {B : Type w} {other : B → B → Prop} {H : GroupOps B other} (law' : H.CommLaws)
    {f : A → B} (hom : G.IsHom H f) (xs : List I) (v : I → A) :
    H.eqv (f (G.sum xs v)) (H.sum xs (fun i => f (v i))) :=
  List.rec (motive := fun xs => H.eqv (f (G.sum xs v)) (H.sum xs (fun i => f (v i))))
    (hom.map_zero law law')
    (fun i xs ih => law'.trans (hom.map_add (v i) (G.sum xs v))
      (law'.add_congr (law'.refl (f (v i))) ih)) xs

/-- Taking negatives is a homomorphism. -/
theorem neg_isHom : G.IsHom G G.neg :=
  And.intro (fun _ _ => law.neg_congr) law.neg_add_distrib

/-- The sum of the negatives is the negative of the sum. -/
theorem sum_neg (xs : List I) (v : I → A) :
    G.eqv (G.sum xs (fun i => G.neg (v i))) (G.neg (G.sum xs v)) :=
  law.symm (law.map_sum law law.neg_isHom xs v)

/-- The sum of the differences is the difference of the sums. -/
theorem sum_sub (xs : List I) (v w : I → A) :
    G.eqv (G.sum xs (fun i => G.sub (v i) (w i))) (G.sub (G.sum xs v) (G.sum xs w)) :=
  law.trans (law.sum_add xs v (fun i => G.neg (w i)))
    (law.add_congr (law.refl _) (law.sum_neg xs w))

/-- Two finite sums may be exchanged. -/
theorem sum_swap (xs : List I) (ys : List J) (v : I → J → A) :
    G.eqv (G.sum xs (fun i => G.sum ys (v i))) (G.sum ys (fun j => G.sum xs (fun i => v i j))) :=
  List.rec
    (motive := fun xs => G.eqv (G.sum xs (fun i => G.sum ys (v i)))
      (G.sum ys (fun j => G.sum xs (fun i => v i j))))
    (law.symm (law.sum_zero ys (fun _ => law.refl G.zero)))
    (fun i xs ih => law.trans (law.add_congr (law.refl _) ih)
      (law.symm (law.sum_add ys (v i) (fun j => G.sum xs (fun i => v i j))))) xs

/-- Selecting a sum is the same as summing the selected terms. -/
theorem pick_sum (b : Bool) (xs : List I) (v : I → A) :
    G.eqv (G.pick b (G.sum xs v)) (G.sum xs (fun i => G.pick b (v i))) :=
  law.map_sum law (law.pick_isHom b) xs v

/-- A constant summed over the entries that pass a test is the multiple by their number. -/
theorem sum_pick_const (xs : List I) (p : I → Bool) (a : A) :
    G.eqv (G.sum xs (fun i => G.pick (p i) a)) (G.pow a (countTrue p xs)) :=
  List.rec (motive := fun xs => G.eqv (G.sum xs (fun i => G.pick (p i) a))
      (G.pow a (countTrue p xs)))
    (law.refl G.zero)
    (fun i xs ih =>
      Bool.rec (motive := fun b => G.eqv
          (G.add (G.pick b a) (G.sum xs (fun i => G.pick (p i) a)))
          (G.pow a (Bool.rec (motive := fun _ => Nat) (countTrue p xs) (countTrue p xs).succ b)))
        (law.trans (law.zero_add _) ih)
        (law.trans (law.add_comm a _) (law.add_congr ih (law.refl a))) (p i)) xs

/-- Sums over tests that agree everywhere, with related values, are related. -/
theorem sumWhere_congr (xs : List I) {p q : I → Bool} {v w : I → A}
    (test : ∀ i, Eq (p i) (q i)) (value : ∀ i, G.eqv (v i) (w i)) :
    G.eqv (G.sumWhere xs p v) (G.sumWhere xs q w) :=
  law.sum_congr xs (fun i => law.trans (law.pick_congr (p i) (value i))
    (law.of_eq (congrArg (fun b => G.pick b (w i)) (test i))))

/-! ## Sums over a finite type -/

/-- Selecting one index of a finite type from a sum returns the value there. Any equality test
may do the selection. -/
theorem sum_same (enum : Enumeration I) (T : EqTest I) (i : I) (v : I → A) :
    G.eqv (G.sum enum.list (fun j => G.pick (T.same i j) (v j))) (v i) :=
  have constant (j : I) : G.eqv (G.pick (T.same i j) (v j)) (G.pick (T.same i j) (v i)) :=
    (Bool.eq_false_or_eq_true (T.same i j)).symm.elim
      (fun f => Eq.subst (motive := fun b => G.eqv (G.pick b (v j)) (G.pick b (v i))) f.symm
        (law.refl G.zero))
      (fun t => law.of_eq (congrArg (fun k => G.pick (T.same i j) (v k))
        ((T.same_iff i j).mp t).symm))
  have once : Eq (countTrue (T.same i) enum.list) Nat.zero.succ :=
    (countTrue_congr (fun j => T.agree enum.test i j) enum.list).trans (enum.once i)
  law.trans (law.sum_congr enum.list constant)
    (law.trans (law.sum_pick_const enum.list (T.same i) (v i))
      (law.trans (law.of_eq (congrArg (G.pow (v i)) once)) (law.left.pow_one (v i))))

/-- Selecting one index of a finite type from a sum, with the test written the other way. -/
theorem sum_same' (enum : Enumeration I) (T : EqTest I) (i : I) (v : I → A) :
    G.eqv (G.sum enum.list (fun j => G.pick (T.same j i) (v j))) (v i) :=
  law.trans (law.sumWhere_congr enum.list (fun j => T.comm j i) (fun j => law.refl (v j)))
    (law.sum_same enum T i v)

/-- A sum over images followed by a list is the sum over the images plus the sum over the
list. -/
theorem sum_imagesThen {K : Type x} (f : K → I) (xs : List K) (rest : List I) (v : I → A) :
    G.eqv (G.sum (imagesThen f xs rest) v) (G.add (G.sum xs (fun k => v (f k))) (G.sum rest v)) :=
  List.rec (motive := fun xs => G.eqv (G.sum (imagesThen f xs rest) v)
      (G.add (G.sum xs (fun k => v (f k))) (G.sum rest v)))
    (law.symm (law.zero_add _))
    (fun _ _ ih => law.trans (law.add_congr (law.refl _) ih) (law.symm (law.add_assoc _ _ _))) xs

end CommLaws

end Omega.GroupOps
