/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.Basic

/-!
Omega original.

Idempotent elements of a ring with one: when zero and one are the only ones, when they are
central, and the Boolean algebra they form in that case.
-/

noncomputable section

@[expose] public section

namespace Omega.RingOps

variable {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- An element equal to its square. -/
def IsIdempotent (e : A) : Prop := R.eqv (R.mul e e) e

/-- Zero and one are the only idempotent elements. -/
def OnlyTrivialIdempotents : Prop :=
  ∀ e, R.IsIdempotent e → Or (R.eqv e R.zero) (R.eqv e R.one)

/-- Every idempotent element commutes with every element. -/
def CentralIdempotents : Prop :=
  ∀ e, R.IsIdempotent e → ∀ x, R.eqv (R.mul e x) (R.mul x e)

/-- The join `e + f - e * f`. -/
def join (e f : A) : A := R.sub (R.add e f) (R.mul e f)

/-- The element `e + e * x * (1 - e)`, which is idempotent when `e` is. -/
def shear (e x : A) : A := R.add e (R.mul (R.mul e x) (R.sub R.one e))

variable {R}

namespace Laws

variable (law : R.Laws)
include law

/-- Zero is idempotent. -/
theorem isIdempotent_zero : R.IsIdempotent R.zero := law.mul_zero R.zero

/-- One is idempotent. -/
theorem isIdempotent_one : R.IsIdempotent R.one := law.mul_one R.one

/-- An element equal to an idempotent element is idempotent. -/
theorem isIdempotent_congr {e f : A} (h : R.eqv e f) (he : R.IsIdempotent e) :
    R.IsIdempotent f :=
  law.trans (law.mul_congr (law.symm h) (law.symm h)) (law.trans he h)

/-- An idempotent element times its complement is zero. -/
theorem mul_one_sub_self {e : A} (he : R.IsIdempotent e) :
    R.eqv (R.mul e (R.sub R.one e)) R.zero :=
  law.trans (law.mul_one_sub e e) ((law.sub_eq_zero_iff _ _).mpr (law.symm he))

/-- If `e * f = f` and `f * e = e`, then `e` is idempotent. Exchanging the two elements shows
that `f` is idempotent as well. -/
theorem isIdempotent_of_mul_eq {e f : A} (ef : R.eqv (R.mul e f) f)
    (fe : R.eqv (R.mul f e) e) : R.IsIdempotent e :=
  law.symm_trans (law.mul_left e fe)
    (law.symm_trans (law.mul_assoc e f e) (law.trans (law.mul_right ef e) fe))

/-- The complement of an idempotent element times the element is zero. -/
theorem one_sub_mul_self {e : A} (he : R.IsIdempotent e) :
    R.eqv (R.mul (R.sub R.one e) e) R.zero :=
  law.trans (law.one_sub_mul e e) ((law.sub_eq_zero_iff _ _).mpr (law.symm he))

/-- The complement `1 - e` of an idempotent element is idempotent. -/
theorem isIdempotent_one_sub {e : A} (he : R.IsIdempotent e) :
    R.IsIdempotent (R.sub R.one e) :=
  law.trans (law.mul_one_sub (R.sub R.one e) e)
    (law.trans (law.sub_congr (law.refl _) (law.one_sub_mul_self he)) (law.sub_zero _))

/-- The product of two commuting idempotent elements is idempotent. -/
theorem isIdempotent_mul {e f : A} (he : R.IsIdempotent e) (hf : R.IsIdempotent f)
    (hc : R.eqv (R.mul e f) (R.mul f e)) : R.IsIdempotent (R.mul e f) :=
  have inner : R.eqv (R.mul f (R.mul e f)) (R.mul e f) :=
    law.symm_trans (law.mul_assoc f e f)
      (law.trans (law.mul_right (law.symm hc) f)
        (law.trans (law.mul_assoc e f f) (law.mul_left e hf)))
  law.trans (law.mul_assoc e f (R.mul e f))
    (law.trans (law.mul_left e inner)
      (law.symm_trans (law.mul_assoc e e f) (law.mul_right he f)))

/-- An element that commutes with `x` has a complement that commutes with `x`. -/
theorem one_sub_comm {e x : A} (hc : R.eqv (R.mul e x) (R.mul x e)) :
    R.eqv (R.mul (R.sub R.one e) x) (R.mul x (R.sub R.one e)) :=
  law.trans (law.one_sub_mul e x)
    (law.trans_symm (law.sub_congr (law.refl x) hc) (law.mul_one_sub x e))

/-- The complement of a join is the product of the complements. -/
theorem one_sub_join (e f : A) :
    R.eqv (R.sub R.one (R.join e f)) (R.mul (R.sub R.one e) (R.sub R.one f)) :=
  have left : R.eqv (R.sub R.one (R.join e f))
      (R.sub (R.sub R.one e) (R.sub f (R.mul e f))) :=
    law.trans (law.add_left R.one (law.trans (law.neg_congr (law.add_assoc e f _))
        (law.neg_add e (R.sub f (R.mul e f)))))
      (law.symm (law.add_assoc R.one (R.neg e) _))
  law.trans_symm left (law.trans (law.mul_one_sub (R.sub R.one e) f)
    (law.sub_congr (law.refl _) (law.one_sub_mul e f)))

/-- Joins of related elements are related. -/
theorem join_congr {e e' f f' : A} (h : R.eqv e e') (g : R.eqv f f') :
    R.eqv (R.join e f) (R.join e' f') :=
  law.sub_congr (law.add_congr h g) (law.mul_congr h g)

/-- The join of two commuting idempotent elements is idempotent. -/
theorem isIdempotent_join {e f : A} (he : R.IsIdempotent e) (hf : R.IsIdempotent f)
    (hc : R.eqv (R.mul e f) (R.mul f e)) : R.IsIdempotent (R.join e f) :=
  law.isIdempotent_congr (law.sub_sub_self R.one (R.join e f))
    (law.isIdempotent_one_sub (law.isIdempotent_congr (law.symm (law.one_sub_join e f))
      (law.isIdempotent_mul (law.isIdempotent_one_sub he) (law.isIdempotent_one_sub hf)
        (law.one_sub_comm (law.symm (law.one_sub_comm (law.symm hc)))))))

/-- An idempotent `e` fixes `e + e * x * (1 - e)` from the left. -/
theorem mul_shear {e : A} (he : R.IsIdempotent e) (x : A) :
    R.eqv (R.mul e (R.shear e x)) (R.shear e x) :=
  law.trans (law.mul_add e e _)
    (law.add_congr he (law.symm_trans (law.mul_assoc e (R.mul e x) _)
      (law.mul_right (law.symm_trans (law.mul_assoc e e x) (law.mul_right he x)) _)))

/-- Multiplying `e + e * x * (1 - e)` by the idempotent `e` on the right gives `e`. -/
theorem shear_mul {e : A} (he : R.IsIdempotent e) (x : A) :
    R.eqv (R.mul (R.shear e x) e) e :=
  law.trans (law.add_mul e _ e)
    (law.trans (law.add_congr he (law.trans (law.mul_assoc (R.mul e x) _ e)
      (law.trans (law.mul_left _ (law.one_sub_mul_self he)) (law.mul_zero _))))
      (law.add_zero e))

/-- For an idempotent `e` and any `x`, the element `e + e * x * (1 - e)` is idempotent. -/
theorem isIdempotent_shear {e : A} (he : R.IsIdempotent e) (x : A) :
    R.IsIdempotent (R.shear e x) :=
  law.symm_trans (law.mul_left (R.shear e x) (law.mul_shear he x))
    (law.symm_trans (law.mul_assoc (R.shear e x) e (R.shear e x))
      (law.trans (law.mul_right (law.shear_mul he x) _) (law.mul_shear he x)))

/-- If `e * x * (1 - e)` vanishes for every idempotent `e` and every `x`, then every
idempotent element is central. -/
theorem centralIdempotents_of_corner
    (h : ∀ e x, R.IsIdempotent e →
      R.eqv (R.mul (R.mul e x) (R.sub R.one e)) R.zero) : R.CentralIdempotents :=
  fun e he x =>
    have left : R.eqv (R.mul e x) (R.mul (R.mul e x) e) :=
      (law.sub_eq_zero_iff _ _).mp (law.symm_trans (law.mul_one_sub (R.mul e x) e) (h e x he))
    have corner : R.eqv (R.mul (R.mul (R.sub R.one e) x) e) R.zero :=
      law.symm_trans (law.mul_left _ (law.sub_sub_self R.one e))
        (h (R.sub R.one e) x (law.isIdempotent_one_sub he))
    have right : R.eqv (R.mul x e) (R.mul (R.mul e x) e) :=
      (law.sub_eq_zero_iff _ _).mp (law.symm_trans (law.trans
        (law.mul_right (law.one_sub_mul e x) e) (law.sub_mul x (R.mul e x) e)) corner)
    law.trans_symm left right

/-- If `e = e + e * x * (1 - e)` for every idempotent `e` and every `x`, then every
idempotent element is central. -/
theorem centralIdempotents_of_shear
    (h : ∀ e x, R.IsIdempotent e → R.eqv (R.shear e x) e) : R.CentralIdempotents :=
  law.centralIdempotents_of_corner (fun e x he =>
    law.add_left_cancel (a := e) (law.trans_symm (h e x he) (law.add_zero e)))

/-- The idempotent elements are central exactly when they commute with each other. -/
theorem centralIdempotents_iff_commute : Iff R.CentralIdempotents
    (∀ e f, R.IsIdempotent e → R.IsIdempotent f → R.eqv (R.mul e f) (R.mul f e)) :=
  Iff.intro (fun h e f he _ => h e he f)
    (fun h => law.centralIdempotents_of_shear (fun e x he =>
      law.symm_trans (law.mul_shear he x)
        (law.trans (h e _ he (law.isIdempotent_shear he x)) (law.shear_mul he x))))

/-- In a ring where zero and one are the only idempotent elements, they are central. -/
theorem centralIdempotents_of_onlyTrivial (h : R.OnlyTrivialIdempotents) :
    R.CentralIdempotents :=
  fun e he x => Or.elim (h e he)
    (fun zero => law.trans (law.mul_right zero x) (law.trans (law.zero_mul x)
      (law.symm (law.trans (law.mul_left x zero) (law.mul_zero x)))))
    (fun one => law.trans (law.mul_right one x) (law.trans (law.one_mul x)
      (law.symm (law.trans (law.mul_left x one) (law.mul_one x)))))

/-- In a ring where a product vanishes only when a factor does, zero and one are the only
idempotent elements. -/
theorem onlyTrivialIdempotents_of_mul_eq_zero
    (h : ∀ a b, R.eqv (R.mul a b) R.zero → Or (R.eqv a R.zero) (R.eqv b R.zero)) :
    R.OnlyTrivialIdempotents :=
  fun e he => Or.elim (h e _ (law.mul_one_sub_self he)) Or.inl
    (fun one => Or.inr (law.symm ((law.sub_eq_zero_iff R.one e).mp one)))

/-- If the idempotent elements are central, they form a Boolean algebra, with the order
`e * f = e`, the meet `e * f`, the join `e + f - e * f` and the complement `1 - e`: the order
is a partial order, the meet and the join are its greatest lower and least upper bounds,
the meet distributes over the join, and complements meet in zero and join to one. The
comparisons and the distributive law allow any element `g`. -/
theorem idempotents_boolean (central : R.CentralIdempotents) {e f g : A}
    (he : R.IsIdempotent e) (hf : R.IsIdempotent f) :
    And (And (R.IsIdempotent (R.mul e f)) (And (R.IsIdempotent (R.join e f))
        (R.IsIdempotent (R.sub R.one e))))
      (And (And (R.eqv (R.mul e e) e)
          (And (R.eqv (R.mul e f) e → R.eqv (R.mul f e) f → R.eqv e f)
            (R.eqv (R.mul e f) e → R.eqv (R.mul f g) f → R.eqv (R.mul e g) e)))
        (And (Iff (R.eqv (R.mul g (R.mul e f)) g)
            (And (R.eqv (R.mul g e) g) (R.eqv (R.mul g f) g)))
          (And (Iff (R.eqv (R.mul (R.join e f) g) (R.join e f))
              (And (R.eqv (R.mul e g) e) (R.eqv (R.mul f g) f)))
            (And (R.eqv (R.mul e (R.join f g)) (R.join (R.mul e f) (R.mul e g)))
              (And (R.eqv (R.mul e (R.sub R.one e)) R.zero)
                (R.eqv (R.join e (R.sub R.one e)) R.one)))))) :=
  have le_trans {a b c : A} (h : R.eqv (R.mul a b) a) (k : R.eqv (R.mul b c) b) :
      R.eqv (R.mul a c) a :=
    law.trans (law.mul_right (law.symm h) c) (law.trans (law.mul_assoc a b c)
      (law.trans (law.mul_left a k) h))
  have mul_le_left : R.eqv (R.mul (R.mul e f) e) (R.mul e f) :=
    law.symm_trans (central e he (R.mul e f))
      (law.symm_trans (law.mul_assoc e e f) (law.mul_right he f))
  have mul_le_right : R.eqv (R.mul (R.mul e f) f) (R.mul e f) :=
    law.trans (law.mul_assoc e f f) (law.mul_left e hf)
  have cancel (a b : A) : R.eqv (R.sub (R.add a b) b) a := law.add_sub_cancel a b
  have expand (a b c : A) : R.eqv (R.mul a (R.join b c))
      (R.sub (R.add (R.mul a b) (R.mul a c)) (R.mul a (R.mul b c))) :=
    law.trans (law.mul_sub a (R.add b c) (R.mul b c))
      (law.sub_congr (law.mul_add a b c) (law.refl _))
  have le_join_left : R.eqv (R.mul e (R.join e f)) e :=
    law.trans (expand e e f) (law.trans (law.sub_congr (law.add_right he _)
      (law.symm_trans (law.mul_assoc e e f) (law.mul_right he f))) (cancel e (R.mul e f)))
  have le_join_right : R.eqv (R.mul f (R.join e f)) f :=
    law.trans (expand f e f) (law.trans (law.sub_congr
      (law.trans (law.add_congr (law.symm (central e he f)) hf) (law.add_comm _ f))
      (law.trans (central f hf (R.mul e f)) mul_le_right)) (cancel f (R.mul e f)))
  have distrib : R.eqv (R.mul e (R.join f g)) (R.join (R.mul e f) (R.mul e g)) :=
    law.trans (expand e f g) (law.sub_congr (law.refl _)
      (law.symm (law.symm_trans (law.mul_assoc (R.mul e f) e g)
        (law.trans (law.mul_right mul_le_left g) (law.mul_assoc e f g)))))
  And.intro (And.intro (law.isIdempotent_mul he hf (central e he f))
      (And.intro (law.isIdempotent_join he hf (central e he f)) (law.isIdempotent_one_sub he)))
    (And.intro (And.intro he (And.intro
        (fun h k => law.symm_trans h (law.trans (central e he f) k)) le_trans))
      (And.intro (Iff.intro
          (fun h => And.intro (le_trans h mul_le_left) (le_trans h mul_le_right))
          (fun h => law.symm_trans (law.mul_assoc g e f)
            (law.trans (law.mul_right h.left f) h.right)))
        (And.intro (Iff.intro
            (fun h => And.intro (le_trans le_join_left h) (le_trans le_join_right h))
            (fun h => law.trans (law.sub_mul (R.add e f) (R.mul e f) g)
              (law.sub_congr (law.trans (law.add_mul e f g) (law.add_congr h.left h.right))
                (law.trans (law.mul_assoc e f g) (law.mul_left e h.right)))))
          (And.intro distrib (And.intro (law.mul_one_sub_self he)
            (law.symm ((law.sub_eq_zero_iff _ _).mp (law.trans
              (law.one_sub_join e (R.sub R.one e))
              (law.mul_one_sub_self (law.isIdempotent_one_sub he))))))))))

end Laws
end Omega.RingOps
