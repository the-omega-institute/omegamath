/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.QuadraticExt.Operations

/-!
Omega original.

Pointwise finite differences and annihilation of affine powers over a commutative ring
modulo congruence.
-/

noncomputable section
@[expose] public section

namespace Omega.FiniteDifferences

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)
variable (law : r.Laws)

def shift (f : Nat → A) (l : Nat) : A := f l.succ

/-- The sign convention is D = I - shift. -/
def difference (f : Nat → A) (l : Nat) : A := r.sub (f l) (shift f l)

/-- The first natural parameter is the order; the last is the evaluation index. -/
def iterDiff (m : Nat) (f : Nat → A) : Nat → A :=
  Nat.rec f (fun _ previous => difference r previous) m

/-- A convenient affine sequence needing no natural-number cast into the ring. -/
def affine (a b : A) : Nat → A := Nat.rec a (fun _ previous => r.add previous b)

open Polynomial

include law

omit law in
theorem shift_congr (f g : Nat → A) (h : ∀ l, r.eqv (f l) (g l)) (l : Nat) :
    r.eqv (shift f l) (shift g l) := h l.succ

theorem difference_congr (f g : Nat → A) (h : ∀ l, r.eqv (f l) (g l)) (l : Nat) :
    r.eqv (difference r f l) (difference r g l) :=
  law.sub_congr (h l) (h l.succ)

theorem iterDiff_congr (m : Nat) (f g : Nat → A)
    (h : ∀ l, r.eqv (f l) (g l)) (l : Nat) :
    r.eqv (iterDiff r m f l) (iterDiff r m g l) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m f l) (iterDiff r m g l))
    h (fun _ ih l => law.sub_congr (ih l) (ih l.succ)) m l

/-- Variables: f(l), g(l), f(l+1), g(l+1). -/
theorem difference_add (f g : Nat → A) (l : Nat) :
    r.eqv (difference r (fun j => r.add (f j) (g j)) l)
      (r.add (difference r f l) (difference r g l)) :=
  let vars := Variables.cons (f l) (.cons (g l) (.cons (f l.succ)
    (.cons (g l.succ) (Variables.nil r))))
  prove r law vars (.sub (.add e0 e1) (.add e2 e3))
    (.add (.sub e0 e2) (.sub e1 e3)) rfl

/-- Variables: f(l), g(l), f(l+1), g(l+1). -/
theorem difference_sub (f g : Nat → A) (l : Nat) :
    r.eqv (difference r (fun j => r.sub (f j) (g j)) l)
      (r.sub (difference r f l) (difference r g l)) :=
  let vars := Variables.cons (f l) (.cons (g l) (.cons (f l.succ)
    (.cons (g l.succ) (Variables.nil r))))
  prove r law vars (.sub (.sub e0 e1) (.sub e2 e3))
    (.sub (.sub e0 e2) (.sub e1 e3)) rfl

/-- Variables: a, f(l), f(l+1). -/
theorem difference_scale (a : A) (f : Nat → A) (l : Nat) :
    r.eqv (difference r (fun j => r.mul a (f j)) l)
      (r.mul a (difference r f l)) :=
  let vars := Variables.cons a (.cons (f l) (.cons (f l.succ) (Variables.nil r)))
  prove r law vars (.sub (.mul e0 e1) (.mul e0 e2))
    (.mul e0 (.sub e1 e2)) rfl

theorem difference_constant (a : A) (l : Nat) :
    r.eqv (difference r (fun _ => a) l) r.zero := law.add_neg a

theorem difference_shift (f : Nat → A) (l : Nat) :
    r.eqv (difference r (shift f) l) (shift (difference r f) l) :=
  law.refl (r.sub (f l.succ) (f l.succ.succ))

theorem iterDiff_add (m : Nat) (f g : Nat → A) (l : Nat) :
    r.eqv (iterDiff r m (fun j => r.add (f j) (g j)) l)
      (r.add (iterDiff r m f l) (iterDiff r m g l)) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m (fun j => r.add (f j) (g j)) l)
      (r.add (iterDiff r m f l) (iterDiff r m g l)))
    (fun l => law.refl (r.add (f l) (g l)))
    (fun m ih l => law.trans
      (difference_congr r law (iterDiff r m (fun j => r.add (f j) (g j)))
        (fun j => r.add (iterDiff r m f j) (iterDiff r m g j)) ih l)
      (difference_add r law (iterDiff r m f) (iterDiff r m g) l)) m l

theorem iterDiff_sub (m : Nat) (f g : Nat → A) (l : Nat) :
    r.eqv (iterDiff r m (fun j => r.sub (f j) (g j)) l)
      (r.sub (iterDiff r m f l) (iterDiff r m g l)) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m (fun j => r.sub (f j) (g j)) l)
      (r.sub (iterDiff r m f l) (iterDiff r m g l)))
    (fun l => law.refl (r.sub (f l) (g l)))
    (fun m ih l => law.trans
      (difference_congr r law (iterDiff r m (fun j => r.sub (f j) (g j)))
        (fun j => r.sub (iterDiff r m f j) (iterDiff r m g j)) ih l)
      (difference_sub r law (iterDiff r m f) (iterDiff r m g) l)) m l

theorem iterDiff_scale (m : Nat) (a : A) (f : Nat → A) (l : Nat) :
    r.eqv (iterDiff r m (fun j => r.mul a (f j)) l)
      (r.mul a (iterDiff r m f l)) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m (fun j => r.mul a (f j)) l)
      (r.mul a (iterDiff r m f l)))
    (fun l => law.refl (r.mul a (f l)))
    (fun m ih l => law.trans
      (difference_congr r law (iterDiff r m (fun j => r.mul a (f j)))
        (fun j => r.mul a (iterDiff r m f j)) ih l)
      (difference_scale r law a (iterDiff r m f) l)) m l

theorem iterDiff_shift (m : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (iterDiff r m (shift f) l) (shift (iterDiff r m f) l) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m (shift f) l) (shift (iterDiff r m f) l))
    (fun l => law.refl (f l.succ))
    (fun m ih l => law.trans
      (difference_congr r law (iterDiff r m (shift f)) (shift (iterDiff r m f)) ih l)
      (difference_shift r law (iterDiff r m f) l)) m l

/-- Moving the last difference from the output to the input, pointwise. -/
theorem iterDiff_succ_input (m : Nat) (f : Nat → A) (l : Nat) :
    r.eqv (iterDiff r m.succ f l) (iterDiff r m (difference r f) l) :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m.succ f l) (iterDiff r m (difference r f) l))
    (fun l => law.refl (difference r f l))
    (fun _ ih l => law.sub_congr (ih l) (ih l.succ)) m l

theorem iterDiff_zero (m l : Nat) :
    r.eqv (iterDiff r m (fun _ => r.zero) l) r.zero :=
  Nat.rec (motive := fun m => ∀ l,
    r.eqv (iterDiff r m (fun _ => r.zero) l) r.zero)
    (fun _ => law.refl r.zero)
    (fun _ ih l => law.trans (law.sub_congr (ih l) (ih l.succ))
      (law.add_neg r.zero)) m l

theorem annihilation_succ (m : Nat) (f : Nat → A)
    (h : ∀ l, r.eqv (iterDiff r m f l) r.zero) (l : Nat) :
    r.eqv (iterDiff r m.succ f l) r.zero :=
  law.trans (law.sub_congr (h l) (h l.succ)) (law.add_neg r.zero)

/-- Four variables: a=u(l), b=increment, x=f(l), y=f(l+1). -/
private theorem affine_product_step (a b x y : A) :
    r.eqv (r.sub (r.mul a x) (r.mul (r.add a b) y))
      (r.sub (r.mul a (r.sub x y)) (r.mul b y)) :=
  let vars := Variables.cons a (.cons b (.cons x (.cons y (Variables.nil r))))
  prove r law vars (.sub (.mul e0 e2) (.mul (.add e0 e1) e3))
    (.sub (.mul e0 (.sub e2 e3)) (.mul e1 e3)) rfl

theorem difference_affine_mul (u f : Nat → A) (b : A)
    (hu : ∀ l, r.eqv (u l.succ) (r.add (u l) b)) (l : Nat) :
    r.eqv (difference r (fun j => r.mul (u j) (f j)) l)
      (r.sub (r.mul (u l) (difference r f l)) (r.mul b (shift f l))) :=
  law.trans
    (law.sub_congr (law.refl (r.mul (u l) (f l)))
      (law.mul_congr (hu l) (law.refl (f l.succ))))
    (affine_product_step r law (u l) b (f l) (f l.succ))

/-- Multiplication by one affine factor raises an annihilating order by at most one.
The zero hypothesis holds at every evaluation index, not just at one index. -/
theorem annihilation_affine_mul (u f : Nat → A) (b : A)
    (hu : ∀ l, r.eqv (u l.succ) (r.add (u l) b)) (m : Nat)
    (hf : ∀ l, r.eqv (iterDiff r m f l) r.zero) (l : Nat) :
    r.eqv (iterDiff r m.succ (fun j => r.mul (u j) (f j)) l) r.zero :=
  Nat.rec (motive := fun m => ∀ f : Nat → A,
    (∀ l, r.eqv (iterDiff r m f l) r.zero) → ∀ l,
      r.eqv (iterDiff r m.succ (fun j => r.mul (u j) (f j)) l) r.zero)
    (fun f hf l =>
      have hz : ∀ j, r.eqv (r.mul (u j) (f j)) r.zero :=
        fun j => law.trans (law.mul_congr (law.refl (u j)) (hf j)) (law.mul_zero (u j))
      law.trans (law.sub_congr (hz l) (hz l.succ)) (law.add_neg r.zero))
    (fun m ih f hf l =>
      have hdf : ∀ j, r.eqv (iterDiff r m (difference r f) j) r.zero :=
        fun j => law.trans (law.symm (iterDiff_succ_input r law m f j)) (hf j)
      have leftZero :
          r.eqv (iterDiff r m.succ (fun j => r.mul (u j) (difference r f j)) l) r.zero :=
        ih (difference r f) hdf l
      have rightZero :
          r.eqv (iterDiff r m.succ (fun j => r.mul b (shift f j)) l) r.zero :=
        law.trans (iterDiff_scale r law m.succ b (shift f) l)
          (law.trans (law.mul_congr (law.refl b)
            (law.trans (iterDiff_shift r law m.succ f l) (hf l.succ))) (law.mul_zero b))
      law.trans (iterDiff_succ_input r law m.succ (fun j => r.mul (u j) (f j)) l)
        (law.trans
          (iterDiff_congr r law m.succ (difference r (fun j => r.mul (u j) (f j)))
            (fun j => r.sub (r.mul (u j) (difference r f j)) (r.mul b (shift f j)))
            (difference_affine_mul r law u f b hu) l)
          (law.trans
            (iterDiff_sub r law m.succ (fun j => r.mul (u j) (difference r f j))
              (fun j => r.mul b (shift f j)) l)
            (law.trans (law.sub_congr leftZero rightZero) (law.add_neg r.zero))))) m f hf l

theorem affine_succ (a b : A) (l : Nat) :
    r.eqv (affine r a b l.succ) (r.add (affine r a b l) b) :=
  law.refl (r.add (affine r a b l) b)

/-- A power of an affine sequence is annihilated at order p+1. -/
theorem annihilation_affine_pow (u : Nat → A) (b : A)
    (hu : ∀ l, r.eqv (u l.succ) (r.add (u l) b)) (p l : Nat) :
    r.eqv (iterDiff r p.succ (fun j => r.powNat (u j) p) l) r.zero :=
  Nat.rec (motive := fun p => ∀ l,
    r.eqv (iterDiff r p.succ (fun j => r.powNat (u j) p) l) r.zero)
    (fun l => difference_constant r law r.one l)
    (fun p ih l => annihilation_affine_mul r law u (fun j => r.powNat (u j) p) b hu
      p.succ ih l) p l

/-- Three variables: x=u(l)^p, y=v(l), z=v(l)^q. -/
private theorem mul_reorder (x y z : A) :
    r.eqv (r.mul x (r.mul y z)) (r.mul y (r.mul x z)) :=
  let vars := Variables.cons x (.cons y (.cons z (Variables.nil r)))
  prove r law vars (.mul e0 (.mul e1 e2)) (.mul e1 (.mul e0 e2)) rfl

/-- Products of two affine powers are annihilated at order p+q+1. -/
theorem annihilation_affine_bipow (u v : Nat → A) (b d : A)
    (hu : ∀ l, r.eqv (u l.succ) (r.add (u l) b))
    (hv : ∀ l, r.eqv (v l.succ) (r.add (v l) d)) (p q l : Nat) :
    r.eqv (iterDiff r (p.add q).succ
      (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l) r.zero :=
  Nat.rec (motive := fun q => ∀ l,
    r.eqv (iterDiff r (p.add q).succ
      (fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)) l) r.zero)
    (fun l =>
      let f := fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) Nat.zero)
      have hz : r.eqv (iterDiff r p.succ f l) r.zero :=
        law.trans (iterDiff_congr r law p.succ f (fun j => r.powNat (u j) p)
          (fun j => law.mul_one (r.powNat (u j) p)) l)
          (annihilation_affine_pow r law u b hu p l)
      Eq.subst (motive := fun n => r.eqv (iterDiff r n.succ f l) r.zero)
        (Nat.add_zero p).symm hz)
    (fun q ih l =>
      let old := fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q)
      let next := fun j => r.mul (r.powNat (u j) p) (r.powNat (v j) q.succ)
      let nested := fun j => r.mul (v j) (old j)
      have hz : r.eqv (iterDiff r (p.add q).succ.succ next l) r.zero :=
        law.trans (iterDiff_congr r law (p.add q).succ.succ next nested
          (fun j => mul_reorder r law (r.powNat (u j) p) (v j) (r.powNat (v j) q)) l)
          (annihilation_affine_mul r law v old d hv (p.add q).succ ih l)
      Eq.subst (motive := fun n => r.eqv (iterDiff r n.succ next l) r.zero)
        (Nat.add_succ p q).symm hz) q l

end Omega.FiniteDifferences
