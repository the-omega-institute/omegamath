/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original. AXIOM-Ω §8, C2 and Theorem comp (i), (iii).

Index the real coordinates by N computational bits followed by the shared
phase bit. Pointwise equivalence avoids both function extensionality and
division. The formulas therefore work even over rings with zero divisors.
-/

noncomputable section
@[expose] public section

namespace Omega.Composite
open Polynomial

def Basis : Nat → Type := Nat.rec (motive := fun _ => Type) Bool (fun _ B => Prod Bool B)

variable {n : Nat} {A : Type} {rel : A → A → Prop}

def cons (i : Bool) (a : Basis n) : Basis n.succ := Prod.mk i a
def head (a : Basis n.succ) : Bool := Prod.fst a
def tail (a : Basis n.succ) : Basis n := Prod.snd a

abbrev Vec (n : Nat) (A : Type) := Basis n → A

variable (r : CommRingOps A rel)

def Equiv (u v : Vec n A) := ∀ i, r.eqv (u i) (v i)

def scale (s : A) (u : Vec n A) : Vec n A := fun i => r.mul s (u i)

def diff (u v : Vec n A) : Vec n A := fun i => r.sub (u i) (v i)

def dot : {n : Nat} → Vec n A → Vec n A → A :=
  @Nat.rec (fun k => Vec k A → Vec k A → A)
    (fun u v => r.add (r.mul (u Bool.false) (v Bool.false)) (r.mul (u Bool.true) (v Bool.true)))
    (fun _ d u v => r.add (d (fun a => u (cons .false a)) (fun a => v (cons .false a)))
      (d (fun a => u (cons .true a)) (fun a => v (cons .true a))))

def normSq (x : Vec n A) := dot r x x

/-- Gate a coefficient by equality of two bits. -/
def gate (i j : Bool) (s : A) : A :=
  Bool.rec (motive := fun _ => A) (Bool.rec s r.zero j) (Bool.rec r.zero s j) i

/-- The real or imaginary computational product vector indexed by a. -/
def basis : {n : Nat} → Basis n → Vec n A :=
  @Nat.rec (fun k => Basis k → Vec k A)
    (fun a b => gate r a b r.one)
    (fun _ e a b => gate r (head a) (head b) (e (tail a) (tail b)))

def reflect (x w : Vec n A) : Vec n A :=
  diff r (scale r (r.mul r.two (dot r x w)) x) (scale r (normSq r x) w)

def householder (x w : Vec n A) : Vec n A :=
  diff r (scale r (normSq r x) w) (scale r (r.mul r.two (dot r x w)) x)

/-- C2 with the squared length cleared. Tests may range over any product family. -/
def C2 (x w z y : Vec n A) : Prop :=
  r.eqv (r.add (dot r y z) (r.mul (normSq r x) (dot r y w)))
    (r.mul (r.mul r.two (dot r w x)) (dot r y x))

variable {r} (law : r.Laws)
include law

theorem dot_comm (x y : Vec n A) : r.eqv (dot r x y) (dot r y x) :=
  Nat.rec (motive := fun k => ∀ u v : Vec k A, r.eqv (dot r u v) (dot r v u))
    (fun _ _ => law.add_congr (law.mul_comm _ _) (law.mul_comm _ _))
    (fun _ ih u v => law.add_congr
      (ih (fun i => u (cons .false i)) (fun i => v (cons .false i)))
      (ih (fun i => u (cons .true i)) (fun i => v (cons .true i)))) n x y

private theorem dot_zero (x : Vec n A) : r.eqv (dot r (fun _ => r.zero) x) r.zero :=
  have plus := fun {s t : A} (h : r.eqv s r.zero) (k : r.eqv t r.zero) =>
    law.trans (law.add_congr h k) (law.add_zero r.zero)
  Nat.rec (motive := fun k => ∀ u : Vec k A, r.eqv (dot r (fun _ => r.zero) u) r.zero)
    (fun _ => plus (law.zero_mul _) (law.zero_mul _))
    (fun _ ih u => plus (ih (fun i => u (cons .false i))) (ih (fun i => u (cons .true i)))) n x

theorem dot_basis (a : Basis n) (x : Vec n A) : r.eqv (dot r (basis r a) x) (x a) :=
  have left := fun {s t u : A} (h : r.eqv s u) (k : r.eqv t r.zero) =>
    law.trans (law.add_congr h k) (law.add_zero u)
  have right := fun {s t u : A} (h : r.eqv s r.zero) (k : r.eqv t u) =>
    law.trans (law.add_congr h k) (law.zero_add u)
  Nat.rec (motive := fun k => ∀ b : Basis k, ∀ v : Vec k A, r.eqv (dot r (basis r b) v) (v b))
    (fun b v => Bool.rec (motive := fun j => r.eqv (dot r (basis r (n := .zero) j) v) (v j))
      (left (law.one_mul _) (law.zero_mul _)) (right (law.zero_mul _) (law.one_mul _)) b)
    (fun k ih b v =>
      let l : Vec k A := fun i => v (cons .false i)
      let h : Vec k A := fun i => v (cons .true i)
      Bool.rec (motive := fun j => r.eqv (dot r (basis r (cons j (tail b))) v) (v (cons j (tail b))))
        (left (ih (tail b) l) (dot_zero law h)) (right (dot_zero law l) (ih (tail b) h)) (head b))
    n a x

/-- A single induction covers subtraction, scaling and both kinds of reflection. -/
theorem dot_linear (y x w : Vec n A) (s t : A) :
    r.eqv (dot r y (diff r (scale r s x) (scale r t w)))
      (r.sub (r.mul s (dot r y x)) (r.mul t (dot r y w))) :=
  let P := fun (a b c : A) => r.eqv a (r.sub (r.mul s b) (r.mul t c))
  have join : ∀ {a b c d e f}, P a b c → P d e f → P (r.add a d) (r.add b e) (r.add c f) :=
    fun {_ b c _ e f} h k => law.trans (law.add_congr h k)
      (prove r law (.cons s (.cons t (.cons b (.cons c (.cons e (.cons f (.nil r)))))))
        (((e0.mul e2).sub (e1.mul e3)).add ((e0.mul e4).sub (e1.mul e5)))
        ((e0.mul (e2.add e4)).sub (e1.mul (e3.add e5))) rfl)
  have atom := fun a b c => prove r law (.cons s (.cons t (.cons a (.cons b (.cons c (.nil r))))))
    (e2.mul ((e0.mul e3).sub (e1.mul e4))) ((e0.mul (e2.mul e3)).sub (e1.mul (e2.mul e4))) rfl
  Nat.rec (motive := fun k => ∀ a b c : Vec k A,
      P (dot r a (diff r (scale r s b) (scale r t c))) (dot r a b) (dot r a c))
    (fun a b c => join (atom (a Bool.false) (b Bool.false) (c Bool.false))
      (atom (a Bool.true) (b Bool.true) (c Bool.true)))
    (fun _ ih a b c =>
      join (ih (fun i => a (cons .false i)) (fun i => b (cons .false i)) (fun i => c (cons .false i)))
        (ih (fun i => a (cons .true i)) (fun i => b (cons .true i)) (fun i => c (cons .true i)))) n y x w


theorem reflect_C2 (x w y : Vec n A) : C2 r x w (reflect r x w) y :=
  have h := dot_linear law y x w (r.mul r.two (dot r x w)) (normSq r x)
  law.trans (law.add_congr h (law.refl _))
    (law.trans (prove r law (.cons (r.mul (r.mul r.two (dot r x w)) (dot r y x))
        (.cons (r.mul (normSq r x) (dot r y w)) (.nil r)))
      ((e0.sub e1).add e1) e0 rfl)
      (law.mul_congr (law.mul_congr (law.refl _) (dot_comm law x w)) (law.refl _)))

/-- Testing only against the computational product basis already forces the return. -/
theorem C2_unique (x w z : Vec n A) (h : ∀ a, C2 r x w z (basis r a)) :
    Equiv r z (reflect r x w) :=
  fun a =>
    let y := basis r a
    let d := r.mul (normSq r x) (dot r y w)
    have equal := law.trans (h a) (law.symm (reflect_C2 law x w y))
    law.trans (law.symm (dot_basis law a z)) (law.trans
      (law.add_left_cancel (law.trans (law.add_comm d (dot r y z))
        (law.trans equal (law.add_comm _ d)))) (dot_basis law a (reflect r x w)))

theorem reflect_unit (x w : Vec n A) (hx : r.eqv (normSq r x) r.one) :
    Equiv r (reflect r x w) (diff r (scale r (r.mul r.two (dot r x w)) x) w) :=
  fun _ => law.sub_congr (law.refl _) (law.trans (law.mul_congr hx (law.refl _)) (law.one_mul _))

private theorem along (x w : Vec n A) :
    r.eqv (dot r x (reflect r x w)) (r.mul (normSq r x) (dot r x w)) :=
  law.trans (dot_linear law x x w (r.mul r.two (dot r x w)) (normSq r x))
    (prove r law (.cons (normSq r x) (.cons (dot r x w) (.nil r)))
      (((Expr.two.mul e1).mul e0).sub (e0.mul e1)) (e0.mul e1) rfl)

theorem reflect_twice (x w : Vec n A) :
    Equiv r (reflect r x (reflect r x w)) (scale r (r.square (normSq r x)) w) :=
  fun i => law.trans (law.sub_congr
    (law.mul_congr (law.mul_congr (law.refl _) (along law x w)) (law.refl _)) (law.refl _))
    (prove r law (.cons (normSq r x) (.cons (dot r x w) (.cons (x i) (.cons (w i) (.nil r)))))
      (((Expr.two.mul (e0.mul e1)).mul e2).sub
        (e0.mul (((Expr.two.mul e1).mul e2).sub (e0.mul e3)))) (e0.square.mul e3) rfl)

private theorem unit_scale {s : A} (h : r.eqv s r.one) (a : A) :
    r.eqv (r.mul (r.square s) a) a :=
  law.trans (law.mul_congr (law.trans (law.mul_congr h h) (law.mul_one _)) (law.refl a))
    (law.one_mul a)

theorem involution (x w : Vec n A) (hx : r.eqv (normSq r x) r.one) :
    Equiv r (reflect r x (reflect r x w)) w :=
  fun i => law.trans (reflect_twice law x w i) (unit_scale law hx (w i))

theorem dot_reflect (x u v : Vec n A) :
    r.eqv (dot r (reflect r x u) (reflect r x v)) (r.mul (r.square (normSq r x)) (dot r u v)) :=
  let a := dot r x u
  let b := dot r x v
  let d := normSq r x
  have first := law.trans (dot_comm law (reflect r x u) x) (along law x u)
  have second := law.trans (dot_comm law (reflect r x u) v)
    (law.trans (dot_linear law v x u (r.mul r.two a) d)
      (law.sub_congr (law.mul_congr (law.refl _) (dot_comm law v x))
        (law.mul_congr (law.refl _) (dot_comm law v u))))
  law.trans (dot_linear law (reflect r x u) x v (r.mul r.two b) d)
    (law.trans (law.sub_congr (law.mul_congr (law.refl _) first)
      (law.mul_congr (law.refl _) second))
      (prove r law (.cons a (.cons b (.cons d (.cons (dot r u v) (.nil r)))))
        (((Expr.two.mul e1).mul (e2.mul e0)).sub
          (e2.mul (((Expr.two.mul e0).mul e1).sub (e2.mul e3)))) (e2.square.mul e3) rfl))

theorem isometry (x u v : Vec n A) (hx : r.eqv (normSq r x) r.one) :
    r.eqv (dot r (reflect r x u) (reflect r x v)) (dot r u v) :=
  law.trans (dot_reflect law x u v) (unit_scale law hx _)

theorem overlap (x w : Vec n A) :
    r.eqv (dot r w (reflect r x w))
      (r.sub (r.mul r.two (r.square (dot r x w))) (r.mul (normSq r x) (normSq r w))) :=
  law.trans (dot_linear law w x w (r.mul r.two (dot r x w)) (normSq r x))
    (law.sub_congr (law.trans (law.mul_congr (law.refl _) (dot_comm law w x))
      (law.mul_assoc _ _ _)) (law.refl _))

theorem overlap_unit (x w : Vec n A) (hx : r.eqv (normSq r x) r.one)
    (hw : r.eqv (normSq r w) r.one) :
    r.eqv (dot r w (reflect r x w)) (r.sub (r.mul r.two (r.square (dot r x w))) r.one) :=
  law.trans (overlap law x w) (law.sub_congr (law.refl _)
    (law.trans (law.mul_congr hx hw) (law.mul_one _)))

theorem round_trip (x w : Vec n A) (hx : r.eqv (normSq r x) r.one)
    (hw : r.eqv (normSq r w) r.one) :
    r.eqv (r.add r.one (dot r w (reflect r x w))) (r.mul r.two (r.square (dot r x w))) :=
  law.trans (law.add_congr (law.refl _) (overlap_unit law x w hx hw))
    (prove r law (.cons (r.mul r.two (r.square (dot r x w))) (.nil r))
      (Expr.one.add (e0.sub .one)) e0 rfl)


theorem reflect_neg_householder (x w : Vec n A) :
    Equiv r (reflect r x w) (fun i => r.neg (householder r x w i)) :=
  fun i => prove r law (.cons (r.mul (r.mul r.two (dot r x w)) (x i))
    (.cons (r.mul (normSq r x) (w i)) (.nil r))) (e0.sub e1) (e1.sub e0).neg rfl

theorem reflect_pair (x y w : Vec n A) :
    Equiv r (reflect r x (reflect r y w)) (householder r x (householder r y w)) :=
  let s := r.mul r.two (dot r y w)
  let t := normSq r y
  have pairing := law.trans (dot_linear law x y w s t)
    (law.trans (prove r law (.cons (r.mul s (dot r x y)) (.cons (r.mul t (dot r x w)) (.nil r)))
      (e0.sub e1) (e1.sub e0).neg rfl) (law.neg_congr (law.symm (dot_linear law x w y t s))))
  fun i => law.trans (law.sub_congr
    (law.mul_congr (law.mul_congr (law.refl _) pairing) (law.refl _))
    (law.mul_congr (law.refl _) (reflect_neg_householder law y w i)))
    (prove r law (.cons (dot r x (householder r y w)) (.cons (x i)
        (.cons (normSq r x) (.cons (householder r y w i) (.nil r)))))
      (((Expr.two.mul e0.neg).mul e1).sub (e2.mul e3.neg))
      ((e2.mul e3).sub ((Expr.two.mul e0).mul e1)) rfl)

theorem orthogonal_complement (x y v : Vec n A) (hx : r.eqv (dot r x v) r.zero)
    (hy : r.eqv (dot r y v) r.zero) :
    Equiv r (reflect r x (reflect r y v)) (scale r (r.mul (normSq r x) (normSq r y)) v) :=
  have twice := fun {a : A} (h : r.eqv a r.zero) =>
    law.trans (law.mul_congr (law.refl r.two) h) (law.mul_zero _)
  have drop := fun {a b : A} (h : r.eqv a r.zero) (c : A) =>
    law.trans (law.sub_congr (law.refl b)
      (law.trans (law.mul_congr h (law.refl c)) (law.zero_mul c)))
      (law.trans (law.add_congr (law.refl b) law.neg_zero) (law.add_zero b))
  have vanish := law.trans (dot_linear law x v y (normSq r y) (r.mul r.two (dot r y v)))
    (law.trans (drop (twice hy) (dot r x y))
      (law.trans (law.mul_congr (law.refl _) hx) (law.mul_zero _)))
  fun i => law.trans (reflect_pair law x y v i)
    (law.trans (drop (twice vanish) (x i))
      (law.trans (law.mul_congr (law.refl _) (drop (twice hy) (y i)))
        (law.symm (law.mul_assoc _ _ _))))

theorem fixed_complement (x y v : Vec n A) (hx : r.eqv (dot r x v) r.zero)
    (hy : r.eqv (dot r y v) r.zero) (ux : r.eqv (normSq r x) r.one)
    (uy : r.eqv (normSq r y) r.one) :
    Equiv r (reflect r x (reflect r y v)) v :=
  fun i => law.trans (orthogonal_complement law x y v hx hy i)
    (law.trans (law.mul_congr (law.mul_congr ux uy) (law.refl _)) (unit_scale law (law.refl _) _))

/-- Intertwining also holds for linear isometric embeddings into a larger space. -/
theorem conjugacy {m : Nat} (g : Vec n A → Vec m A)
    (linear : ∀ s t u v, Equiv r (g (diff r (scale r s u) (scale r t v)))
      (diff r (scale r s (g u)) (scale r t (g v))))
    (preserves : ∀ u v, r.eqv (dot r (g u) (g v)) (dot r u v)) (x w : Vec n A) :
    Equiv r (reflect r (g x) (g w)) (g (reflect r x w)) :=
  fun i => law.trans (law.sub_congr
    (law.mul_congr (law.mul_congr (law.refl _) (preserves x w)) (law.refl _))
    (law.mul_congr (preserves x x) (law.refl _)))
    (law.symm (linear _ _ x w i))

end Omega.Composite
