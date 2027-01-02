/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Algebra.Semiring.Basic

/-!
Omega original.

Divisibility in a commutative ring, and pairs of elements that combine to one. Such a pair has no
common divisor apart from units, and a divisor of a product that combines to one with the first
factor divides the second.
-/

noncomputable section

@[expose] public section

namespace Omega.CommRingOps

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop} (r : CommRingOps A relation)

/-- The element `a` divides `b`: some multiple of `a` is `b`. -/
def Divides (a b : A) : Prop := Exists (fun c => r.eqv b (r.mul a c))

/-- Some combination `u a + v b` is one. -/
def Comaximal (a b : A) : Prop :=
  Exists (fun u => Exists (fun v => r.eqv (r.add (r.mul u a) (r.mul v b)) r.one))

private def vars (a b c d e f g h : A) : Variables A :=
  .cons a (.cons b (.cons c (.cons d (.cons e (.cons f (.cons g (.cons h (.nil r))))))))

variable {r} (law : r.Laws)
include law

namespace Divides

/-- Every element divides itself. -/
theorem refl (a : A) : r.Divides a a := ⟨r.one, law.symm (law.mul_one a)⟩

/-- Divisibility depends only on the elements up to the relation. -/
theorem congr {a b c d : A} (h : r.eqv a b) (g : r.eqv c d) (k : r.Divides a c) :
    r.Divides b d :=
  k.elim (fun m hm => ⟨m, law.trans (law.symm g)
    (law.trans hm (law.mul_congr h (law.refl m)))⟩)

/-- Related elements divide each other. -/
theorem of_eqv {a b : A} (h : r.eqv a b) : r.Divides a b :=
  congr law (law.refl a) h (refl law a)

/-- Divisibility is transitive. -/
theorem trans {a b c : A} (h : r.Divides a b) (g : r.Divides b c) : r.Divides a c :=
  h.elim (fun m hm => g.elim (fun n hn => ⟨r.mul m n, law.trans hn
    (law.trans (law.mul_congr hm (law.refl n)) (law.mul_assoc a m n))⟩))

/-- A product is divisible by its left factor. -/
theorem mul_right (a b : A) : r.Divides a (r.mul a b) := ⟨b, law.refl (r.mul a b)⟩

/-- A product is divisible by its right factor. -/
theorem mul_left (a b : A) : r.Divides b (r.mul a b) := ⟨a, law.mul_comm a b⟩

/-- Everything divides zero. -/
theorem zero (a : A) : r.Divides a r.zero := ⟨r.zero, law.symm (law.mul_zero a)⟩

/-- One divides everything. -/
theorem one (a : A) : r.Divides r.one a := ⟨a, law.symm (law.one_mul a)⟩

/-- A common divisor divides every sum. -/
theorem add {a b c : A} (h : r.Divides a b) (g : r.Divides a c) : r.Divides a (r.add b c) :=
  h.elim (fun m hm => g.elim (fun n hn => ⟨r.add m n,
    law.trans (law.add_congr hm hn) (law.symm (law.mul_add a m n))⟩))

/-- A divisor of an element divides its multiples. -/
theorem mul {a b : A} (h : r.Divides a b) (c : A) : r.Divides a (r.mul b c) :=
  trans law h (mul_right law b c)

/-- A divisor of an element divides its multiples. -/
theorem mul' {a b : A} (c : A) (h : r.Divides a b) : r.Divides a (r.mul c b) :=
  trans law h (mul_left law c b)

/-- A divisor of an element divides its negative. -/
theorem neg {a b : A} (h : r.Divides a b) : r.Divides a (r.neg b) :=
  h.elim (fun m hm => ⟨r.neg m, law.trans (law.neg_congr hm) (law.symm (law.mul_neg a m))⟩)

/-- If `b - a` divides an element, then so does `a - b`. -/
theorem sub_comm {a b c : A} (h : r.Divides (r.sub b a) c) : r.Divides (r.sub a b) c :=
  h.elim (fun m hm => ⟨r.neg m, law.trans hm (prove r law (vars r a b m a a a a a)
    ((e1.sub e0).mul e2) ((e0.sub e1).mul e2.neg) rfl)⟩)

/-- A common divisor divides every difference. -/
theorem sub {a b c : A} (h : r.Divides a b) (g : r.Divides a c) : r.Divides a (r.sub b c) :=
  add law h (neg law g)

/-- Products of divisors divide the products. -/
theorem mul_mul {a b c d : A} (h : r.Divides a b) (g : r.Divides c d) :
    r.Divides (r.mul a c) (r.mul b d) :=
  h.elim (fun m hm => g.elim (fun n hn => ⟨r.mul m n, law.trans (law.mul_congr hm hn)
    (prove r law (vars r a c m n a a a a) ((e0.mul e2).mul (e1.mul e3))
      ((e0.mul e1).mul (e2.mul e3)) rfl)⟩))

/-- Powers of a divisor divide the powers. -/
theorem pow {a b : A} (h : r.Divides a b) (n : Nat) :
    r.Divides (r.toCommSemiringOps.pow a n) (r.toCommSemiringOps.pow b n) :=
  Nat.rec (motive := fun n => r.Divides (r.toCommSemiringOps.pow a n)
      (r.toCommSemiringOps.pow b n)) (refl law r.one) (fun _ ih => mul_mul law h ih) n

/-- A divisor of a sum and of its left term divides its right term. -/
theorem of_add {a b c : A} (h : r.Divides a (r.add b c)) (g : r.Divides a b) : r.Divides a c :=
  congr law (law.refl a)
    (prove r law (vars r b c b b b b b b) ((e0.add e1).sub e0) e1 rfl) (sub law h g)

end Divides

namespace Comaximal

/-- The pair may be exchanged. -/
theorem symm {a b : A} (h : r.Comaximal a b) : r.Comaximal b a :=
  h.elim (fun u h => h.elim (fun v h =>
    ⟨v, u, law.trans (law.add_comm (r.mul v b) (r.mul u a)) h⟩))

/-- Divisors of two elements that combine to one also combine to one. -/
theorem of_divides {a b c d : A} (h : r.Comaximal a b) (hc : r.Divides c a)
    (hd : r.Divides d b) : r.Comaximal c d :=
  h.elim (fun u h => h.elim (fun v h => hc.elim (fun m hm => hd.elim (fun n hn =>
    ⟨r.mul u m, r.mul v n, law.trans
      (law.trans
        (prove r law (vars r u m v n c d c c)
          (((e0.mul e1).mul e4).add ((e2.mul e3).mul e5))
          ((e0.mul (e4.mul e1)).add (e2.mul (e5.mul e3))) rfl)
        (law.add_congr (law.mul_congr (law.refl u) (law.symm hm))
          (law.mul_congr (law.refl v) (law.symm hn)))) h⟩))))

/-- Combining to one depends only on the elements up to the relation. -/
theorem congr {a b c d : A} (h : r.eqv a b) (g : r.eqv c d) (k : r.Comaximal a c) :
    r.Comaximal b d :=
  of_divides law k (Divides.of_eqv law (law.symm h)) (Divides.of_eqv law (law.symm g))

/-- If `a` combines to one with `b` and divides `b c`, it divides `c`. -/
theorem divides {a b c : A} (h : r.Comaximal a b) (g : r.Divides a (r.mul b c)) :
    r.Divides a c :=
  h.elim (fun u h => h.elim (fun v h => g.elim (fun m hm =>
    ⟨r.add (r.mul u c) (r.mul v m),
      proveOf₂ law (vars r a b c u v m a a) e2 (e0.mul ((e3.mul e2).add (e4.mul e5)))
        e2.neg ((e3.mul e0).add (e4.mul e1)) .one e4 (e1.mul e2) (e0.mul e5) h hm rfl⟩)))

/-- An element that combines to one with two others combines to one with their product. -/
theorem mul {a b c : A} (h : r.Comaximal a b) (g : r.Comaximal a c) :
    r.Comaximal a (r.mul b c) :=
  h.elim (fun u h => h.elim (fun v h => g.elim (fun s g => g.elim (fun t g =>
    ⟨r.add (r.add (r.mul (r.mul u a) s) (r.mul (r.mul u t) c)) (r.mul (r.mul v b) s),
      r.mul v t,
      law.trans
        (prove r law (vars r a b c u v s t a)
          (((((e3.mul e0).mul e5).add ((e3.mul e6).mul e2)).add ((e4.mul e1).mul e5)).mul e0 |>.add
            ((e4.mul e6).mul (e1.mul e2)))
          (((e3.mul e0).add (e4.mul e1)).mul ((e5.mul e0).add (e6.mul e2))) rfl)
        (law.trans (law.mul_congr h g) (law.mul_one r.one))⟩))))

/-- Adding a multiple of the first element to the second keeps the pair combining to one. -/
theorem add_right {a b c : A} (h : r.Comaximal a b) (g : r.Divides a c) :
    r.Comaximal a (r.add b c) :=
  h.elim (fun u h => h.elim (fun v h => g.elim (fun m hm =>
    ⟨r.sub u (r.mul v m), v, law.trans
      (law.add_congr (law.refl (r.mul (r.sub u (r.mul v m)) a))
        (law.mul_congr (law.refl v) (law.add_congr (law.refl b) hm)))
      (law.trans (prove r law (vars r a b u v m a a a)
        (((e2.sub (e3.mul e4)).mul e0).add (e3.mul (e1.add (e0.mul e4))))
        ((e2.mul e0).add (e3.mul e1)) rfl) h)⟩)))

/-- Every element combines to one with a unit. -/
theorem of_unit (a : A) {b : A} (h : r.Divides b r.one) : r.Comaximal a b :=
  h.elim (fun m hm => ⟨r.zero, m, law.trans
    (law.add_congr (law.zero_mul a) (law.mul_comm m b))
    (law.trans (law.zero_add (r.mul b m)) (law.symm hm))⟩)

/-- An element that combines to one with another combines to one with its powers. -/
theorem pow {a b : A} (h : r.Comaximal a b) (n : Nat) :
    r.Comaximal a (r.toCommSemiringOps.pow b n) :=
  Nat.rec (motive := fun n => r.Comaximal a (r.toCommSemiringOps.pow b n))
    (of_unit law a (Divides.refl law r.one)) (fun _ ih => mul law h ih) n

/-- An element that combines to one with one of its multiples is a unit. -/
theorem unit {a b : A} (h : r.Comaximal a b) (g : r.Divides a b) : r.Divides a r.one :=
  divides law h (Divides.congr law (law.refl a) (law.symm (law.mul_one b)) g)

/-- If `a` and `b` combine to one and both divide `c`, their product divides `c`. -/
theorem mul_divides {a b c : A} (h : r.Comaximal a b) (ha : r.Divides a c)
    (hb : r.Divides b c) : r.Divides (r.mul a b) c :=
  ha.elim (fun m hm =>
    have hm' : r.Divides b m :=
      divides law (symm law h) (Divides.congr law (law.refl b) hm hb)
    Divides.congr law (law.refl (r.mul a b)) (law.symm hm)
      (Divides.mul_mul law (Divides.refl law a) hm'))

end Comaximal

end Omega.CommRingOps
