/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.List.Basic
public import OmegaMath.Algebra.Semiring.Polynomial.Derivative
public import OmegaMath.Algebra.Semiring.Polynomial.LinearFactors

/-!
Omega original.

Roots and linear factors over a commutative ring. The power `(X - c) ^ m` divides `p` exactly when
the divided-power derivatives of `p` of all orders below `m` vanish at `c`. If the differences of
several points are units, the product of such powers divides `p`. When the exponents add up to the
degree, `p` is its highest coefficient times this product, so that every coefficient of `p` is an
elementary symmetric function of the roots up to a factor. No test for zero is needed.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

open Polynomial (Expr Variables prove proveOf proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open CommRingOps (Divides Comaximal)

variable {B : Type} {relation : B → B → Prop} {r : CommRingOps B relation} (law : r.Laws)

private def vars (r : CommRingOps B relation) (a b c d : B) : Variables B :=
  .cons a (.cons b (.cons c (.cons d (.cons a (.cons a (.cons a (.cons a (.nil r))))))))

include law

/-! ### One root -/

omit law in
/-- If the coefficients of `p` of all degrees below `m` are zero, every value of `p` is divisible by
the power `y ^ m` of the argument. -/
private theorem pow_divides_aeval {D : Type} {relation' : D → D → Prop}
    {s : CommRingOps D relation'}
    (lawS : s.Laws) {f : B → D} (hf : r.toCommSemiringOps.IsHom s.toCommSemiringOps f) (y : D)
    (m : Nat) : ∀ p : List B,
      (∀ k, Nat.lt k m → r.eqv (coeff r.toCommSemiringOps p k) r.zero) →
      s.Divides (s.toCommSemiringOps.pow y m) (aeval s.toCommSemiringOps f p y) :=
  Nat.rec (motive := fun m => ∀ p : List B,
      (∀ k, Nat.lt k m → r.eqv (coeff r.toCommSemiringOps p k) r.zero) →
      s.Divides (s.toCommSemiringOps.pow y m) (aeval s.toCommSemiringOps f p y))
    (fun _ _ => Divides.one lawS _)
    (fun m ih p => List.rec (motive := fun p =>
        (∀ k, Nat.lt k m.succ → r.eqv (coeff r.toCommSemiringOps p k) r.zero) →
        s.Divides (s.toCommSemiringOps.pow y m.succ) (aeval s.toCommSemiringOps f p y))
      (fun _ => Divides.zero lawS _)
      (fun _ p _ h => Divides.congr lawS (lawS.refl _)
        (lawS.symm (lawS.toCommSemiringLaws.add_of_left_zero
          (lawS.trans (hf.congr (h Nat.zero (Nat.succ_pos m))) hf.map_zero) _))
        (Divides.mul_mul lawS (Divides.refl lawS y)
          (ih p (fun k l => h k.succ (Nat.succ_lt_succ l))))) p) m

/-- The linear factor is the difference of `X` and a constant. -/
theorem linear_eqv (c : B) : (polyRing r).eqv (linear r c)
    ((polyRing r).sub (X r.toCommSemiringOps) (C c)) := fun k =>
  Nat.rec (motive := fun k => r.eqv (coeff r.toCommSemiringOps (linear r c) k)
      (coeff r.toCommSemiringOps ((polyRing r).sub (X r.toCommSemiringOps) (C c)) k))
    (law.symm (law.zero_add (r.neg c))) (fun k _ => Nat.rec
      (motive := fun k => r.eqv (coeff r.toCommSemiringOps (linear r c) k.succ)
        (coeff r.toCommSemiringOps ((polyRing r).sub (X r.toCommSemiringOps) (C c)) k.succ))
      (law.refl r.one) (fun _ _ => law.refl r.zero) k) k

/-- The value of `X - c` at `d` is `d - c`. -/
theorem eval_linear (c d : B) : r.eqv (eval r.toCommSemiringOps (linear r c) d) (r.sub d c) :=
  let s := law.toCommSemiringLaws
  have hom := eval_isRingHom law d
  have id := r.toCommSemiringOps.isHom_id s
  law.trans (hom.congr (linear_eqv law c)) (law.trans
    (hom.map_sub (r := polyRing r) (polyRingLaws law) law (X r.toCommSemiringOps) (C c))
    (law.add_congr (aeval_X s id d) (law.neg_congr (aeval_C s c d))))

private theorem eval_hasse_linear_mul_zero (c : B) (q : List B) :
    r.eqv (eval r.toCommSemiringOps
      (hasse r.toCommSemiringOps Nat.zero ((polyRing r).mul (linear r c) q)) c) r.zero :=
  let s := law.toCommSemiringLaws
  have hom := eval_isRingHom law c
  law.trans (hom.congr (hasse_zero s _)) (law.trans (hom.map_mul (linear r c) q)
    (s.mul_of_left_zero (law.trans (eval_linear law c c) (law.add_neg c)) _))

private theorem eval_hasse_linear_mul_succ (c : B) (k : Nat) (q : List B) :
    r.eqv (eval r.toCommSemiringOps
        (hasse r.toCommSemiringOps k.succ ((polyRing r).mul (linear r c) q)) c)
      (eval r.toCommSemiringOps (hasse r.toCommSemiringOps k q) c) :=
  let s := law.toCommSemiringLaws
  let R := r.toCommSemiringOps
  let P := polyRingLaws law
  let H := hasse R k.succ q
  have id := R.isHom_id s
  have hom := eval_isRingHom law c
  have split : (polyRing r).eqv ((polyRing r).mul (linear r c) q)
      (add R (smul R (r.neg c) q) (List.cons r.zero q)) :=
    P.add_congr (P.refl (smul R (r.neg c) q)) (fun i => Nat.rec
      (motive := fun i => r.eqv (coeff R (List.cons r.zero ((polyRing r).mul (polyRing r).one q)) i)
        (coeff R (List.cons r.zero q) i)) (law.refl r.zero) (fun i _ => P.one_mul q i) i)
  have scaled : Same R (hasse R k.succ (smul R (r.neg c) q)) (smul R (r.neg c) H) := fun i =>
    law.trans (coeff_hasse s k.succ _ i) (law.trans
      (s.nsmul_congr _ (coeff_smul s (r.neg c) q (i.add k.succ)))
      (law.trans (s.nsmul_mul_right _ (r.neg c) _) (law.trans
        (law.mul_congr (law.refl (r.neg c)) (law.symm (coeff_hasse s k.succ q i)))
        (law.symm (coeff_smul s (r.neg c) H i)))))
  law.trans (hom.congr (P.trans (hasse_congr s k.succ split) (P.trans (hasse_add s k.succ _ _)
      (P.add_congr scaled (hasse_succ_cons s k r.zero q)))))
    (law.trans (law.trans (hom.map_add _ _) (law.add_congr (aeval_smul s id (r.neg c) H c)
        (law.trans (hom.map_add _ _) (law.add_congr (law.refl _) (aeval_shift s id H c)))))
      (prove r law (vars r c (eval R H c) (eval R (hasse R k q) c) c)
        ((e0.neg.mul e1).add (e2.add (e0.mul e1))) e2 rfl))

/-- **Multiplicity and linear factors.** The power `(X - c) ^ m` divides `p` exactly when the
divided-power derivatives of `p` of all orders below `m` vanish at `c`. -/
theorem linear_pow_divides_iff (c : B) (m : Nat) (p : List B) :
    Iff ((polyRing r).Divides ((polyRing r).toCommSemiringOps.pow (linear r c) m) p)
      (∀ k, Nat.lt k m →
        r.eqv (eval r.toCommSemiringOps (hasse r.toCommSemiringOps k p) c) r.zero) :=
  let s := law.toCommSemiringLaws
  let R := r.toCommSemiringOps
  let S := (polyRing r).toCommSemiringOps
  let P := polyRingLaws law
  have hom := eval_isRingHom law c
  have id := R.isHom_id s
  Iff.intro
    (Nat.rec (motive := fun m => ∀ p : List B,
        (polyRing r).Divides (S.pow (linear r c) m) p →
        ∀ k, Nat.lt k m → r.eqv (eval R (hasse R k p) c) r.zero)
      (fun _ _ k l => False.elim (Nat.not_lt_zero k l))
      (fun m ih p h k => h.elim (fun q hq =>
        have e : (polyRing r).eqv p
            ((polyRing r).mul (linear r c) ((polyRing r).mul (S.pow (linear r c) m) q)) :=
          P.trans hq (P.mul_assoc (linear r c) (S.pow (linear r c) m) q)
        Nat.rec (motive := fun k => Nat.lt k m.succ → r.eqv (eval R (hasse R k p) c) r.zero)
          (fun _ => law.trans (hom.congr (hasse_congr s Nat.zero e))
            (eval_hasse_linear_mul_zero law c _))
          (fun k _ l => law.trans (hom.congr (hasse_congr s k.succ e))
            (law.trans (eval_hasse_linear_mul_succ law c k _)
              (ih _ (Divides.mul_right P _ q) k (Nat.lt_of_succ_lt_succ l)))) k)) m p)
    (fun h => Divides.congr P (P.refl _)
      (P.trans (aeval_taylor P.toCommSemiringLaws (C_isRingHom law) c p (linear r c))
        (P.trans (aeval_congr s P.toCommSemiringLaws (C_isRingHom law)
          (P.refl p)
          (P.trans (P.add_congr (P.refl (C c)) (linear_eqv law c))
            (prove (polyRing r) P
              (.cons (C c) (.cons (X R) (.nil (polyRing r)))) (e0.add (e1.sub e0)) e1 rfl)))
          (aeval_X_left s p)))
      (pow_divides_aeval P (C_isRingHom law) (linear r c) m (taylor R (fun a => a) c p)
        (fun k l => law.trans (coeff_taylor s s id c p k) (h k l))))

/-! ### Several roots -/

/-- If the difference of `c` and `d` is a unit, some combination of `X - c` and `X - d` is one. -/
theorem comaximal_linear {c d : B} (h : r.Divides (r.sub c d) r.one) :
    (polyRing r).Comaximal (linear r c) (linear r d) :=
  let P := polyRingLaws law
  let R := r.toCommSemiringOps
  have hom := C_isRingHom law
  h.elim (fun u hu =>
    have e : (polyRing r).eqv (polyRing r).one
        ((polyRing r).mul ((polyRing r).sub (C c) (C d)) (C u)) :=
      P.trans (hom.congr hu) (P.trans (hom.map_mul (r.sub c d) u)
        (P.mul_congr (hom.map_sub law P c d) (P.refl (C u))))
    ⟨C (r.neg u), C u, P.trans
      (P.add_congr (P.mul_congr (hom.map_neg law P u) (linear_eqv law c))
        (P.mul_congr (P.refl (C u)) (linear_eqv law d)))
      (P.trans (prove (polyRing r) P
          (.cons (C u) (.cons (C c) (.cons (C d) (.cons (X R) (.nil (polyRing r))))))
          ((e0.neg.mul (e3.sub e1)).add (e0.mul (e3.sub e2))) ((e1.sub e2).mul e0) rfl)
        (P.symm e))⟩)

/-- The product for a list with `c` repeated `m` times before `L` is `(X - c) ^ m` times the
product for `L`. -/
theorem rootProduct_repeated (c : B) (m : Nat) (L : List B) :
    (polyRing r).eqv (rootProduct r (repeated c m L))
      ((polyRing r).mul ((polyRing r).toCommSemiringOps.pow (linear r c) m) (rootProduct r L)) :=
  let P := polyRingLaws law
  Nat.rec (motive := fun m => (polyRing r).eqv (rootProduct r (repeated c m L))
      ((polyRing r).mul ((polyRing r).toCommSemiringOps.pow (linear r c) m) (rootProduct r L)))
    (P.symm (P.one_mul _))
    (fun _ ih => P.trans (P.mul_congr (P.refl (linear r c)) ih)
      (P.symm (P.mul_assoc (linear r c) _ _))) m

/-- Each factor divides the product. -/
theorem linear_divides_rootProduct {c : B} {L : List B} (m : List.Mem c L) :
    (polyRing r).Divides (linear r c) (rootProduct r L) :=
  let P := polyRingLaws law
  List.Mem.rec (motive := fun L _ => (polyRing r).Divides (linear r c) (rootProduct r L))
    (fun _ => Divides.mul_right P _ _) (fun b _ _ ih => Divides.mul' P (linear r b) ih) m

/-- The product of the factors `X - c` over the members `c` of a list vanishes at every number that
is equal to a member. -/
theorem eval_rootProduct_eq_zero {L : List B} {c d : B} (m : List.Mem c L) (e : r.eqv d c) :
    r.eqv (eval r.toCommSemiringOps (rootProduct r L) d) r.zero :=
  have hom := eval_isRingHom law d
  (linear_divides_rootProduct law m).elim (fun q hq => law.trans (hom.congr hq)
    (law.trans (hom.map_mul (linear r c) q) (law.toCommSemiringLaws.mul_of_left_zero
      (law.trans (eval_linear law c d) (law.trans (law.add_congr e (law.refl _))
        (law.add_neg c))) _)))

/-- If the differences of any two members of a list of pairs `(c, m)` are units in the first
entries and every `(X - c) ^ m` divides `p`, the product of these powers divides `p`. -/
theorem rootProduct_divides {p : List B} {L : List (Prod B Nat)}
    (apart : List.Pairwise (fun a b => r.Divides (r.sub a.fst b.fst) r.one) L)
    (h : ∀ a : Prod B Nat, List.Mem a L →
      (polyRing r).Divides ((polyRing r).toCommSemiringOps.pow (linear r a.fst) a.snd) p) :
    (polyRing r).Divides (rootProduct r (withMultiplicity L)) p :=
  let P := polyRingLaws law
  let S := (polyRing r).toCommSemiringOps
  have coprime (a : Prod B Nat) (L : List (Prod B Nat)) :
      (∀ b : Prod B Nat, List.Mem b L → r.Divides (r.sub a.fst b.fst) r.one) →
      (polyRing r).Comaximal (S.pow (linear r a.fst) a.snd)
        (rootProduct r (withMultiplicity L)) :=
    List.rec (motive := fun L =>
        (∀ b : Prod B Nat, List.Mem b L → r.Divides (r.sub a.fst b.fst) r.one) →
        (polyRing r).Comaximal (S.pow (linear r a.fst) a.snd)
          (rootProduct r (withMultiplicity L)))
      (fun _ => Comaximal.of_unit P _ (Divides.refl P (polyRing r).one))
      (fun b L ih k => Comaximal.congr P (P.refl _)
        (P.symm (rootProduct_repeated law b.fst b.snd (withMultiplicity L)))
        (Comaximal.mul P
          (Comaximal.symm P (Comaximal.pow P (Comaximal.symm P
            (Comaximal.pow P (comaximal_linear law (k b (List.Mem.head L))) b.snd)) a.snd))
          (ih (fun (e : Prod B Nat) m => k e (List.Mem.tail b m))))) L
  List.Pairwise.rec (motive := fun L _ => (∀ a : Prod B Nat, List.Mem a L →
      (polyRing r).Divides (S.pow (linear r a.fst) a.snd) p) →
      (polyRing r).Divides (rootProduct r (withMultiplicity L)) p)
    (fun _ => Divides.one P p)
    (fun {a L} first _ ih h => Divides.congr P
      (P.symm (rootProduct_repeated law a.fst a.snd (withMultiplicity L))) (P.refl p)
      (Comaximal.mul_divides P (coprime a L first) (h a (List.Mem.head L))
        (ih (fun (b : Prod B Nat) m => h b (List.Mem.tail a m))))) apart h

/-- If `p` vanishes at all members of a list whose differences are units, then the product of the
factors `X - c` for the members `c` divides `p`. -/
theorem rootProduct_divides_of_roots {L : List B} {p : List B}
    (apart : List.Pairwise (fun c d => r.Divides (r.sub c d) r.one) L)
    (root : ∀ c, List.Mem c L → r.eqv (eval r.toCommSemiringOps p c) r.zero) :
    (polyRing r).Divides (rootProduct r L) p :=
  let P := polyRingLaws law
  let s := law.toCommSemiringLaws
  have coprime (c : B) (L : List B) : (∀ d, List.Mem d L → r.Divides (r.sub c d) r.one) →
      (polyRing r).Comaximal (linear r c) (rootProduct r L) :=
    List.rec (motive := fun L => (∀ d, List.Mem d L → r.Divides (r.sub c d) r.one) →
        (polyRing r).Comaximal (linear r c) (rootProduct r L))
      (fun _ => Comaximal.of_unit P _ (Divides.refl P (polyRing r).one))
      (fun d L ih k => Comaximal.mul P (comaximal_linear law (k d (List.Mem.head L)))
        (ih (fun e m => k e (List.Mem.tail d m)))) L
  have factor (c : B) (h : r.eqv (eval r.toCommSemiringOps p c) r.zero) :
      (polyRing r).Divides (linear r c) p :=
    Divides.congr P (P.mul_one (linear r c)) (P.refl p)
      ((linear_pow_divides_iff law c Nat.zero.succ p).mpr (Nat.rec
        (fun _ => law.trans ((eval_isRingHom law c).congr (hasse_zero s p)) h)
        (fun k _ l => False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ l)))))
  List.Pairwise.rec (motive := fun L _ =>
      (∀ c, List.Mem c L → r.eqv (eval r.toCommSemiringOps p c) r.zero) →
      (polyRing r).Divides (rootProduct r L) p)
    (fun _ => Divides.one P p)
    (fun {c L} first _ ih root => Comaximal.mul_divides P (coprime c L first)
      (factor c (root c (List.Mem.head L))) (ih (fun d m => root d (List.Mem.tail c m))))
    apart root

/-- If a polynomial of degree `n` with the highest coefficient one divides a polynomial `p` without
coefficients above the degree `n`, then `p` is its coefficient of degree `n` times the divisor. -/
theorem IsMonic.eqv_of_divides {q p : List B} {n : Nat} (h : IsMonic r q n)
    (d : (polyRing r).Divides q p)
    (small : ∀ k, Nat.lt n k → r.eqv (coeff r.toCommSemiringOps p k) r.zero) :
    (polyRing r).eqv p ((polyRing r).mul (C (coeff r.toCommSemiringOps p n)) q) :=
  let s := law.toCommSemiringLaws
  let P := polyRingLaws law
  let R := r.toCommSemiringOps
  d.elim (fun u hu =>
    have top (j : Nat) (above : ∀ k, Nat.lt j k → r.eqv (coeff R u k) r.zero) :
        r.eqv (coeff R p (n.add j)) (coeff R u j) :=
      law.trans (hu (n.add j)) (law.trans (coeff_mul_top s h.above above)
        (law.trans (law.mul_congr h.top (law.refl _)) (law.one_mul _)))
    have only : ∀ k, Nat.lt Nat.zero k → r.eqv (coeff R u k) r.zero :=
      Nat.rec (motive := fun j => (∀ k, Nat.lt j k → r.eqv (coeff R u k) r.zero) →
          ∀ k, Nat.lt Nat.zero k → r.eqv (coeff R u k) r.zero) (fun a => a)
        (fun j ih above => ih (fun k l => (Nat.eq_or_lt_of_le l).elim
          (fun e => Eq.subst (motive := fun k => r.eqv (coeff R u k) r.zero) e
            (law.trans (law.symm (top j.succ above))
              (small (n.add j.succ) (Nat.succ_le_succ (Nat.le_add_right n j)))))
          (above k))) u.length
        (fun k l => coeff_eq_zero_of_length_le s u k (Nat.le_of_lt l))
    have constant : (polyRing r).eqv u (C (coeff R p n)) := fun k => Nat.rec
      (motive := fun k => r.eqv (coeff R u k) (coeff R (C (coeff R p n)) k))
      (law.symm (top Nat.zero only)) (fun k _ => only k.succ (Nat.succ_pos k)) k
    P.trans hu (P.trans (P.mul_congr (P.refl q) constant) (P.mul_comm q _)))

/-- **A polynomial with as many roots as its degree.** Let the differences of any two members of a
list of pairs `(c, m)` be units in the first entries, let every `(X - c) ^ m` divide `p`, and let
`p` have no coefficients above the sum `n` of the multiplicities. Then `p` is its coefficient of
degree `n` times the product of these powers. -/
theorem eqv_rootProduct {p : List B} {L : List (Prod B Nat)}
    (apart : List.Pairwise (fun a b => r.Divides (r.sub a.fst b.fst) r.one) L)
    (h : ∀ a : Prod B Nat, List.Mem a L →
      (polyRing r).Divides ((polyRing r).toCommSemiringOps.pow (linear r a.fst) a.snd) p)
    (small : ∀ k, Nat.lt (totalMultiplicity L) k →
      r.eqv (coeff r.toCommSemiringOps p k) r.zero) :
    (polyRing r).eqv p ((polyRing r).mul
      (C (coeff r.toCommSemiringOps p (totalMultiplicity L)))
      (rootProduct r (withMultiplicity L))) :=
  IsMonic.eqv_of_divides law (Eq.subst (motive := IsMonic r _) (length_withMultiplicity L)
    (isMonic_rootProduct law (withMultiplicity L))) (rootProduct_divides law apart h) small

/-- **Coefficients and roots.** If `p` is a constant `a` times `(X - c₁) ... (X - cₙ)`, its
coefficient of degree `k` is `a` times `(-1) ^ j` times the elementary symmetric function of degree
`j = n - k` of `c₁, ..., cₙ`. -/
theorem coeff_of_eqv_rootProduct {p : List B} {a : B} {L : List B}
    (h : (polyRing r).eqv p ((polyRing r).mul (C a) (rootProduct r L))) {k j : Nat}
    (e : Eq (k.add j) L.length) :
    r.eqv (coeff r.toCommSemiringOps p k)
      (r.mul a (r.mul (r.toCommSemiringOps.pow (r.neg r.one) j) (elementarySymmetric r L j))) :=
  let s := law.toCommSemiringLaws
  law.trans (h k) (law.trans (law.trans (coeff_add s (smul r.toCommSemiringOps a _) _ k)
      (law.trans (law.add_congr (coeff_smul s a (rootProduct r L) k)
        (Nat.rec (motive := fun k => r.eqv
            (coeff r.toCommSemiringOps (List.cons r.zero List.nil) k) r.zero)
          (law.refl r.zero) (fun _ _ => law.refl r.zero) k)) (law.add_zero _)))
    (law.mul_congr (law.refl a) (coeff_rootProduct law L k j e)))

/-- The square of a power of minus one is one. -/
theorem sign_mul_sign (j : Nat) :
    r.eqv (r.mul (r.toCommSemiringOps.pow (r.neg r.one) j)
      (r.toCommSemiringOps.pow (r.neg r.one) j)) r.one :=
  Nat.rec (motive := fun j => r.eqv (r.mul (r.toCommSemiringOps.pow (r.neg r.one) j)
      (r.toCommSemiringOps.pow (r.neg r.one) j)) r.one) (law.mul_one r.one)
    (fun j ih => law.trans (prove r law
      (.cons (r.toCommSemiringOps.pow (r.neg r.one) j) (.nil r))
      ((Expr.one.neg.mul e0).mul (Expr.one.neg.mul e0)) (e0.mul e0) rfl) ih) j

/-- If `p` is a constant `a` with the inverse `b` times `(X - c₁) ... (X - cₙ)`, the elementary
symmetric function of degree `j = n - k` of `c₁, ..., cₙ` is `(-1) ^ j` times the coefficient of `p`
of degree `k` times `b`. -/
theorem elementarySymmetric_of_eqv_rootProduct {p : List B} {a b : B} {L : List B}
    (h : (polyRing r).eqv p ((polyRing r).mul (C a) (rootProduct r L)))
    (unit : r.eqv (r.mul a b) r.one) {k j : Nat} (e : Eq (k.add j) L.length) :
    r.eqv (elementarySymmetric r L j) (r.mul (r.toCommSemiringOps.pow (r.neg r.one) j)
      (r.mul (coeff r.toCommSemiringOps p k) b)) :=
  let u := r.toCommSemiringOps.pow (r.neg r.one) j
  let E := elementarySymmetric r L j
  law.symm (law.trans
    (law.mul_congr (law.refl u) (law.mul_congr (coeff_of_eqv_rootProduct law h e) (law.refl b)))
    (law.trans (prove r law (vars r u E a b) (e0.mul ((e2.mul (e0.mul e1)).mul e3))
        (((e0.mul e0).mul (e2.mul e3)).mul e1) rfl)
      (law.trans (law.mul_congr (law.trans (law.mul_congr (sign_mul_sign law j) unit)
        (law.mul_one r.one)) (law.refl E)) (law.one_mul E))))

/-! ### The number of roots -/

omit law in
/-- A list of pairs with a member `(c, n + 1)` can be changed to contain `(c, n)` instead, which
lowers the sum of the multiplicities by one. -/
private theorem lower_multiplicity {a : Prod B Nat} {n : Nat} (e : Eq a.snd n.succ)
    {L : List (Prod B Nat)} (m : List.Mem a L) :
    Exists (fun M => And (Eq (totalMultiplicity L) (totalMultiplicity M).succ)
      (And (∀ b : Prod B Nat, List.Mem b M → Or (List.Mem b L) (Eq b (Prod.mk a.fst n)))
        (∀ b : Prod B Nat, List.Mem b L →
          Exists (fun d => And (List.Mem d M) (Eq d.fst b.fst))))) :=
  List.Mem.rec (motive := fun L _ =>
      Exists (fun M => And (Eq (totalMultiplicity L) (totalMultiplicity M).succ)
        (And (∀ b : Prod B Nat, List.Mem b M → Or (List.Mem b L) (Eq b (Prod.mk a.fst n)))
          (∀ b : Prod B Nat, List.Mem b L →
            Exists (fun d => And (List.Mem d M) (Eq d.fst b.fst))))))
    (fun L => ⟨List.cons (Prod.mk a.fst n) L,
      (congrArg (fun i => Nat.add i (totalMultiplicity L)) e).trans
        (Nat.succ_add n (totalMultiplicity L)),
      fun _ m => (List.mem_cons.mp m).elim Or.inr (fun m => Or.inl (List.Mem.tail a m)),
      fun b m => (List.mem_cons.mp m).elim
        (fun q => ⟨Prod.mk a.fst n, List.Mem.head L,
          show Eq a.fst b.fst from congrArg Prod.fst q.symm⟩)
        (fun m => ⟨b, List.Mem.tail _ m, rfl⟩)⟩)
    (fun c {L} _ ih => ih.elim (fun M hM => ⟨List.cons c M,
      (congrArg (Nat.add c.snd) hM.left),
      fun b m => (List.mem_cons.mp m).elim
        (fun q => Or.inl (Eq.subst (motive := fun b => List.Mem b (List.cons c L)) q.symm
          (List.Mem.head L)))
        (fun m => (hM.right.left b m).elim (fun m => Or.inl (List.Mem.tail c m)) Or.inr),
      fun b m => (List.mem_cons.mp m).elim
        (fun q => ⟨c, List.Mem.head M, congrArg Prod.fst q.symm⟩)
        (fun m => (hM.right.right b m).elim (fun d hd =>
          ⟨d, List.Mem.tail c hd.left, hd.right⟩))⟩)) m

/-- If the product of the factors `X - c` for the members `c` of a list divides `p`, every `c`
equals the first entry of a pair `(d, m)` of a second list, and for no pair `(X - d) ^ (m + 1)`
divides `p`, then the first list is at most as long as the sum of the multiplicities `m`. -/
theorem length_le_totalMultiplicity (K : List B) : ∀ (p : List B) (L : List (Prod B Nat)),
    (polyRing r).Divides (rootProduct r K) p →
    (∀ c, List.Mem c K → Exists (fun a : Prod B Nat => And (List.Mem a L) (r.eqv c a.fst))) →
    (∀ a : Prod B Nat, List.Mem a L → Not ((polyRing r).Divides
      ((polyRing r).toCommSemiringOps.pow (linear r a.fst) a.snd.succ) p)) →
    Nat.le K.length (totalMultiplicity L) :=
  let P := polyRingLaws law
  let Q := polyRing r
  let S := Q.toCommSemiringOps
  have shift {c d : B} (h : r.eqv c d) : Q.eqv (linear r c) (linear r d) :=
    P.trans (linear_eqv law c) (P.trans (P.add_congr (P.refl _)
      (P.neg_congr ((C_isRingHom law).congr h))) (P.symm (linear_eqv law d)))
  List.rec (motive := fun K => ∀ (p : List B) (L : List (Prod B Nat)),
      Q.Divides (rootProduct r K) p →
      (∀ c, List.Mem c K → Exists (fun a : Prod B Nat => And (List.Mem a L) (r.eqv c a.fst))) →
      (∀ a : Prod B Nat, List.Mem a L → Not (Q.Divides (S.pow (linear r a.fst) a.snd.succ) p)) →
      Nat.le K.length (totalMultiplicity L))
    (fun _ L _ _ _ => Nat.zero_le (totalMultiplicity L))
    (fun c K ih p L h place exact => h.elim (fun s hs =>
      (place c (List.Mem.head K)).elim (fun a ha =>
      let p' := Q.mul (rootProduct r K) s
      have e : Q.eqv p (Q.mul (linear r a.fst) p') :=
        P.trans hs (P.trans (P.mul_assoc (linear r c) (rootProduct r K) s)
          (P.mul_congr (shift ha.right) (P.refl p')))
      have back {q : List B} (d : Q.Divides q p') : Q.Divides (Q.mul (linear r a.fst) q) p :=
        Divides.congr P (P.refl _) (P.symm e) (Divides.mul_mul P (Divides.refl P _) d)
      Nat.rec (motive := fun n => Eq a.snd n → Nat.le K.length.succ (totalMultiplicity L))
        (fun z => False.elim (exact a ha.left (Eq.subst
          (motive := fun n => Q.Divides (S.pow (linear r a.fst) (Nat.succ n)) p) z.symm
          (back (Divides.one P p')))))
        (fun _ _ z => (lower_multiplicity z ha.left).elim (fun M hM =>
          Eq.subst (motive := Nat.le K.length.succ) hM.left.symm (Nat.succ_le_succ
            (ih p' M (Divides.mul_right P _ s)
              (fun d m => (place d (List.Mem.tail c m)).elim (fun b hb =>
                (hM.right.right b hb.left).elim (fun b' hb' => ⟨b', hb'.left,
                  Eq.subst (motive := r.eqv d) hb'.right.symm hb.right⟩)))
              (fun b m d => (hM.right.left b m).elim
                (fun m => exact b m (Divides.congr P (P.refl _) (P.symm e)
                  (Divides.mul' P (linear r a.fst) d)))
                (fun q => exact a ha.left (Eq.subst
                  (motive := fun n => Q.Divides (S.pow (linear r a.fst) (Nat.succ n)) p) z.symm
                  (back (Eq.subst (motive := fun b : Prod B Nat =>
                    Q.Divides (S.pow (linear r b.fst) b.snd.succ) p') q d)))))))))
        a.snd rfl))) K

end Omega.CoeffList
