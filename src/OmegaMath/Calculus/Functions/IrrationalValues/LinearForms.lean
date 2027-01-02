/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Operations
public import OmegaMath.Algebra.QuadraticExt.Polynomial.Combination
public import OmegaMath.Calculus.DFiniteJet.Coefficients

/-!
Omega original.

Integer linear forms in `1` and the number `C(x) = Σ x ^ k / (2 k)!`, which is `cosh √x` for
`x > 0` and `cos √(-x)` for `x < 0`. For `x = c / d` and a candidate value `p / q` the scaled error
`q d ^ m (2 m)! (p / q - Σ_{k ≤ m} x ^ k / (2 k)!)` is an integer. Its iterated differences with the
factor `c` satisfy a recurrence, and the difference of order `n` is a multiple of `n!` up to terms
that are known modulo `n`.
-/

noncomputable section

@[expose] public section

namespace Omega.LinearForms

open Omega.Polynomial (Expr Variables prove proveOf proveOf₂ eval balance e0 e1 e2 e3 e4 e5 e6 e7)
open JetSeq (factorial factorial_succ)

/-! ### Identities modulo several relations -/

private def e8 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
private def e9 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ
private def e10 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
private def e11 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
private def e12 : Expr := .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
private def e13 : Expr :=
  .var Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ

private def four : Expr := Expr.two.add Expr.two

/-- The claim `a = b` follows from four relations when the certificate holds modulo all of them. -/
theorem proveOf₄ {A : Type} {rel : A → A → Prop} {r : CommRingOps A rel} (law : r.Laws)
    (vars : Variables A) (a b k p q l s t k' p' q' l' s' t' : Expr)
    (h : r.eqv (eval r vars p) (eval r vars q)) (g : r.eqv (eval r vars s) (eval r vars t))
    (h' : r.eqv (eval r vars p') (eval r vars q')) (g' : r.eqv (eval r vars s') (eval r vars t'))
    (cert : Eq
      (balance (a.add (Expr.one.mul (((k.mul q).add (l.mul t)).add ((k'.mul q').add (l'.mul t')))))
        (b.add (Expr.one.mul (((k.mul p).add (l.mul s)).add ((k'.mul p').add (l'.mul s'))))))
      (balance (b.add (Expr.one.mul (((k.mul p).add (l.mul s)).add ((k'.mul p').add (l'.mul s')))))
        (a.add (Expr.one.mul
          (((k.mul q).add (l.mul t)).add ((k'.mul q').add (l'.mul t'))))))) :
    r.eqv (eval r vars a) (eval r vars b) :=
  have m (e : Expr) {x y : A} (u : r.eqv x y) :
      r.eqv (r.mul (eval r vars e) x) (r.mul (eval r vars e) y) :=
    law.mul_congr (law.refl (eval r vars e)) u
  proveOf law vars a b .one (((k.mul p).add (l.mul s)).add ((k'.mul p').add (l'.mul s')))
    (((k.mul q).add (l.mul t)).add ((k'.mul q').add (l'.mul t')))
    (law.add_congr (law.add_congr (m k h) (m l g)) (law.add_congr (m k' h') (m l' g'))) cert

/-! ### Weights -/

/-- The factor `(2 m + 2) (2 m + 1)` between `(2 m)!` and `(2 m + 2)!`. -/
def weight (m : Nat) : Nat := (m.succ.add m.succ).mul (m.succ.add m)

/-- The difference `8 m + 10` of two consecutive weights. -/
def gap (m : Nat) : Nat :=
  let t := m.succ.add m.succ
  ((t.add t).add Nat.one).add ((t.add t).add Nat.one)

/-- The number `(2 m)!`. -/
def evenFactorial (m : Nat) : Nat := factorial (m.add m)

/-- `(2 m + 2)! = (2 m + 2) (2 m + 1) (2 m)!`. -/
theorem evenFactorial_succ (m : Nat) :
    Eq (evenFactorial m.succ) ((weight m).mul (evenFactorial m)) :=
  have inner : Eq (factorial (m.succ.add m)) ((m.succ.add m).mul (evenFactorial m)) :=
    Eq.subst (motive := fun t => Eq (factorial t) (t.mul (evenFactorial m))) (Nat.succ_add m m).symm
      (factorial_succ (m.add m))
  (factorial_succ (m.succ.add m)).trans
    ((congrArg (m.succ.add m.succ).mul inner).trans (Nat.mul_assoc _ _ _).symm)

private def weightExpr : Expr :=
  ((e0.add .one).add (e0.add .one)).mul ((e0.add .one).add e0)

private def gapExpr : Expr :=
  let t := (e0.add .one).add (e0.add .one)
  ((t.add t).add .one).add ((t.add t).add .one)

private theorem weight_succ (m : Nat) : Eq (Int.ofNat (weight m.succ))
    ((Int.ofNat (weight m)).add (Int.ofNat (gap m))) :=
  prove intRing intRingLaws (.cons (Int.ofNat m) (.nil intRing))
    ((((e0.add .one).add .one).add ((e0.add .one).add .one)).mul
      (((e0.add .one).add .one).add (e0.add .one)))
    (weightExpr.add gapExpr) rfl

private theorem gap_succ (m : Nat) : Eq (Int.ofNat (gap m.succ))
    ((Int.ofNat (gap m)).add
      (((Int.one.add Int.one).add (Int.one.add Int.one)).mul (Int.one.add Int.one))) :=
  prove intRing intRingLaws (.cons (Int.ofNat m) (.nil intRing))
    (let t := ((e0.add .one).add .one).add ((e0.add .one).add .one);
      ((t.add t).add .one).add ((t.add t).add .one))
    (gapExpr.add (four.mul Expr.two)) rfl

/-! ### Iterated differences -/

/-- The iterated differences of the integer sequence `s` with the factor `c`:
`difference c s (n + 1) m = c (difference c s n m) - difference c s n (m + 1)`. -/
def difference (c : Int) (s : Nat → Int) (n : Nat) : Nat → Int :=
  Nat.rec (motive := fun _ => Nat → Int) s
    (fun _ row m => (c.mul (row m)).add (row m.succ).neg) n

/-- `n` times the difference of order `n - 1`, and zero for `n = 0`. -/
def lowered (c : Int) (s : Nat → Int) (n m : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero
    (fun k _ => (Int.ofNat k.succ).mul (difference c s k m)) n

/-- `n (n - 1)` times the difference of order `n - 2`, and zero for `n < 2`. -/
def loweredTwice (c : Int) (s : Nat → Int) (n m : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) Int.zero
    (fun k _ => (Int.ofNat k.succ).mul (lowered c s k m)) n

variable {c : Int} {s : Nat → Int}

private theorem lowered_shift (n m : Nat) :
    Eq ((c.mul (lowered c s n m)).add (lowered c s n m.succ).neg)
      ((Int.ofNat n).mul (difference c s n m)) :=
  Nat.rec (motive := fun n => Eq ((c.mul (lowered c s n m)).add (lowered c s n m.succ).neg)
      ((Int.ofNat n).mul (difference c s n m)))
    (prove intRing intRingLaws (.cons c (.cons (s m) (.nil intRing)))
      ((e0.mul .zero).add (.neg .zero)) (Expr.zero.mul e1) rfl)
    (fun k _ => prove intRing intRingLaws (.cons c (.cons (Int.ofNat k.succ)
        (.cons (difference c s k m) (.cons (difference c s k m.succ) (.nil intRing)))))
      ((e0.mul (e1.mul e2)).add (e1.mul e3).neg) (e1.mul ((e0.mul e2).add e3.neg)) rfl) n

private theorem loweredTwice_shift (n m : Nat) :
    Eq (((c.mul (loweredTwice c s n m)).add (loweredTwice c s n m.succ).neg).add (lowered c s n m))
      ((Int.ofNat n).mul (lowered c s n m)) :=
  Nat.rec (motive := fun n =>
      Eq (((c.mul (loweredTwice c s n m)).add (loweredTwice c s n m.succ).neg).add
        (lowered c s n m)) ((Int.ofNat n).mul (lowered c s n m)))
    (prove intRing intRingLaws (.cons c (.nil intRing))
      (((e0.mul .zero).add (.neg .zero)).add .zero) (Expr.zero.mul .zero) rfl)
    (fun k _ =>
      let N := e1.add .one
      proveOf intRingLaws (.cons c (.cons (Int.ofNat k) (.cons (lowered c s k m)
          (.cons (lowered c s k m.succ) (.cons (difference c s k m) (.nil intRing))))))
        (((e0.mul (N.mul e2)).add (N.mul e3).neg).add (N.mul e4)) (N.mul (N.mul e4))
        N ((e0.mul e2).add e3.neg) (e1.mul e4) (lowered_shift k m) rfl) n

/-- The differences of a sequence with `s (m + 1) = (2 m + 2) (2 m + 1) d s m - b (m + 1)`. -/
theorem difference_succ_arg {d : Int} {b : Nat → Int}
    (h : ∀ m, Eq (s m.succ) ((((Int.ofNat (weight m)).mul d).mul (s m)).add (b m.succ).neg))
    (n : Nat) : ∀ m : Nat, Eq (difference c s n m.succ)
      ((((((Int.ofNat (weight m)).mul d).mul (difference c s n m)).add
        (((Int.ofNat (gap m)).mul d).mul (lowered c s n m.succ)).neg).add
        ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
          (loweredTwice c s n m.succ.succ))).add (difference c b n m.succ).neg) :=
  Nat.rec (motive := fun n => ∀ m : Nat, Eq (difference c s n m.succ)
      ((((((Int.ofNat (weight m)).mul d).mul (difference c s n m)).add
        (((Int.ofNat (gap m)).mul d).mul (lowered c s n m.succ)).neg).add
        ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
          (loweredTwice c s n m.succ.succ))).add (difference c b n m.succ).neg))
    (fun m => (h m).trans (prove intRing intRingLaws
      (.cons (Int.ofNat (weight m)) (.cons (Int.ofNat (gap m)) (.cons d (.cons (s m)
        (.cons (b m.succ) (.nil intRing))))))
      (((e0.mul e2).mul e3).add e4.neg)
      (((((e0.mul e2).mul e3).add ((e1.mul e2).mul .zero).neg).add
        ((four.mul e2).mul .zero)).add e4.neg) rfl))
    (fun n ih m =>
      let eight := four.mul Expr.two
      let w' := e0.add e1
      let g' := e1.add eight
      have next := Eq.subst (motive := fun t : Int => Eq (difference c s n m.succ.succ)
          ((((((Int.ofNat (weight m.succ)).mul d).mul (difference c s n m.succ)).add
            ((t.mul d).mul (lowered c s n m.succ.succ)).neg).add
            ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
              (loweredTwice c s n m.succ.succ.succ))).add (difference c b n m.succ.succ).neg))
        (gap_succ m) (ih m.succ)
      have next' := Eq.subst (motive := fun t : Int => Eq (difference c s n m.succ.succ)
          ((((((t.mul d).mul (difference c s n m.succ)).add
            ((((Int.ofNat (gap m)).add
              (((Int.one.add Int.one).add (Int.one.add Int.one)).mul (Int.one.add Int.one))).mul
                d).mul (lowered c s n m.succ.succ)).neg).add
            ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
              (loweredTwice c s n m.succ.succ.succ))).add (difference c b n m.succ.succ).neg)))
        (weight_succ m) next
      proveOf₄ intRingLaws (.cons (Int.ofNat (weight m)) (.cons (Int.ofNat (gap m)) (.cons d
          (.cons c (.cons (Int.ofNat n) (.cons (difference c s n m) (.cons (difference c s n m.succ)
          (.cons (difference c s n m.succ.succ) (.cons (lowered c s n m.succ)
          (.cons (lowered c s n m.succ.succ) (.cons (loweredTwice c s n m.succ.succ)
          (.cons (loweredTwice c s n m.succ.succ.succ) (.cons (difference c b n m.succ)
          (.cons (difference c b n m.succ.succ) (.nil intRing)))))))))))))))
        ((e3.mul e6).add e7.neg)
        (((((e0.mul e2).mul ((e3.mul e5).add e6.neg)).add
            ((e1.mul e2).mul ((e4.add .one).mul e6)).neg).add
            ((four.mul e2).mul ((e4.add .one).mul e9))).add
          ((e3.mul e12).add e13.neg).neg)
        e3 e6 ((((((e0.mul e2).mul e5).add ((e1.mul e2).mul e8).neg).add
            ((four.mul e2).mul e10)).add e12.neg))
        (.neg .one) e7 (((((w'.mul e2).mul e6).add ((g'.mul e2).mul e9).neg).add
            ((four.mul e2).mul e11)).add e13.neg)
        ((e1.mul e2).neg) ((e3.mul e8).add e9.neg) (e4.mul e6)
        (four.mul e2) (((e3.mul e10).add e11.neg).add e9) (e4.mul e9)
        (ih m) next' (lowered_shift n m.succ) (loweredTwice_shift n m.succ.succ) rfl) n

/-- If `b (m + 1) = c b m` the differences of `b` of positive order vanish. -/
theorem difference_geometric {b : Nat → Int} (h : ∀ m : Nat, Eq (b m.succ) (c.mul (b m)))
    (n : Nat) : ∀ m : Nat, Eq (difference c b n.succ m) Int.zero :=
  Nat.rec (motive := fun n => ∀ m : Nat, Eq (difference c b n.succ m) Int.zero)
    (fun m => proveOf intRingLaws (.cons c (.cons (b m) (.cons (b m.succ) (.nil intRing))))
      ((e0.mul e1).add e2.neg) .zero (.neg .one) e2 (e0.mul e1) (h m) rfl)
    (fun n ih m => proveOf₂ intRingLaws (.cons c (.cons (difference c b n.succ m)
        (.cons (difference c b n.succ m.succ) (.nil intRing))))
      ((e0.mul e1).add e2.neg) .zero e0 e1 .zero (.neg .one) e2 .zero (ih m) (ih m.succ) rfl) n

/-! ### The scaled errors -/

/-- The integer `q d ^ m (2 m)! (p / q - Σ_{k ≤ m} (c / d) ^ k / (2 k)!)`. -/
def scaledError (c d p q : Int) (m : Nat) : Int :=
  Nat.rec (motive := fun _ => Int) (p.add q.neg)
    (fun m s => (((Int.ofNat (weight m)).mul d).mul s).add
      ((intRing.powNat c m.succ).mul q).neg) m

/-- The differences of the scaled errors at `0`. -/
theorem difference_scaledError_zero (c d p q : Int) (n : Nat) :
    Eq (difference c (scaledError c d p q) n Nat.zero)
      ((((p.mul (intRing.powNat c n)).add
        (((Int.one.add Int.one).mul d).mul
          (lowered c (scaledError c d p q) n Nat.zero)).neg).add
        ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
          (loweredTwice c (scaledError c d p q) n Nat.one))).add
        (difference c (fun m => (intRing.powNat c m).mul q) n Nat.zero).neg) :=
  let s := scaledError c d p q
  let b : Nat → Int := fun m => (intRing.powNat c m).mul q
  Nat.rec (motive := fun n => Eq (difference c s n Nat.zero)
      ((((p.mul (intRing.powNat c n)).add
        (((Int.one.add Int.one).mul d).mul (lowered c s n Nat.zero)).neg).add
        ((((Int.one.add Int.one).add (Int.one.add Int.one)).mul d).mul
          (loweredTwice c s n Nat.one))).add (difference c b n Nat.zero).neg))
    (prove intRing intRingLaws (.cons p (.cons q (.cons d (.nil intRing)))) (e0.add e1.neg)
      ((((e0.mul .one).add ((Expr.two.mul e2).mul .zero).neg).add ((four.mul e2).mul .zero)).add
        (Expr.one.mul e1).neg) rfl)
    (fun n ih =>
      let eight := four.mul Expr.two
      proveOf₄ intRingLaws (.cons d (.cons c (.cons (Int.ofNat n) (.cons (difference c s n Nat.zero)
          (.cons (difference c s n Nat.one) (.cons (lowered c s n Nat.zero)
          (.cons (lowered c s n Nat.one) (.cons (loweredTwice c s n Nat.one)
          (.cons (loweredTwice c s n Nat.one.succ) (.cons (difference c b n Nat.zero)
          (.cons (difference c b n Nat.one) (.cons (p.mul (intRing.powNat c n))
          (.cons p (.cons (intRing.powNat c n) (.nil intRing)))))))))))))))
        ((e1.mul e3).add e4.neg)
        ((((e12.mul (e1.mul e13)).add ((Expr.two.mul e0).mul ((e2.add .one).mul e3)).neg).add
          ((four.mul e0).mul ((e2.add .one).mul e6))).add ((e1.mul e9).add e10.neg).neg)
        e1 e3 ((((e12.mul e13).add ((Expr.two.mul e0).mul e5).neg).add
          ((four.mul e0).mul e7)).add e9.neg)
        (.neg .one) e4 ((((Expr.two.mul e0).mul e3).add
          (((eight.add Expr.two).mul e0).mul e6).neg).add ((four.mul e0).mul e8) |>.add e10.neg)
        ((Expr.two.mul e0).neg) ((e1.mul e5).add e6.neg) (e2.mul e3)
        (four.mul e0) (((e1.mul e7).add e8.neg).add e6) (e2.mul e6)
        ih (difference_succ_arg (c := c) (s := s) (b := b) (d := d) (fun _ => rfl) n Nat.zero)
        (lowered_shift n Nat.zero) (loweredTwice_shift n Nat.one) rfl) n

/-! ### The differences modulo their order -/

/-- The number `z` is `(2 m)! p (X + n A) + n! B` for some integers `A` and `B`. -/
def Fits (p : Int) (n m : Nat) (X z : Int) : Prop :=
  Exists fun A : Int => Exists fun B : Int => Eq z
    ((((Int.ofNat (evenFactorial m)).mul p).mul (X.add ((Int.ofNat n).mul A))).add
      ((Int.ofNat (factorial n)).mul B))

variable {p : Int} {n m : Nat} {X z : Int}

private theorem Fits.add (h : Fits p n m X z) {y : Int} (g : Fits p n m Int.zero y) (k : Int) :
    Fits p n m X (z.add (k.mul y)) :=
  h.elim fun A hA => hA.elim fun B hB => g.elim fun A' hA' => hA'.elim fun B' hB' =>
    Exists.intro (A.add (k.mul A')) (Exists.intro (B.add (k.mul B')) (proveOf₂ intRingLaws
      (.cons (Int.ofNat (evenFactorial m)) (.cons p (.cons X (.cons (Int.ofNat n)
        (.cons (Int.ofNat (factorial n)) (.cons A (.cons B (.cons A' (.cons B'
        (.cons z (.cons y (.cons k (.nil intRing)))))))))))))
      (e9.add (e11.mul e10))
      (((e0.mul e1).mul (e2.add (e3.mul (e5.add (e11.mul e7))))).add
        (e4.mul (e6.add (e11.mul e8))))
      .one e9 (((e0.mul e1).mul (e2.add (e3.mul e5))).add (e4.mul e6))
      e11 e10 (((e0.mul e1).mul (Expr.zero.add (e3.mul e7))).add (e4.mul e8)) hB hB' rfl))

private theorem Fits.raise (h : Fits p n m X z) (d : Int) :
    Fits p n m.succ (d.mul X) (((Int.ofNat (weight m)).mul d).mul z) :=
  h.elim fun A hA => hA.elim fun B hB =>
    Exists.intro (d.mul A) (Exists.intro (((Int.ofNat (weight m)).mul d).mul B)
      (proveOf₂ intRingLaws
      (.cons (Int.ofNat (evenFactorial m)) (.cons p (.cons X (.cons (Int.ofNat n)
        (.cons (Int.ofNat (factorial n)) (.cons A (.cons B (.cons (Int.ofNat (weight m))
        (.cons d (.cons z (.cons (Int.ofNat (evenFactorial m.succ)) (.nil intRing))))))))))))
      ((e7.mul e8).mul e9)
      (((e10.mul e1).mul ((e8.mul e2).add (e3.mul (e8.mul e5)))).add (e4.mul ((e7.mul e8).mul e6)))
      (e7.mul e8) e9 (((e0.mul e1).mul (e2.add (e3.mul e5))).add (e4.mul e6))
      ((e1.mul ((e8.mul e2).add (e3.mul (e8.mul e5)))).neg) e10 (e7.mul e0) hB
      (congrArg Int.ofNat (evenFactorial_succ m)) rfl))

private theorem Fits.lower (h : Fits p n m.succ Int.zero z) : Fits p n m Int.zero z :=
  h.elim fun A hA => hA.elim fun B hB =>
    Exists.intro ((Int.ofNat (weight m)).mul A) (Exists.intro B (proveOf₂ intRingLaws
      (.cons (Int.ofNat (evenFactorial m)) (.cons p (.cons (Int.ofNat n)
        (.cons (Int.ofNat (factorial n)) (.cons A (.cons B (.cons (Int.ofNat (weight m))
        (.cons z (.cons (Int.ofNat (evenFactorial m.succ)) (.nil intRing))))))))))
      e7 (((e0.mul e1).mul (Expr.zero.add (e2.mul (e6.mul e4)))).add (e3.mul e5))
      .one e7 (((e8.mul e1).mul (Expr.zero.add (e2.mul e4))).add (e3.mul e5))
      (e1.mul (e2.mul e4)) e8 (e6.mul e0) hB (congrArg Int.ofNat (evenFactorial_succ m)) rfl))

private theorem Fits.scale (h : Fits p n m X z) :
    Fits p n.succ m Int.zero ((Int.ofNat n.succ).mul z) :=
  h.elim fun A hA => hA.elim fun B hB =>
    Exists.intro (X.add ((Int.ofNat n).mul A)) (Exists.intro B (proveOf₂ intRingLaws
      (.cons (Int.ofNat (evenFactorial m)) (.cons p (.cons X (.cons (Int.ofNat n)
        (.cons (Int.ofNat (factorial n)) (.cons A (.cons B (.cons (Int.ofNat n.succ)
        (.cons z (.cons (Int.ofNat (factorial n.succ)) (.nil intRing)))))))))))
      (e7.mul e8)
      (((e0.mul e1).mul (Expr.zero.add (e7.mul (e2.add (e3.mul e5))))).add (e9.mul e6))
      e7 e8 (((e0.mul e1).mul (e2.add (e3.mul e5))).add (e4.mul e6))
      e6.neg e9 (e7.mul e4) hB (congrArg Int.ofNat (factorial_succ n)) rfl))

/-- The difference of order `n` at `m` of the scaled errors is
`(2 m)! p (d ^ m c ^ n + n A) + n! B` for some integers `A` and `B`. -/
theorem fits_difference (c d p q : Int) (n : Nat) :
    ∀ m : Nat, Fits p n m ((intRing.powNat d m).mul (intRing.powNat c n))
      (difference c (scaledError c d p q) n m) :=
  let s := scaledError c d p q
  let F (n : Nat) : Prop := ∀ m : Nat, Fits p n m ((intRing.powNat d m).mul (intRing.powNat c n))
    (difference c s n m)
  let G (n : Nat) : Prop := ∀ m : Nat, Fits p n m Int.zero (lowered c s n m)
  have start : And (F Nat.zero) (G Nat.zero) := And.intro
    (fun m =>
      let E := Int.ofNat (evenFactorial m)
      let X := (intRing.powNat d m).mul (intRing.powNat c Nat.zero)
      Exists.intro Int.zero (Exists.intro ((s m).add ((E.mul p).mul X).neg)
        (prove intRing intRingLaws (.cons E (.cons p (.cons X (.cons (s m) (.nil intRing))))) e3
          (((e0.mul e1).mul (e2.add (Expr.zero.mul .zero))).add
            (Expr.one.mul (e3.add ((e0.mul e1).mul e2).neg))) rfl)))
    (fun m => Exists.intro Int.zero (Exists.intro Int.zero
      (prove intRing intRingLaws (.cons (Int.ofNat (evenFactorial m)) (.cons p (.nil intRing)))
        .zero (((e0.mul e1).mul (Expr.zero.add (Expr.zero.mul .zero))).add (Expr.one.mul .zero))
        rfl)))
  have step (n : Nat) (ih : And (F n) (G n)) : And (F n.succ) (G n.succ) :=
    have low (m : Nat) : Fits p n.succ m Int.zero (lowered c s n.succ m) := (ih.left m).scale
    have twice (m : Nat) : Fits p n.succ m Int.zero (loweredTwice c s n.succ m) :=
      (ih.right m).scale
    have vanish (m : Nat) : Eq (difference c (fun m => (intRing.powNat c m).mul q) n.succ m)
        Int.zero :=
      difference_geometric (fun m => Int.mul_assoc c (intRing.powNat c m) q) n m
    have base : Fits p n.succ Nat.zero
        ((intRing.powNat d Nat.zero).mul (intRing.powNat c n.succ))
        (p.mul (intRing.powNat c n.succ)) :=
      Exists.intro Int.zero (Exists.intro Int.zero
        (prove intRing intRingLaws (.cons p (.cons (intRing.powNat c n.succ)
            (.cons (Int.ofNat n.succ) (.cons (Int.ofNat (factorial n.succ)) (.nil intRing)))))
          (e0.mul e1) (((Expr.one.mul e0).mul ((Expr.one.mul e1).add (e2.mul .zero))).add
            (e3.mul .zero)) rfl))
    And.intro (Nat.rec (motive := fun m => Fits p n.succ m
        ((intRing.powNat d m).mul (intRing.powNat c n.succ)) (difference c s n.succ m))
      (Eq.subst (motive := fun t : Int => Fits p n.succ Nat.zero
          ((intRing.powNat d Nat.zero).mul (intRing.powNat c n.succ)) t)
        (proveOf₂ intRingLaws (.cons d (.cons (p.mul (intRing.powNat c n.succ))
            (.cons (lowered c s n.succ Nat.zero) (.cons (loweredTwice c s n.succ Nat.one)
            (.cons (difference c s n.succ Nat.zero)
            (.cons (difference c (fun m => (intRing.powNat c m).mul q) n.succ Nat.zero)
              (.nil intRing)))))))
          ((e1.add (((Expr.two.mul e0).neg).mul e2)).add ((four.mul e0).mul e3)) e4
          (.neg .one) e4 (((e1.add ((Expr.two.mul e0).mul e2).neg).add
            ((four.mul e0).mul e3)).add e5.neg) .one e5 .zero
          (difference_scaledError_zero c d p q n.succ) (vanish Nat.zero) rfl)
        ((base.add (low Nat.zero) ((Int.one.add Int.one).mul d).neg).add (twice Nat.one).lower
          (((Int.one.add Int.one).add (Int.one.add Int.one)).mul d)))
      (fun m ih' =>
        Eq.subst (motive := fun t : Int => Fits p n.succ m.succ t (difference c s n.succ m.succ))
          (Int.mul_assoc d (intRing.powNat d m) (intRing.powNat c n.succ)).symm
          (Eq.subst (motive := fun t : Int => Fits p n.succ m.succ
              (d.mul ((intRing.powNat d m).mul (intRing.powNat c n.succ))) t)
            (proveOf₂ intRingLaws (.cons d (.cons (Int.ofNat (weight m))
                (.cons (Int.ofNat (gap m)) (.cons (difference c s n.succ m)
                (.cons (lowered c s n.succ m.succ) (.cons (loweredTwice c s n.succ m.succ.succ)
                (.cons (difference c s n.succ m.succ)
                (.cons (difference c (fun m => (intRing.powNat c m).mul q) n.succ m.succ)
                  (.nil intRing)))))))))
              ((((e1.mul e0).mul e3).add (((e2.mul e0).neg).mul e4)).add ((four.mul e0).mul e5))
              e6 (.neg .one) e6
              ((((((e1.mul e0).mul e3).add ((e2.mul e0).mul e4).neg).add
                ((four.mul e0).mul e5))).add e7.neg) .one e7 .zero
              (difference_succ_arg (c := c) (s := s) (d := d)
                (b := fun m => (intRing.powNat c m).mul q) (fun _ => rfl) n.succ m)
              (vanish m.succ) rfl)
            (((ih'.raise d).add (low m.succ) ((Int.ofNat (gap m)).mul d).neg).add
              (twice m.succ.succ).lower
              (((Int.one.add Int.one).add (Int.one.add Int.one)).mul d))))) low
  fun m => (Nat.rec (motive := fun n => And (F n) (G n)) start step n).left m

end Omega.LinearForms
