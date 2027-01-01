/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Sweep
public import OmegaMath.Data.FiniteRatio.CeilLog
public import OmegaMath.Data.FiniteRatio.Reduce

/-!
Omega original.

The isolating intervals of a polynomial `q` with rational coefficients for which `u q + v q' = 1` is
given. The interval between the two Cauchy bounds is halved until on each part the interval value
of `q` or that of its derivative avoids zero. This happens at the latest after a number of halvings
computed from the coefficients. The sweep through the endpoints gives the list.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered AvoidsZero)

/-- The first value when `I` lies strictly on one side of zero, and the second otherwise. -/
def ifAvoids {A : Type u} (I : RatioInterval) (a b : A) : A :=
  ifPos I.lower a (ifPos I.upper.neg a b)

/-- A property of the chosen value may be checked on both values. For the first one the ordered
interval may be assumed to avoid zero. -/
theorem ifAvoids_elim {A : Type u} {I : RatioInterval} (o : Ordered I) {a b : A} (P : A → Prop)
    (h : AvoidsZero I → P a) (g : P b) : P (ifAvoids I a b) :=
  ifPos_elim _ P (fun l => h (Or.inl (And.intro l (FiniteRatio.lt_of_lt_of_le l o))))
    (fun _ => ifPos_elim _ P
      (fun l =>
        have u := FiniteRatio.neg_of_neg_pos l
        h (Or.inr (And.intro (FiniteRatio.lt_of_le_of_lt o u) u)))
      (fun _ => g))

/-- The left endpoints, in order, of the parts of `[a, a + w]` obtained by halving, followed by the
given later points. A part is halved unless the interval value of `q` or that of its derivative
avoids zero on it, and at most `n` times. Midpoints are kept in lowest terms. -/
def mesh (q : List FiniteRatio) (n : Nat) :
    FiniteRatio → FiniteRatio → List FiniteRatio → List FiniteRatio :=
  Nat.rec (motive := fun _ => FiniteRatio → FiniteRatio → List FiniteRatio → List FiniteRatio)
    (fun a _ rest => List.cons a rest)
    (fun _ finer a w rest =>
      ifAvoids (horner q ⟨a, a.add w⟩) (List.cons a rest)
        (ifAvoids (horner (derivative q) ⟨a, a.add w⟩) (List.cons a rest)
          (finer a w.half (finer (a.add w.half).reduce w.half rest)))) n

/-- The sweep through a list of points that starts at its first point. -/
def sweepAll (f : FiniteRatio → FiniteRatio) (points : List FiniteRatio) : List RatioInterval :=
  List.rec (motive := fun _ => List RatioInterval) List.nil (fun a rest _ => sweep f rest a) points

/-- A number of halvings after which every part is narrow enough: the least `n` for which `2 ^ n` is
at least the width of the whole interval times the fineness. The subdivision stops earlier, as soon
as one of the two interval values avoids zero. -/
def Separation.depth {q : List FiniteRatio} (s : Separation q) : Nat :=
  let B := rootBound q
  FiniteRatio.ceilLog2 ((B.add B).mul (s.fineness B))

/-- The isolating intervals of `q`, in increasing order, computed from `q` and the polynomials `u`
and `v` with `u q + v q' = 1`. -/
def isolate (q : List FiniteRatio) (s : Separation q) : List RatioInterval :=
  let B := rootBound q
  sweepAll (value q) (mesh q s.depth B.neg (B.add B) (List.cons B List.nil))

/-- The list starts at `a`, and its points form a chain. -/
private def Starts (q : List FiniteRatio) (e a : FiniteRatio) (L : List FiniteRatio) : Prop :=
  Exists (fun r => And (Eq L (List.cons a r)) (Chain q e r a))

private theorem starts_leaf {q : List FiniteRatio} {e a b w : FiniteRatio}
    {rest : List FiniteRatio} (hw : Le zero w) (hb : Equivalent (a.add w) b)
    (t : EitherAvoidsZero q ⟨a, a.add w⟩) (h : Chain q e rest b) :
    Starts q e a (List.cons a (List.cons b rest)) :=
  have same : RatioInterval.Same ⟨a, a.add w⟩ ⟨a, b⟩ := And.intro (equivalent_refl a) hb
  have t' : EitherAvoidsZero q ⟨a, b⟩ := t.elim
    (fun g => Or.inl (RatioInterval.avoids_congr (horner_congr q same) g))
    (fun g => Or.inr (RatioInterval.avoids_congr (horner_congr (derivative q) same) g))
  Exists.intro (List.cons b rest) (And.intro rfl (And.intro
    (FiniteRatio.le_congr (rationalRingLaws.add_zero a) hb (FiniteRatio.add_le_add_left hw a))
    (And.intro t'.tame h)))

private theorem half_nonneg {w : FiniteRatio} (h : Le zero w) : Le zero w.half :=
  FiniteRatio.mul_nonneg h (FiniteRatio.half_pos FiniteRatio.zero_lt_one).left

/-- If `w` times the number `R` is at most `2 ^ n`, then `n` halvings of `[a, a + w]` suffice, and
the points form a chain. -/
private theorem starts_mesh {q : List FiniteRatio} (s : Separation q) {B e : FiniteRatio}
    (n : Nat) : ∀ {a w b : FiniteRatio} {rest : List FiniteRatio}, Le zero w →
      Le ((w.mul (s.fineness B)).mul (dyadic n)) one → Le B.neg a → Le (a.add w) B →
      Equivalent (a.add w) b → Chain q e rest b →
      Starts q e a (mesh q n a w (List.cons b rest)) :=
  have grow : ∀ {a w : FiniteRatio}, Le zero w → Le a (a.add w) := fun {a _} hw =>
    FiniteRatio.le_congr (rationalRingLaws.add_zero a) (equivalent_refl _)
      (FiniteRatio.add_le_add_left hw a)
  Nat.rec (motive := fun n => ∀ {a w b : FiniteRatio} {rest : List FiniteRatio}, Le zero w →
      Le ((w.mul (s.fineness B)).mul (dyadic n)) one → Le B.neg a → Le (a.add w) B →
      Equivalent (a.add w) b → Chain q e rest b →
      Starts q e a (mesh q n a w (List.cons b rest)))
    (fun {a w _ _} hw small la ub hb h =>
      starts_leaf hw hb
        (s.avoids_of_narrow (J := ⟨a, a.add w⟩) (grow hw) (And.intro la ub)
          (FiniteRatio.le_congr
            (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) FiniteRatio.dyadic_zero)
              (equivalent_trans (rationalRingLaws.mul_one _) (FiniteRatio.mul_congr
                (equivalent_symm (FiniteRatio.add_sub_cancel_left a w)) (equivalent_refl _))))
            (equivalent_refl one) small)) h)
    (fun n ih {a w _ _} hw small la ub hb h =>
      let t := w.half
      let m := (a.add t).reduce
      have middle : Equivalent m (a.add t) := FiniteRatio.reduce_equivalent (a.add t)
      have ht : Le zero t := half_nonneg hw
      have whole : Equivalent (t.add t) w := FiniteRatio.half_add_half w
      have joined : Equivalent (m.add t) (a.add w) :=
        equivalent_trans (FiniteRatio.add_congr middle (equivalent_refl t))
          (equivalent_trans (rationalRingLaws.add_assoc a t t)
            (FiniteRatio.add_congr (equivalent_refl a) whole))
      have small' : Le ((t.mul (s.fineness B)).mul (dyadic n)) one := FiniteRatio.le_congr
        (equivalent_trans (FiniteRatio.mul_congr (FiniteRatio.mul_congr (equivalent_symm whole)
            (equivalent_refl _)) (equivalent_refl _))
          (equivalent_trans
            (prove rationalRing rationalRingLaws
              (.cons t (.cons (s.fineness B) (.cons (dyadic n.succ) (Variables.nil rationalRing))))
              (.mul (.mul (.add e0 e0) e1) e2) (.mul (.mul e0 e1) (.add e2 e2)) rfl)
            (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.dyadic_add_self n))))
        (equivalent_refl one) small
      have before : Le a m :=
        FiniteRatio.le_trans (grow ht) (FiniteRatio.ge_of_equivalent middle)
      have after : Le (m.add t) B :=
        FiniteRatio.le_trans (FiniteRatio.le_of_equivalent joined) ub
      ifAvoids_elim (ordered_horner q _) (Starts q e a)
        (fun g => starts_leaf hw hb (Or.inl g) h)
        (ifAvoids_elim (ordered_horner (derivative q) _) (Starts q e a)
          (fun g => starts_leaf hw hb (Or.inr g) h)
          ((ih ht small' (FiniteRatio.le_trans la before) after (equivalent_trans joined hb)
              h).elim (fun _ hr =>
            Eq.subst (motive := fun L => Starts q e a (mesh q n a t L)) hr.left.symm
              (ih ht small' la (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent middle)
                  (FiniteRatio.le_trans (grow ht) after)) (equivalent_symm middle)
                hr.right))))) n

/-- The computed list isolates the zeros of `q` between the two Cauchy bounds. -/
theorem isolates_isolate (q : List FiniteRatio) (s : Separation q) :
    Isolates q (rootBound q).neg (rootBound q) (isolate q s) :=
  let B := rootBound q
  let R := s.fineness B
  let w := B.add B
  let n := s.depth
  have hB : Le zero B := rootBound_nonneg q
  have big := FiniteRatio.le_of_equivalent (equivalent_symm (FiniteRatio.abs_of_nonneg hB))
  have big' := FiniteRatio.le_trans big
    (FiniteRatio.le_of_equivalent (equivalent_symm (FiniteRatio.abs_neg B)))
  have small : Le ((w.mul R).mul (dyadic n)) one :=
    FiniteRatio.le_trans
      (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.dyadic_pos n).left
        (FiniteRatio.le_twoPow_ceilLog2 (w.mul R)))
      (FiniteRatio.le_of_equivalent (Eq.subst
        (motive := fun m => Equivalent ((twoPow n).mul (dyadic m)) one) (Nat.zero_add n)
        (FiniteRatio.twoPow_mul_dyadic n Nat.zero)))
  have reach : Equivalent (B.neg.add w) B :=
    prove rationalRing rationalRingLaws (.cons B (Variables.nil rationalRing))
      (.add (.neg e0) (.add e0 e0)) e0 rfl
  have points : Starts q B B.neg (mesh q n B.neg w (List.cons B List.nil)) :=
    starts_mesh s n (add_nonneg hB hB) small (FiniteRatio.le_refl _)
      (FiniteRatio.le_of_equivalent reach) reach
      (And.intro (equivalent_refl B) (value_ne_zero_of_rootBound_le s.ne_zero big))
  points.elim (fun r hr =>
    Eq.subst (motive := fun L => Isolates q B.neg B (sweepAll (value q) L)) hr.left.symm
      (isolates_sweep r (value_ne_zero_of_rootBound_le s.ne_zero big') hr.right))

end Omega.RatioPolynomial
