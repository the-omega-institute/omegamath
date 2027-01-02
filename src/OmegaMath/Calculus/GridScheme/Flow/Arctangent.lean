/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.Flow.Tangent
public import OmegaMath.Calculus.GridScheme.Flow.Monotone
public import OmegaMath.Calculus.GridScheme.WholePart

/-!
Omega original.

A rational arctangent. On a mesh with the step `δ` the function adds the tangents between
neighbouring mesh points, and inside a cell it continues with the tangent from the last mesh point.
It is increasing with a slope of at most one. For `z = (y - x) / (1 + x y)` its increment from `x`
to `y` lies between `z - z³ / 3` and `z + δ³ / 4`.

This is a bound for one increment, not for the distance from the arctangent. The excesses of the
cells add up, so that for fixed `x` the value at `x` is exact only up to the order `δ²`:
`rationalArctan_refine` bounds its change under every refinement of the mesh.

Remark without proof: no function with rational values has increments between `z - z³ / 3` and `z`
for all `x ≤ y` with `1 + x y > 0`, because its increment from `0` to `1` would be `π / 4`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one ofNat)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

variable {δ η x y z p q p' q' x' y' : FiniteRatio}

/-! ### Rules for increments -/

/-- The tangent between two slopes depends only on their values. -/
theorem tangentBetween_congr (hx : Equivalent x x') (hy : Equivalent y y') :
    Equivalent (tangentBetween x y) (tangentBetween x' y') :=
  mul_congr (rationalRingLaws.sub_congr hy hx)
    (FiniteRatio.inv_congr (add_congr (equivalent_refl one) (mul_congr hx hy)))

/-- The lower bound `z - z³ / 3` depends only on the value of `z`. -/
theorem arctanBelow_congr {z w : FiniteRatio} (h : Equivalent z w) :
    Equivalent (arctanBelow z) (arctanBelow w) :=
  rationalRingLaws.sub_congr h
    (mul_congr (mul_congr (mul_congr h h) h) (equivalent_refl oneThird))

/-- The bounds of an increment depend only on the values. -/
theorem ArctanIncrement.congr (h : ArctanIncrement η x p y q) (hx : Equivalent x x')
    (hp : Equivalent p p') (hy : Equivalent y y') (hq : Equivalent q q') :
    ArctanIncrement η x' p' y' q' :=
  have e := rationalRingLaws.sub_congr hq hp
  have t := tangentBetween_congr hx hy
  And.intro (And.intro (le_congr (equivalent_refl zero) e h.left.left)
      (le_congr e (rationalRingLaws.sub_congr hy hx) h.left.right))
    (fun g =>
      have b := h.right (FiniteRatio.lt_congr (equivalent_refl zero)
        (add_congr (equivalent_refl one) (mul_congr (equivalent_symm hx) (equivalent_symm hy))) g)
      And.intro (le_congr (arctanBelow_congr t) e b.left)
        (le_congr e (add_congr t (equivalent_refl η)) b.right))

/-- The bounds of an increment hold for the odd reflection of a function. -/
theorem ArctanIncrement.reflect (h : ArctanIncrement η x p y q) :
    ArctanIncrement η y.neg q.neg x.neg p.neg :=
  have e : Equivalent (q.sub p) (p.neg.sub q.neg) := prove rationalRing rationalRingLaws (.cons q
      (.cons p (Variables.nil rationalRing))) (.sub e0 e1) (.sub (.neg e1) (.neg e0)) rfl
  have t : Equivalent (tangentBetween x y) (tangentBetween y.neg x.neg) :=
    mul_congr (prove rationalRing rationalRingLaws (.cons y (.cons x (Variables.nil rationalRing)))
        (.sub e0 e1) (.sub (.neg e1) (.neg e0)) rfl) (FiniteRatio.inv_congr (prove rationalRing
        rationalRingLaws (.cons x (.cons y (Variables.nil rationalRing))) (.add .one (.mul e0 e1))
        (.add .one (.mul (.neg e1) (.neg e0))) rfl))
  And.intro (And.intro (le_congr (equivalent_refl zero) e h.left.left)
      (le_congr e (prove rationalRing rationalRingLaws (.cons y (.cons x (Variables.nil
          rationalRing))) (.sub e0 e1) (.sub (.neg e1) (.neg e0)) rfl) h.left.right))
    (fun g =>
      have b := h.right (FiniteRatio.lt_congr (equivalent_refl zero)
        (prove rationalRing rationalRingLaws (.cons y (.cons x (Variables.nil rationalRing)))
            (.add .one (.mul (.neg e0) (.neg e1))) (.add .one (.mul e1 e0)) rfl) g)
      And.intro (le_congr (arctanBelow_congr t) e b.left)
        (le_congr e (add_congr t (equivalent_refl η)) b.right))

/-- The increment zero over an interval of length zero. -/
theorem ArctanIncrement.same (hη : Le zero η) (x p : FiniteRatio) : ArctanIncrement η x p x p :=
  have e : Equivalent (p.sub p) zero := FiniteRatio.sub_self p
  have t : Equivalent (tangentBetween x x) zero :=
    equivalent_trans (mul_congr (FiniteRatio.sub_self x) (equivalent_refl _))
      (FiniteRatio.zero_mul _)
  And.intro (And.intro (ge_of_equivalent e)
      (le_of_equivalent (equivalent_trans e (equivalent_symm (FiniteRatio.sub_self x)))))
    (fun _ => And.intro
      (le_of_equivalent (equivalent_trans (arctanBelow_congr t)
        (equivalent_trans (prove rationalRing rationalRingLaws (.cons oneThird (Variables.nil
            rationalRing)) (.sub .zero (.mul (.mul (.mul .zero .zero) .zero) e0)) .zero rfl)
            (equivalent_symm e))))
      (le_trans (le_of_equivalent e) (le_trans hη (le_trans
        (ge_of_equivalent (rationalRingLaws.zero_add η))
        (add_le_add (ge_of_equivalent t) (le_refl η))))))

/-- **The increment inside a cell.** For `0 ≤ a ≤ x ≤ y ≤ a + δ` the function with the values
`c + (s - a) / (1 + a s)` has an increment from `x` to `y` within every `η` with `δ³ ≤ 4 η`. -/
theorem ArctanIncrement.cell {a c : FiniteRatio} (ha : Le zero a) (l₁ : Le a x) (l₂ : Le x y)
    (l₃ : Le y (a.add δ)) (hη : Le ((δ.mul δ).mul δ) ((((one.add one).add one).add one).mul η)) :
    ArctanIncrement η x (c.add (tangentBetween a x)) y (c.add (tangentBetween a y)) :=
  let Z := tangentBetween a x
  let W := tangentBetween a y
  let w := tangentBetween x y
  have hx : Le zero x := le_trans ha l₁
  have hy : Le zero y := le_trans hx l₂
  have positive {s : FiniteRatio} (hs : Le zero s) : Lt zero (one.add s) :=
    FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (le_of_certificate hs (prove rationalRing
        rationalRingLaws (.cons s (Variables.nil rationalRing)) (.add .one e0) (.add (.add .one e0)
        .zero) rfl))
  have hax := positive (mul_nonneg ha hx)
  have hay := positive (mul_nonneg ha hy)
  have hxy := positive (mul_nonneg hx hy)
  have hZ : Le zero Z := tangentBetween_nonneg hax l₁
  have hW : Le zero W := tangentBetween_nonneg hay (le_trans l₁ l₂)
  have hw : Le zero w := tangentBetween_nonneg hxy l₂
  have sum : Equivalent (Z.add w) (W.mul (one.sub (Z.mul w))) := tangentBetween_add hax hxy hay
  have shortZ : Le Z (x.sub a) := le_of_certificate (add_le_add (le_of_equivalent
      (tangentBetween_mul hax)) (mul_nonneg hZ (mul_nonneg ha hx))) (prove rationalRing
      rationalRingLaws (.cons Z (.cons x (.cons a (Variables.nil rationalRing)))) (.add e0
      (.add (.sub e1 e2) (.mul e0 (.mul e2 e1)))) (.add (.sub e1 e2) (.add (.mul e0 (.add .one
      (.mul e2 e1))) .zero)) rfl)
  have shortW : Le W (y.sub a) := le_of_certificate (add_le_add (le_of_equivalent
      (tangentBetween_mul hay)) (mul_nonneg hW (mul_nonneg ha hy))) (prove rationalRing
      rationalRingLaws (.cons W (.cons y (.cons a (Variables.nil rationalRing)))) (.add e0
      (.add (.sub e1 e2) (.mul e0 (.mul e2 e1)))) (.add (.sub e1 e2) (.add (.mul e0 (.add .one
      (.mul e2 e1))) .zero)) rfl)
  have product : Le (W.mul Z) (x.mul y) := le_trans
    (FiniteRatio.mul_le_mul (le_trans shortW (le_of_certificate ha (prove rationalRing
        rationalRingLaws (.cons y (.cons a (Variables.nil rationalRing))) (.add (.sub e0 e1) e1)
        (.add e0 .zero) rfl)))
      (le_trans shortZ (le_of_certificate ha (prove rationalRing rationalRingLaws (.cons x (.cons a
          (Variables.nil rationalRing))) (.add (.sub e0 e1) e1) (.add e0 .zero) rfl))) hZ hy)
    (le_of_equivalent (prove rationalRing rationalRingLaws (.cons y (.cons x (Variables.nil
        rationalRing))) (.mul e0 e1) (.mul e1 e0) rfl))
  have extra : Le zero (w.mul (W.mul Z)) := mul_nonneg hw (mul_nonneg hW hZ)
  have inside : Le W δ := le_trans shortW (le_of_certificate l₃ (prove rationalRing rationalRingLaws
      (.cons y (.cons a (.cons δ (Variables.nil rationalRing)))) (.add (.sub e0 e1) (.add e1 e2))
      (.add e2 e0) rfl))
  have hδ : Le zero δ := le_trans hW inside
  have total : Le (Z.add w) δ := le_trans (tangent_sum_le hZ hw hW sum) inside
  have four : Le ((((one.add one).add one).add one).mul (w.mul (W.mul Z))) ((((one.add one).add
      one).add one).mul η) :=
    le_of_certificate (add_le_add hη (add_le_add (mul_le_mul_of_nonneg_right (mul_nonneg hδ hδ)
        inside) (add_le_add (mul_le_mul_of_nonneg_left hW (FiniteRatio.mul_le_mul total total
        (add_nonneg hZ hw) hδ)) (mul_nonneg hW (square_nonneg (Z.sub w)))))) (prove rationalRing
        rationalRingLaws (.cons w (.cons W (.cons Z (.cons η (.cons δ (Variables.nil
        rationalRing)))))) (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul e0 (.mul e1
        e2))) (.add (.mul (.add (.add (.add .one .one) .one) .one) e3) (.add (.mul e4 (.mul e4 e4))
        (.add (.mul e1 (.mul e4 e4)) (.mul e1 (.mul (.sub e2 e0) (.sub e2 e0)))))))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) e3) (.add (.mul (.mul e4 e4) e4)
        (.add (.mul e1 (.mul e4 e4)) (.add (.mul e1 (.mul (.add e2 e0) (.add e2 e0))) .zero)))) rfl)
  And.intro
    (And.intro (le_of_certificate (add_le_add hw (add_le_add extra (le_of_equivalent sum))) (prove
        rationalRing rationalRingLaws (.cons w (.cons W (.cons Z (.cons c (Variables.nil
        rationalRing))))) (.add .zero (.add e0 (.add (.mul e0 (.mul e1 e2)) (.mul e1 (.sub .one
        (.mul e2 e0)))))) (.add (.sub (.add e3 e1) (.add e3 e2)) (.add .zero (.add .zero (.add e2
        e0)))) rfl))
      (le_of_certificate (add_le_add (ge_of_equivalent sum) (add_le_add (mul_le_mul_of_nonneg_left
          hw product) (le_of_equivalent (tangentBetween_mul hxy)))) (prove rationalRing
          rationalRingLaws (.cons c (.cons W (.cons Z (.cons w (.cons x (.cons y (Variables.nil
          rationalRing))))))) (.add (.sub (.add e0 e1) (.add e0 e2)) (.add (.add e2 e3)
          (.add (.mul e3 (.mul e4 e5)) (.sub e5 e4)))) (.add (.sub e5 e4) (.add (.mul e1 (.sub .one
          (.mul e2 e3))) (.add (.mul e3 (.mul e1 e2)) (.mul e3 (.add .one (.mul e4 e5)))))) rfl)))
    (fun _ => And.intro
      (le_of_certificate (add_le_add (arctanBelow_le hw) (add_le_add extra (le_of_equivalent sum)))
          (prove rationalRing rationalRingLaws (.cons (arctanBelow w) (.cons w (.cons W (.cons Z
          (.cons c (Variables.nil rationalRing)))))) (.add e0 (.add e1 (.add (.mul e1 (.mul e2 e3))
          (.mul e2 (.sub .one (.mul e3 e1)))))) (.add (.sub (.add e4 e2) (.add e4 e3)) (.add e0
          (.add .zero (.add e3 e1)))) rfl))
      (le_of_certificate (add_le_add (ge_of_equivalent sum) (FiniteRatio.le_of_mul_le_mul_left
          (ofNat_succ_pos Nat.one.succ.succ) (le_trans (le_of_equivalent (mul_congr Omega.rfl
          (equivalent_refl _))) (le_trans four (le_of_equivalent (mul_congr Omega.rfl
          (equivalent_refl _))))))) (prove rationalRing rationalRingLaws (.cons c (.cons W (.cons Z
          (.cons w (.cons η (Variables.nil rationalRing)))))) (.add (.sub (.add e0 e1) (.add e0 e2))
          (.add (.add e2 e3) e4)) (.add (.add e3 e4) (.add (.mul e1 (.sub .one (.mul e2 e3)))
          (.mul e3 (.mul e1 e2)))) rfl)))

/-! ### The function on the mesh -/

/-- The function at the mesh point `n δ`: the sum of the tangents between neighbouring points. -/
def arctanTable (δ : FiniteRatio) (n : Nat) : FiniteRatio :=
  sum (fun i => tangentBetween ((ofNat i).mul δ) ((ofNat i.succ).mul δ)) n

/-- The function at `x ≥ 0`: the value at the last mesh point `n δ ≤ x` plus the tangent between
`n δ` and `x`. -/
def arctanPositive (δ x : FiniteRatio) : FiniteRatio :=
  let n := wholePart (x.mul δ.inv)
  ((arctanTable δ n).add (tangentBetween ((ofNat n).mul δ) x))

/-- **A rational arctangent with the mesh `δ`**, the odd continuation of `arctanPositive`. -/
def rationalArctan (δ x : FiniteRatio) : FiniteRatio :=
  Int.rec (motive := fun _ => FiniteRatio) (fun _ => arctanPositive δ x)
    (fun _ => (arctanPositive δ x.neg).neg) x.num

/-- The value is `arctanPositive` for `x ≥ 0` and its odd reflection for `x < 0`. -/
theorem rationalArctan_cases (δ x : FiniteRatio) :
    Or (And (Le zero x) (Eq (rationalArctan δ x) (arctanPositive δ x)))
      (And (Lt x zero) (Eq (rationalArctan δ x) (arctanPositive δ x.neg).neg)) :=
  Int.rec (motive := fun n => Eq x.num n → Or (And (Le zero x)
      (Eq (Int.rec (motive := fun _ => FiniteRatio) (fun _ => arctanPositive δ x)
        (fun _ => (arctanPositive δ x.neg).neg) n) (arctanPositive δ x)))
      (And (Lt x zero) (Eq (Int.rec (motive := fun _ => FiniteRatio) (fun _ => arctanPositive δ x)
        (fun _ => (arctanPositive δ x.neg).neg) n) (arctanPositive δ x.neg).neg)))
    (fun m e => Or.inl (And.intro (FiniteRatio.zero_le_iff_num_nonneg.mpr
      (Eq.subst (motive := Int.NonNeg) e.symm (Int.NonNeg.mk m))) rfl))
    (fun m e => Or.inr (And.intro (FiniteRatio.lt_iff_not_le.mpr
      (fun g => Int.not_nonneg_negSucc m (Eq.subst (motive := Int.NonNeg) e
        (FiniteRatio.zero_le_iff_num_nonneg.mp g)))) rfl)) x.num rfl

/-- The last mesh point before `x ≥ 0` and the next one. -/
theorem meshCell (hδ : Lt zero δ) (hx : Le zero x) :
    let n := wholePart (x.mul δ.inv)
    And (Le ((ofNat n).mul δ) x) (Le x ((ofNat n.succ).mul δ)) :=
  let q := (x.mul δ.inv)
  have back : Equivalent (q.mul δ) x :=
    FiniteRatio.inv_mul_cancel_right (FiniteRatio.ne_zero_of_pos hδ) x
  have hq : Le zero q := mul_nonneg hx (FiniteRatio.inv_nonneg hδ.left)
  And.intro
    (le_trans (mul_le_mul_of_nonneg_right hδ.left (wholePart_le hq)) (le_of_equivalent back))
    (le_trans (ge_of_equivalent back)
      (mul_le_mul_of_nonneg_right hδ.left (le_wholePart_succ q)))

/-- An increment that ends at a mesh point extends to every later mesh point. -/
theorem ArctanIncrement.mesh (hδ : Le zero δ) {i : Nat}
    (h : ArctanIncrement η x p ((ofNat i).mul δ) (arctanTable δ i)) (l : Le x ((ofNat i).mul δ))
    (d : Nat) : ArctanIncrement η x p ((ofNat (i.add d)).mul δ) (arctanTable δ (i.add d)) :=
  Nat.rec (motive := fun d => ArctanIncrement η x p ((ofNat (i.add d)).mul δ)
      (arctanTable δ (i.add d))) h
    (fun d ih =>
      let n := i.add d
      have grow {a b : Nat} (g : Nat.le a b) : Le ((ofNat a).mul δ) ((ofNat b).mul δ) :=
        mul_le_mul_of_nonneg_right hδ (ofNat_le g)
      have sign (a : Nat) : Le zero ((ofNat a).mul δ) := mul_nonneg (ofNat_nonneg a) hδ
      ih.extend (le_trans l (grow (Nat.le_add_right i d))) (grow (Nat.le_succ n))
        (mul_nonneg (sign n) (sign n.succ))
        (FiniteRatio.add_sub_cancel_left (arctanTable δ n) _)) d

/-- An increment that ends at a mesh point extends to every number in a later cell. -/
theorem ArctanIncrement.point (hδ : Lt zero δ) {i : Nat}
    (h : ArctanIncrement η x p ((ofNat i).mul δ) (arctanTable δ i)) (l : Le x ((ofNat i).mul δ))
    (hy : Le zero y) (hi : Nat.le i (wholePart (y.mul δ.inv))) :
    ArctanIncrement η x p y (arctanPositive δ y) :=
  let n := wholePart (y.mul δ.inv)
  (Nat.le.dest hi).elim (fun d e =>
    have atMesh : ArctanIncrement η x p ((ofNat n).mul δ) (arctanTable δ n) :=
      Eq.subst (motive := fun n => ArctanIncrement η x p ((ofNat n).mul δ) (arctanTable δ n)) e
        (h.mesh hδ.left l d)
    atMesh.extend (le_trans l (mul_le_mul_of_nonneg_right hδ.left (ofNat_le hi)))
      (meshCell hδ hy).left (mul_nonneg (mul_nonneg (ofNat_nonneg n) hδ.left) hy)
      (FiniteRatio.add_sub_cancel_left (arctanTable δ n) _))

/-- An increment that ends at zero with the value zero extends to every `y ≥ 0`. -/
theorem ArctanIncrement.trans_zero (hδ : Lt zero δ) (h : ArctanIncrement η x p zero zero)
    (l : Le x zero) (hy : Le zero y) : ArctanIncrement η x p y (arctanPositive δ y) :=
  (h.congr (equivalent_refl x) (equivalent_refl p) (equivalent_symm (FiniteRatio.zero_mul δ))
    (equivalent_refl zero)).point (i := Nat.zero) hδ
    (le_trans l (ge_of_equivalent (FiniteRatio.zero_mul δ))) hy (Nat.zero_le _)

/-- The increments of `arctanPositive` between nonnegative numbers. -/
theorem arctanPositive_increment (hδ : Lt zero δ) (hη : Le ((δ.mul δ).mul δ) ((((one.add one).add
    one).add one).mul η))
    (hx : Le zero x) (h : Le x y) :
    ArctanIncrement η x (arctanPositive δ x) y (arctanPositive δ y) :=
  let m := wholePart (x.mul δ.inv)
  let n := wholePart (y.mul δ.inv)
  let t := ((ofNat m).mul δ)
  have hH : Le zero δ.inv := FiniteRatio.inv_nonneg hδ.left
  have hmn : Nat.le m n := wholePart_mono (mul_nonneg hx hH) (mul_le_mul_of_nonneg_right hH h)
  have ht : Le zero t := mul_nonneg (ofNat_nonneg m) hδ.left
  have cellx := meshCell hδ hx
  have celly := meshCell hδ (le_trans hx h)
  have next : Le ((ofNat m.succ).mul δ) (t.add δ) :=
    le_of_equivalent (eqv_of_certificate (mul_congr (ofNat_succ m) (equivalent_refl δ)) (prove
        rationalRing rationalRingLaws (.cons (ofNat m.succ) (.cons δ (.cons (ofNat m) (Variables.nil
        rationalRing)))) (.add (.mul e0 e1) (.mul (.add e2 .one) e1)) (.add (.add (.mul e2 e1) e1)
        (.mul e0 e1)) rfl))
  (Nat.lt_or_eq_of_le hmn).elim
    (fun later => (ArctanIncrement.cell ht cellx.left cellx.right next hη).point hδ cellx.right
      (le_trans hx h) later)
    (fun same => Eq.subst (motive := fun n => ArctanIncrement η x (arctanPositive δ x) y
        ((arctanTable δ n).add (tangentBetween ((ofNat n).mul δ) y))) same
      (ArctanIncrement.cell ht cellx.left h (le_trans (Eq.subst
        (motive := fun n => Le y ((ofNat n.succ).mul δ)) same.symm celly.right) next) hη))

/-- A function with the increments of the arctangent within `η`: it is increasing with a slope of at
most one, and for `x ≤ y` with `1 + x y > 0` its increment lies between `z - z³ / 3` and `z + η`,
where `z = (y - x) / (1 + x y)`. The number `η` bounds the excess of one increment over `z`. It does
not bound the distance from the arctangent, which is estimated by `ArctanWithin.compare`. -/
def ArctanWithin (η : FiniteRatio) (A : FiniteRatio → FiniteRatio) : Prop :=
  ∀ x y, Le x y → ArctanIncrement η x (A x) y (A y)

/-- **The increments of the rational arctangent.** With the mesh `δ` the function `rationalArctan δ`
has the increments of the arctangent within every `η` with `δ³ ≤ 4 η`. The number `δ³ / 4` bounds
the excess of one increment. The distance from the arctangent is of the order `δ²`. -/
theorem rationalArctan_within (hδ : Lt zero δ) (hη : Le ((δ.mul δ).mul δ) ((((one.add one).add
    one).add one).mul η)) :
    ArctanWithin η (rationalArctan δ) := fun x y h =>
  have four : Lt zero (((one.add one).add one).add one) := ofNat_succ_pos Nat.one.succ.succ
  have nonneg : Le zero η := FiniteRatio.le_of_mul_le_mul_left four
    (le_trans (le_of_equivalent (FiniteRatio.mul_zero _))
      (le_trans (mul_nonneg (mul_nonneg hδ.left hδ.left) hδ.left) hη))
  have change {x y p q p' q' : FiniteRatio} (ep : Eq p p') (eq : Eq q q')
      (g : ArctanIncrement η x p' y q') : ArctanIncrement η x p y q :=
    g.congr (equivalent_refl x) (equivalent_symm (eqv_of_eq ep)) (equivalent_refl y)
      (equivalent_symm (eqv_of_eq eq))
  have unfold {x y p q : FiniteRatio} (g : ArctanIncrement η x.neg.neg p y.neg.neg q) :
      ArctanIncrement η x p y q :=
    g.congr (FiniteRatio.neg_neg x) (equivalent_refl p) (FiniteRatio.neg_neg y)
      (equivalent_refl q)
  (rationalArctan_cases δ x).elim
    (fun cx => (rationalArctan_cases δ y).elim
      (fun cy => change cx.right cy.right (arctanPositive_increment hδ hη cx.left h))
      (fun cy => False.elim (FiniteRatio.lt_iff_not_le.mp cy.left (le_trans cx.left h))))
    (fun cx =>
      have hx : Le zero x.neg := FiniteRatio.neg_nonneg cx.left.left
      (rationalArctan_cases δ y).elim
        (fun cy => change cx.right cy.right
          ((((ArctanIncrement.same nonneg zero zero).trans_zero hδ (le_refl zero) hx).reflect.congr
              (FiniteRatio.neg_neg x)
            (equivalent_refl _) FiniteRatio.neg_zero FiniteRatio.neg_zero).trans_zero hδ
              cx.left.left cy.left))
        (fun cy => change cx.right cy.right (unfold (arctanPositive_increment hδ hη
          (FiniteRatio.neg_nonneg cy.left.left) (FiniteRatio.neg_le_neg h)).reflect)))

/-- A function with the increments of the arctangent is increasing with a slope of at most one. -/
theorem ArctanWithin.slope {A : FiniteRatio → FiniteRatio} (h : ArctanWithin η A) :
    SlopeWithin one A := fun x y l =>
  have g := (h x y l).left
  And.intro g.left (le_trans g.right (ge_of_equivalent (FiniteRatio.one_mul _)))

/-! ### The increments determine the function -/

variable {A B : FiniteRatio → FiniteRatio} {σ s : FiniteRatio}

/-- The odd reflection of a function with the increments of the arctangent has them too. -/
theorem ArctanWithin.reflect (h : ArctanWithin η A) : ArctanWithin η (fun x => (A x.neg).neg) :=
  fun x y l => (h y.neg x.neg (FiniteRatio.neg_le_neg l)).reflect.congr (FiniteRatio.neg_neg x)
    (equivalent_refl _) (FiniteRatio.neg_neg y) (equivalent_refl _)

/-- The comparison of two functions with the increments of the arctangent on a mesh with a
nonnegative step. -/
theorem ArctanWithin.compare_mesh (hA : ArctanWithin η A) (hB : ArctanWithin η B)
    (hσ : Le zero σ) (n : Nat) :
    Le (((A ((ofNat n).mul σ)).sub (A (zero.mul σ))).sub ((B ((ofNat n).mul σ)).sub
        (B (zero.mul σ)))).abs
      ((ofNat n).mul ((((σ.mul σ).mul σ).mul oneThird).add η)) :=
  let a := fun (i : Nat) => A ((ofNat i).mul σ)
  let b := fun (i : Nat) => B ((ofNat i).mul σ)
  let m := ((((σ.mul σ).mul σ).mul oneThird).add η)
  Nat.rec (motive := fun n : Nat => Le (((a n).sub (a Nat.zero)).sub ((b n).sub (b Nat.zero))).abs
      ((ofNat n).mul m))
    (abs_le (le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons (a Nat.zero) (.cons (b Nat.zero) (.cons m
            (Variables.nil rationalRing)))) (.sub (.sub e0 e0) (.sub e1 e1)) (.mul .zero e2) rfl))
      (le_of_equivalent
        (prove rationalRing rationalRingLaws (.cons (a Nat.zero) (.cons (b Nat.zero) (.cons m
            (Variables.nil rationalRing)))) (.neg (.sub (.sub e0 e0) (.sub e1 e1))) (.mul .zero e2)
            rfl)))
    (fun n ih =>
      let x := ((ofNat n).mul σ)
      let y := ((ofNat n.succ).mul σ)
      let z := tangentBetween x y
      have hx : Le zero x := mul_nonneg (ofNat_nonneg n) hσ
      have l : Le x y := mul_le_mul_of_nonneg_right hσ (ofNat_le (Nat.le_succ n))
      have hxy : Le zero (x.mul y) := mul_nonneg hx (le_trans hx l)
      have positive : Lt zero (one.add (x.mul y)) :=
        FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one (le_of_certificate hxy (prove
            rationalRing rationalRingLaws (.cons x (.cons y (Variables.nil rationalRing)))
            (.add .one (.mul e0 e1)) (.add (.add .one (.mul e0 e1)) .zero) rfl))
      have hz : Le zero z := tangentBetween_nonneg positive l
      have small : Le z σ := le_of_certificate (add_le_add (le_of_equivalent (tangentBetween_mul
          positive)) (add_le_add (le_of_equivalent (mul_congr (ofNat_succ n) (equivalent_refl σ)))
          (mul_nonneg hz hxy))) (prove rationalRing rationalRingLaws (.cons z (.cons (ofNat n.succ)
          (.cons σ (.cons (ofNat n) (.cons x (.cons y (Variables.nil rationalRing))))))) (.add e0
          (.add (.sub (.mul e1 e2) (.mul e3 e2)) (.add (.mul (.add e3 .one) e2) (.mul e0 (.mul e4
          e5))))) (.add e2 (.add (.mul e0 (.add .one (.mul e4 e5))) (.add (.mul e1 e2) .zero))) rfl)
      have cube : Le (((z.mul z).mul z).mul oneThird) (((σ.mul σ).mul σ).mul oneThird) :=
        mul_le_mul_of_nonneg_right oneThird_nonneg (FiniteRatio.mul_le_mul
          (FiniteRatio.mul_le_mul small small hz hσ) small hz (mul_nonneg hσ hσ))
      have hA' := (hA x y l).right positive
      have hB' := (hB x y l).right positive
      have step : Le (((a n.succ).sub (a n)).sub ((b n.succ).sub (b n))).abs m := abs_le
        (le_of_certificate (add_le_add hA'.right (add_le_add hB'.left cube)) (prove rationalRing
            rationalRingLaws (.cons (a n.succ) (.cons (a n) (.cons (b n.succ) (.cons (b n) (.cons z
            (.cons η (.cons σ (.cons oneThird (Variables.nil rationalRing)))))))))
            (.add (.sub (.sub e0 e1) (.sub e2 e3)) (.add (.add e4 e5) (.add (.sub e2 e3)
            (.mul (.mul (.mul e6 e6) e6) e7)))) (.add (.add (.mul (.mul (.mul e6 e6) e6) e7) e5)
            (.add (.sub e0 e1) (.add (.sub e4 (.mul (.mul (.mul e4 e4) e4) e7)) (.mul (.mul (.mul e4
            e4) e4) e7)))) rfl))
        (le_of_certificate (add_le_add hB'.right (add_le_add hA'.left cube)) (prove rationalRing
            rationalRingLaws (.cons (a n.succ) (.cons (a n) (.cons (b n.succ) (.cons (b n) (.cons z
            (.cons η (.cons σ (.cons oneThird (Variables.nil rationalRing)))))))))
            (.add (.neg (.sub (.sub e0 e1) (.sub e2 e3))) (.add (.add e4 e5) (.add (.sub e0 e1)
            (.mul (.mul (.mul e6 e6) e6) e7)))) (.add (.add (.mul (.mul (.mul e6 e6) e6) e7) e5)
            (.add (.sub e2 e3) (.add (.sub e4 (.mul (.mul (.mul e4 e4) e4) e7)) (.mul (.mul (.mul e4
            e4) e4) e7)))) rfl))
      le_trans (abs_le_congr (prove rationalRing rationalRingLaws (.cons (a n) (.cons (a Nat.zero)
          (.cons (b n) (.cons (b Nat.zero) (.cons (a n.succ) (.cons (b n.succ) (Variables.nil
          rationalRing))))))) (.add (.sub (.sub e0 e1) (.sub e2 e3)) (.sub (.sub e4 e0) (.sub e5
          e2))) (.sub (.sub e4 e1) (.sub e5 e3)) rfl) (abs_add_le ih step))
        (le_of_equivalent (eqv_of_certificate (equivalent_symm (mul_congr (ofNat_succ n)
            (equivalent_refl m))) (prove rationalRing rationalRingLaws (.cons (ofNat n) (.cons m
            (.cons (ofNat n.succ) (Variables.nil rationalRing)))) (.add (.add (.mul e0 e1) e1)
            (.mul e2 e1)) (.add (.mul e2 e1) (.mul (.add e0 .one) e1)) rfl)))) n

/-- The comparison of two functions with the increments of the arctangent at a nonnegative
number. -/
theorem ArctanWithin.compare_nonneg (hA : ArctanWithin η A) (hB : ArctanWithin η B) {n : Nat}
    (hx : Le zero x) (h : Le x ((ofNat n.succ).mul s)) :
    Le (((A x).sub (A zero)).sub ((B x).sub (B zero))).abs ((ofNat n.succ).mul
        ((((s.mul s).mul s).mul oneThird).add η)) :=
  let N := ofNat n.succ
  let σ := (x.mul N.inv)
  have positive : Lt zero N := ofNat_succ_pos n
  have hN : Le zero N := positive.left
  have back : Equivalent (σ.mul N) x :=
    FiniteRatio.inv_mul_cancel_right (FiniteRatio.ne_zero_of_pos positive) x
  have hσ : Le zero σ := mul_nonneg hx (FiniteRatio.inv_nonneg hN)
  have small : Le σ s := FiniteRatio.le_of_mul_le_mul_left positive
    (le_of_certificate (add_le_add h (le_of_equivalent back)) (prove rationalRing rationalRingLaws
        (.cons N (.cons σ (.cons s (.cons x (Variables.nil rationalRing))))) (.add (.mul e0 e1)
        (.add (.mul e0 e2) e3)) (.add (.mul e0 e2) (.add e3 (.mul e1 e0))) rfl))
  have hs := le_trans hσ small
  have point : Equivalent (N.mul σ) x := equivalent_trans (FiniteRatio.mul_comm N σ) back
  have origin : Equivalent (zero.mul σ) zero := FiniteRatio.zero_mul σ
  have same {F : FiniteRatio → FiniteRatio} (hF : ArctanWithin η F) :
      Equivalent ((F (N.mul σ)).sub (F (zero.mul σ))) ((F x).sub (F zero)) :=
    rationalRingLaws.sub_congr (hF.slope.congr point) (hF.slope.congr origin)
  abs_le_congr (rationalRingLaws.sub_congr (same hA) (same hB))
    (le_trans (hA.compare_mesh hB hσ n.succ) (mul_le_mul_of_nonneg_left hN
      (add_le_add (mul_le_mul_of_nonneg_right oneThird_nonneg (FiniteRatio.mul_le_mul
        (FiniteRatio.mul_le_mul small small hσ hs) small hσ (mul_nonneg hs hs))) (le_refl η))))

/-- **The increments determine the function.** Let `A` and `B` have the increments of the arctangent
within `η`. For `|x| ≤ n s` with `n ≥ 1` the values `A(x) - A(0)` and `B(x) - B(0)` differ by at
most `n (s³ / 3 + η)`. For fixed `x` and `s = |x| / n` this is `|x|³ / (3 n²) + n η`. -/
theorem ArctanWithin.compare (hA : ArctanWithin η A) (hB : ArctanWithin η B) {n : Nat}
    (h : Le (x).abs ((ofNat n.succ).mul s)) :
    Le (((A x).sub (A zero)).sub ((B x).sub (B zero))).abs ((ofNat n.succ).mul
        ((((s.mul s).mul s).mul oneThird).add η)) :=
  (FiniteRatio.le_total zero x).elim
    (fun hx => hA.compare_nonneg hB hx (le_of_abs_le h))
    (fun hx =>
      let y := x.neg
      have same {F : FiniteRatio → FiniteRatio} (hF : ArctanWithin η F) :
          Equivalent ((F (y).neg).neg.sub (F (zero).neg).neg) ((F x).sub (F zero)).neg :=
        equivalent_trans (rationalRingLaws.sub_congr
            (FiniteRatio.neg_congr (hF.slope.congr (FiniteRatio.neg_neg x)))
            (FiniteRatio.neg_congr (hF.slope.congr FiniteRatio.neg_zero)))
          (prove rationalRing rationalRingLaws (.cons (F x) (.cons (F zero) (Variables.nil
              rationalRing))) (.sub (.neg e0) (.neg e1)) (.neg (.sub e0 e1)) rfl)
      have bound := hA.reflect.compare_nonneg hB.reflect (n := n) (s := s)
        (FiniteRatio.neg_nonneg hx) (neg_le_of_abs_le h)
      abs_le_congr (equivalent_trans (FiniteRatio.neg_congr
          (rationalRingLaws.sub_congr (same hA) (same hB)))
          (prove rationalRing rationalRingLaws (.cons (A x) (.cons (A zero) (.cons (B x) (.cons
              (B zero) (Variables.nil rationalRing))))) (.neg (.sub (.neg (.sub e0 e1))
              (.neg (.sub e2 e3)))) (.sub (.sub e0 e1) (.sub e2 e3)) rfl))
        (abs_neg_le bound))

/-- The value of the rational arctangent at zero is zero. -/
theorem rationalArctan_zero (hδ : Lt zero δ) : Equivalent (rationalArctan δ zero) zero :=
  let P := arctanPositive δ zero
  have start : ArctanIncrement zero zero zero zero P :=
    (ArctanIncrement.same (le_refl zero) zero zero).trans_zero hδ (le_refl zero) (le_refl zero)
  have value : Equivalent P zero := FiniteRatio.le_antisymm
    (le_of_certificate start.left.right (prove rationalRing rationalRingLaws (.cons P (Variables.nil
        rationalRing)) (.add e0 (.sub .zero .zero)) (.add .zero (.sub e0 .zero)) rfl))
    (le_of_certificate start.left.left (prove rationalRing rationalRingLaws (.cons P (Variables.nil
        rationalRing)) (.add .zero (.sub e0 .zero)) (.add e0 .zero) rfl))
  equivalent_trans (equivalent_refl (arctanPositive δ zero)) value

/-- **The distance of two rational arctangents.** For meshes `δ' ≤ δ` and `|x| ≤ n δ` with `n ≥ 1`
the values at `x` differ by at most `n (1/3 + 1/4) δ³`. For fixed `x` and `n δ ≤ |x| + δ` this is
at most `7 (|x| + δ) δ² / 12`, which is of the order `δ²`. -/
theorem rationalArctan_refine {δ' : FiniteRatio} (hδ' : Lt zero δ') (finer : Le δ' δ) {n : Nat}
    (h : Le x.abs ((ofNat n.succ).mul δ)) :
    Le ((rationalArctan δ x).sub (rationalArctan δ' x)).abs
      ((ofNat n.succ).mul ((oneThird.add (oneHalf.mul oneHalf)).mul ((δ.mul δ).mul δ))) :=
  let F := rationalArctan δ
  let G := rationalArctan δ'
  let t := ((δ.mul δ).mul δ)
  let η := ((oneHalf.mul oneHalf).mul t)
  have hδ : Lt zero δ := FiniteRatio.lt_of_lt_of_le hδ' finer
  have four : Equivalent t ((((one.add one).add one).add one).mul ((oneHalf.mul oneHalf).mul t)) :=
    eqv_of_certificate (equivalent_symm (mul_congr (mul_congr oneHalf_add oneHalf_add)
        (equivalent_refl t))) (prove rationalRing rationalRingLaws (.cons t (.cons oneHalf
        (Variables.nil rationalRing))) (.add e0 (.mul (.mul (.add e1 e1) (.add e1 e1)) e0))
        (.add (.mul (.add (.add (.add .one .one) .one) .one) (.mul (.mul e1 e1) e0))
        (.mul (.mul .one .one) e0)) rfl)
  have cubes : Le ((δ'.mul δ').mul δ') t := FiniteRatio.mul_le_mul
    (FiniteRatio.mul_le_mul finer finer hδ'.left hδ.left) finer hδ'.left
    (mul_nonneg hδ.left hδ.left)
  have bound := ArctanWithin.compare (η := η) (rationalArctan_within hδ (le_of_equivalent four))
    (rationalArctan_within hδ' (le_trans cubes (le_of_equivalent four))) h
  abs_le_congr (eqv_of_certificate (add_congr (equivalent_symm (rationalArctan_zero hδ))
      (rationalArctan_zero hδ')) (prove rationalRing rationalRingLaws (.cons (F x) (.cons (F zero)
      (.cons (G x) (.cons (G zero) (Variables.nil rationalRing))))) (.add (.sub (.sub e0 e1)
      (.sub e2 e3)) (.add e1 .zero)) (.add (.sub e0 e2) (.add .zero e3)) rfl))
    (le_trans bound (le_of_equivalent
      (prove rationalRing rationalRingLaws (.cons (ofNat n.succ) (.cons δ (.cons oneThird (.cons
          oneHalf (Variables.nil rationalRing))))) (.mul e0 (.add (.mul (.mul (.mul e1 e1) e1) e2)
          (.mul (.mul e3 e3) (.mul (.mul e1 e1) e1)))) (.mul e0 (.mul (.add e2 (.mul e3 e3))
          (.mul (.mul e1 e1) e1))) rfl)))

end Omega.GridScheme
