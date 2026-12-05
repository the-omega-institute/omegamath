/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorGram

/-!
Omega original.

Six standard rational coordinates for the existing signed spinor reading.
The finite Gram consequences reuse the established five-moment certificate.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalSpinorFeatureSix

open Polynomial

/-- Six scalar coordinates, stored in three existing coordinate pairs. -/
structure Feature6 where
  pair01 : CoordinatePair FiniteRatio
  pair23 : CoordinatePair FiniteRatio
  pair45 : CoordinatePair FiniteRatio

/-- A rational standard-dot realization of the signed affine reading. -/
def feature6 (p : PythSpinor) : Feature6 :=
  let h := RationalSpinorGram.half
  let w := RationalSpinorGram.coordinate p p.num.w
  let x := RationalSpinorGram.coordinate p p.num.x
  let y := RationalSpinorGram.coordinate p p.num.y
  let z := RationalSpinorGram.coordinate p p.num.z
  ⟨CoordinatePair.of h h,
   CoordinatePair.of (h.mul (w.add x)) (h.mul (w.sub x)),
   CoordinatePair.of (h.mul (y.add z)) (h.mul (y.sub z))⟩

/-- The standard dot product of precisely the six stored scalar coordinates. -/
def dot6 (u v : Feature6) : FiniteRatio :=
  (Sequence.cons (CoordinatePair.of u.pair01.u v.pair01.u)
    (Sequence.cons (CoordinatePair.of u.pair01.v v.pair01.v)
      (Sequence.cons (CoordinatePair.of u.pair23.u v.pair23.u)
        (Sequence.cons (CoordinatePair.of u.pair23.v v.pair23.v)
          (Sequence.cons (CoordinatePair.of u.pair45.u v.pair45.u)
            (Sequence.cons (CoordinatePair.of u.pair45.v v.pair45.v) Sequence.nil)))))).sum
    FiniteRatio.zero FiniteRatio.add (fun pair => pair.u.mul pair.v)

private theorem half_add_half :
    (RationalSpinorGram.half.add RationalSpinorGram.half).Equivalent FiniteRatio.one :=
  rfl

private theorem polarized_pair (h a b c d : FiniteRatio) :
    (((h.mul (a.add b)).mul (h.mul (c.add d))).add
      ((h.mul (a.sub b)).mul (h.mul (c.sub d)))).Equivalent
      ((h.add h).mul (h.mul ((a.mul c).add (b.mul d)))) :=
  let vars := Variables.cons h (.cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing)))))
  prove rationalRing rationalRingLaws vars
    (.add
      (.mul (.mul e0 (.add e1 e2)) (.mul e0 (.add e3 e4)))
      (.mul (.mul e0 (.sub e1 e2)) (.mul e0 (.sub e3 e4))))
    (.mul (.add e0 e0) (.mul e0 (.add (.mul e1 e3) (.mul e2 e4)))) rfl

private theorem half_pair (a b c d : FiniteRatio) :
    (((RationalSpinorGram.half.mul (a.add b)).mul
        (RationalSpinorGram.half.mul (c.add d))).add
      ((RationalSpinorGram.half.mul (a.sub b)).mul
        (RationalSpinorGram.half.mul (c.sub d)))).Equivalent
      (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d))) :=
  rationalRingLaws.trans (polarized_pair RationalSpinorGram.half a b c d)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr half_add_half
        (rationalRingLaws.refl (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d)))))
      (rationalRingLaws.one_mul (RationalSpinorGram.half.mul ((a.mul c).add (b.mul d)))))

private theorem half_squares :
    ((RationalSpinorGram.half.mul RationalSpinorGram.half).add
      (RationalSpinorGram.half.mul RationalSpinorGram.half)).Equivalent
      RationalSpinorGram.half :=
  let h := RationalSpinorGram.half
  let vars := Variables.cons h (Variables.nil rationalRing)
  rationalRingLaws.trans
    (prove rationalRing rationalRingLaws vars
      (.add (.mul e0 e0) (.mul e0 e0)) (.mul e0 (.add e0 e0)) rfl)
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl h) half_add_half)
      (rationalRingLaws.mul_one h))

private theorem fold_six (a b c d e f : FiniteRatio) :
    (a.add (b.add (c.add (d.add (e.add (f.add FiniteRatio.zero)))))).Equivalent
      ((a.add b).add ((c.add d).add (e.add f))) :=
  let vars := Variables.cons a (.cons b (.cons c (.cons d (.cons e (.cons f (Variables.nil rationalRing))))))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add e1 (.add e2 (.add e3 (.add e4 (.add e5 .zero))))))
    (.add (.add e0 e1) (.add (.add e2 e3) (.add e4 e5))) rfl

private theorem affine (h a b : FiniteRatio) :
    (h.add ((h.mul a).add (h.mul b))).Equivalent
      (h.mul (FiniteRatio.one.add (a.add b))) :=
  let vars := Variables.cons h (.cons a (.cons b (Variables.nil rationalRing)))
  prove rationalRing rationalRingLaws vars
    (.add e0 (.add (.mul e0 e1) (.mul e0 e2)))
    (.mul e0 (.add .one (.add e1 e2))) rfl

/-- The six-coordinate standard dot is the unchanged finite signed kernel. -/
theorem dot6_feature_kernel (p q : PythSpinor) :
    (dot6 (feature6 p) (feature6 q)).Equivalent
      (RationalSpinorGram.kernel p q) :=
  let h := RationalSpinorGram.half
  let wp := RationalSpinorGram.coordinate p p.num.w
  let xp := RationalSpinorGram.coordinate p p.num.x
  let yp := RationalSpinorGram.coordinate p p.num.y
  let zp := RationalSpinorGram.coordinate p p.num.z
  let wq := RationalSpinorGram.coordinate q q.num.w
  let xq := RationalSpinorGram.coordinate q q.num.x
  let yq := RationalSpinorGram.coordinate q q.num.y
  let zq := RationalSpinorGram.coordinate q q.num.z
  rationalRingLaws.trans
    (fold_six (h.mul h) (h.mul h)
      ((h.mul (wp.add xp)).mul (h.mul (wq.add xq)))
      ((h.mul (wp.sub xp)).mul (h.mul (wq.sub xq)))
      ((h.mul (yp.add zp)).mul (h.mul (yq.add zq)))
      ((h.mul (yp.sub zp)).mul (h.mul (yq.sub zq))))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr half_squares
        (rationalRingLaws.add_congr (half_pair wp xp wq xq) (half_pair yp zp yq zq)))
      (affine h ((wp.mul wq).add (xp.mul xq)) ((yp.mul yq).add (zp.mul zq))))

/-- Direct correspondence with the pre-existing signed spinor reading. -/
theorem dot6_feature_toRatio (p q : PythSpinor) :
    IntRatio.Equivalent (dot6 (feature6 p) (feature6 q)).toRatio
      (PythSpinor.kappa_spin p q) :=
  IntRatio.Equivalent.trans (dot6_feature_kernel p q)
    (RationalSpinorGram.kernel_toRatio p q)

/-- The new dot kernel consumes the existing five-moment certificate. -/
theorem feature_energy_squares (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot6 (feature6 (p i)) (feature6 (p j))) n).Equivalent
        (RationalSpinorGram.squareCertificate p w n) :=
  rationalRingLaws.trans
    (RationalFiniteGramEnergy.energy_congr w _ _
      (fun i j => dot6_feature_kernel (p i) (p j)) n)
    (RationalSpinorGram.energy_squares p w n)

/-- Arbitrary finite signed weights, repeated samples and the empty family. -/
theorem feature_energy_nonnegative (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le
      (RationalFiniteGramEnergy.energy w
        (fun i j => dot6 (feature6 (p i)) (feature6 (p j))) n) :=
  have total := RationalFiniteGramEnergy.energy_congr w _ _
    (fun i j => dot6_feature_kernel (p i) (p j)) n
  (IntRatio.le_congr (IntRatio.equivalent_refl FiniteRatio.zero.toRatio) total).mpr
    (RationalSpinorGram.energy_nonnegative p w n)


/-- Equality of the six represented rational coordinates, without quotienting signs. -/
def Feature6.Equivalent (u v : Feature6) : Prop :=
  And (FiniteRatio.Equivalent u.pair01.u v.pair01.u) (And (FiniteRatio.Equivalent u.pair01.v v.pair01.v) (And (FiniteRatio.Equivalent u.pair23.u v.pair23.u) (And (FiniteRatio.Equivalent u.pair23.v v.pair23.v) (And (FiniteRatio.Equivalent u.pair45.u v.pair45.u) (FiniteRatio.Equivalent u.pair45.v v.pair45.v)))))

/-- Coordinate equivalence is reflexive even for unreduced representatives. -/
theorem equivalent_refl (u : Feature6) : u.Equivalent u :=
  And.intro (rationalRingLaws.refl u.pair01.u) (And.intro (rationalRingLaws.refl u.pair01.v) (And.intro (rationalRingLaws.refl u.pair23.u) (And.intro (rationalRingLaws.refl u.pair23.v) (And.intro (rationalRingLaws.refl u.pair45.u) (rationalRingLaws.refl u.pair45.v)))))

/-- Coordinate equivalence is symmetric. -/
theorem equivalent_symm {u v : Feature6} (h : u.Equivalent v) : v.Equivalent u :=
  And.intro (rationalRingLaws.symm h.left) (And.intro (rationalRingLaws.symm h.right.left) (And.intro (rationalRingLaws.symm h.right.right.left) (And.intro (rationalRingLaws.symm h.right.right.right.left) (And.intro (rationalRingLaws.symm h.right.right.right.right.left) (rationalRingLaws.symm h.right.right.right.right.right)))))

/-- Coordinate equivalence is transitive. -/
theorem equivalent_trans {u v t : Feature6} (h : u.Equivalent v) (g : v.Equivalent t) :
    u.Equivalent t :=
  And.intro (rationalRingLaws.trans h.left g.left) (And.intro (rationalRingLaws.trans h.right.left g.right.left) (And.intro (rationalRingLaws.trans h.right.right.left g.right.right.left) (And.intro (rationalRingLaws.trans h.right.right.right.left g.right.right.right.left) (And.intro (rationalRingLaws.trans h.right.right.right.right.left g.right.right.right.right.left) (rationalRingLaws.trans h.right.right.right.right.right g.right.right.right.right.right)))))

/-- Bilateral action on the stored coordinates themselves.
The first pair is fixed; the tail is decoded by H, multiplied, then encoded by H/2. -/
def act6 (a b : PythSpinor) (u : Feature6) : Feature6 :=
  let r := rationalRing
  let mul := fun (q t : CoordinatePair (CoordinatePair FiniteRatio)) =>
    CoordinatePair.of
      (CoordinatePair.of
        (r.sub (r.sub (r.sub (r.mul q.u.u t.u.u)
          (r.mul q.u.v t.u.v)) (r.mul q.v.u t.v.u)) (r.mul q.v.v t.v.v))
        (r.sub (r.add (r.add (r.mul q.u.u t.u.v)
          (r.mul q.u.v t.u.u)) (r.mul q.v.u t.v.v)) (r.mul q.v.v t.v.u)))
      (CoordinatePair.of
        (r.add (r.add (r.sub (r.mul q.u.u t.v.u)
          (r.mul q.u.v t.v.v)) (r.mul q.v.u t.u.u)) (r.mul q.v.v t.u.v))
        (r.add (r.sub (r.add (r.mul q.u.u t.v.v)
          (r.mul q.u.v t.v.u)) (r.mul q.v.u t.u.v)) (r.mul q.v.v t.u.u)))
  let A := CoordinatePair.of
    (CoordinatePair.of (RationalSpinorGram.coordinate a a.num.w) (RationalSpinorGram.coordinate a a.num.x))
    (CoordinatePair.of (RationalSpinorGram.coordinate a a.num.y) (RationalSpinorGram.coordinate a a.num.z))
  let B := CoordinatePair.of
    (CoordinatePair.of (RationalSpinorGram.coordinate b.conj b.conj.num.w) (RationalSpinorGram.coordinate b.conj b.conj.num.x))
    (CoordinatePair.of (RationalSpinorGram.coordinate b.conj b.conj.num.y) (RationalSpinorGram.coordinate b.conj b.conj.num.z))
  let q := CoordinatePair.of
    (CoordinatePair.of (u.pair23.u.add u.pair23.v) (u.pair23.u.sub u.pair23.v))
    (CoordinatePair.of (u.pair45.u.add u.pair45.v) (u.pair45.u.sub u.pair45.v))
  let t := mul (mul A q) B
  let h := RationalSpinorGram.half
  ⟨u.pair01, CoordinatePair.of (h.mul (t.u.u.add t.u.v)) (h.mul (t.u.u.sub t.u.v)),
    CoordinatePair.of (h.mul (t.v.u.add t.v.v)) (h.mul (t.v.u.sub t.v.v))⟩

/-- The unchanged standard dot respects all six coordinate equivalences. -/
theorem dot6_congr {u u' v v' : Feature6} (hu : u.Equivalent u') (hv : v.Equivalent v') :
    (dot6 u v).Equivalent (dot6 u' v') :=
  rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.left hv.left)
    (rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.right.left hv.right.left)
    (rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.right.right.left hv.right.right.left)
    (rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.right.right.right.left hv.right.right.right.left)
    (rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.right.right.right.right.left hv.right.right.right.right.left)
    (rationalRingLaws.add_congr
    (rationalRingLaws.mul_congr hu.right.right.right.right.right hv.right.right.right.right.right)
    (rationalRingLaws.refl FiniteRatio.zero))))))

-- Local four-coordinate proof data uses the existing pair carrier. No matrix API is added.
private abbrev Tail4 := CoordinatePair (CoordinatePair FiniteRatio)

private def quadMul {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)
    (a b : CoordinatePair (CoordinatePair A)) : CoordinatePair (CoordinatePair A) :=
  CoordinatePair.of
    (CoordinatePair.of
      (r.sub (r.sub (r.sub (r.mul a.u.u b.u.u)
        (r.mul a.u.v b.u.v)) (r.mul a.v.u b.v.u)) (r.mul a.v.v b.v.v))
      (r.sub (r.add (r.add (r.mul a.u.u b.u.v)
        (r.mul a.u.v b.u.u)) (r.mul a.v.u b.v.v)) (r.mul a.v.v b.v.u)))
    (CoordinatePair.of
      (r.add (r.add (r.sub (r.mul a.u.u b.v.u)
        (r.mul a.u.v b.v.v)) (r.mul a.v.u b.u.u)) (r.mul a.v.v b.u.v))
      (r.add (r.sub (r.add (r.mul a.u.u b.v.v)
        (r.mul a.u.v b.v.u)) (r.mul a.v.u b.u.v)) (r.mul a.v.v b.u.u)))

private def quadConj {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)
    (a : CoordinatePair (CoordinatePair A)) : CoordinatePair (CoordinatePair A) :=
  CoordinatePair.of (CoordinatePair.of a.u.u (r.neg a.u.v))
    (CoordinatePair.of (r.neg a.v.u) (r.neg a.v.v))

private def quadDot {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)
    (a b : CoordinatePair (CoordinatePair A)) : A :=
  r.add (r.add (r.mul a.u.u b.u.u) (r.mul a.u.v b.u.v))
    (r.add (r.mul a.v.u b.v.u) (r.mul a.v.v b.v.v))

private def quadHad {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)
    (a : CoordinatePair (CoordinatePair A)) : CoordinatePair (CoordinatePair A) :=
  CoordinatePair.of (CoordinatePair.of (r.add a.u.u a.u.v) (r.sub a.u.u a.u.v))
    (CoordinatePair.of (r.add a.v.u a.v.v) (r.sub a.v.u a.v.v))

private def quadScale {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)
    (h : A) (a : CoordinatePair (CoordinatePair A)) : CoordinatePair (CoordinatePair A) :=
  CoordinatePair.of (CoordinatePair.of (r.mul h a.u.u) (r.mul h a.u.v))
    (CoordinatePair.of (r.mul h a.v.u) (r.mul h a.v.v))

private def QuadEquivalent (a b : Tail4) : Prop :=
  And (a.u.u.Equivalent b.u.u) (And (a.u.v.Equivalent b.u.v)
    (And (a.v.u.Equivalent b.v.u) (a.v.v.Equivalent b.v.v)))

private theorem quad_refl (a : Tail4) : QuadEquivalent a a :=
  ⟨rationalRingLaws.refl _, rationalRingLaws.refl _, rationalRingLaws.refl _, rationalRingLaws.refl _⟩

private theorem quad_symm {a b : Tail4} (h : QuadEquivalent a b) : QuadEquivalent b a :=
  ⟨rationalRingLaws.symm h.left, rationalRingLaws.symm h.right.left,
    rationalRingLaws.symm h.right.right.left, rationalRingLaws.symm h.right.right.right⟩

private theorem quad_trans {a b c : Tail4} (h : QuadEquivalent a b) (g : QuadEquivalent b c) :
    QuadEquivalent a c :=
  ⟨rationalRingLaws.trans h.left g.left, rationalRingLaws.trans h.right.left g.right.left,
    rationalRingLaws.trans h.right.right.left g.right.right.left,
    rationalRingLaws.trans h.right.right.right g.right.right.right⟩

private theorem sub_congr {a b c d : FiniteRatio} (h : a.Equivalent b) (g : c.Equivalent d) :
    (a.sub c).Equivalent (b.sub d) :=
  rationalRingLaws.add_congr h (rationalRingLaws.neg_congr g)

private theorem quad_mul_congr {a b c d : Tail4} (h : QuadEquivalent a b) (g : QuadEquivalent c d) :
    QuadEquivalent (quadMul rationalRing a c) (quadMul rationalRing b d) :=
  ⟨sub_congr (sub_congr (sub_congr
      (rationalRingLaws.mul_congr h.left g.left)
      (rationalRingLaws.mul_congr h.right.left g.right.left))
      (rationalRingLaws.mul_congr h.right.right.left g.right.right.left))
      (rationalRingLaws.mul_congr h.right.right.right g.right.right.right),
    sub_congr (rationalRingLaws.add_congr (rationalRingLaws.add_congr
      (rationalRingLaws.mul_congr h.left g.right.left)
      (rationalRingLaws.mul_congr h.right.left g.left))
      (rationalRingLaws.mul_congr h.right.right.left g.right.right.right))
      (rationalRingLaws.mul_congr h.right.right.right g.right.right.left),
    rationalRingLaws.add_congr (rationalRingLaws.add_congr (sub_congr
      (rationalRingLaws.mul_congr h.left g.right.right.left)
      (rationalRingLaws.mul_congr h.right.left g.right.right.right))
      (rationalRingLaws.mul_congr h.right.right.left g.left))
      (rationalRingLaws.mul_congr h.right.right.right g.right.left),
    rationalRingLaws.add_congr (sub_congr (rationalRingLaws.add_congr
      (rationalRingLaws.mul_congr h.left g.right.right.right)
      (rationalRingLaws.mul_congr h.right.left g.right.right.left))
      (rationalRingLaws.mul_congr h.right.right.left g.right.left))
      (rationalRingLaws.mul_congr h.right.right.right g.left)⟩

private theorem quad_conj_congr {a b : Tail4} (h : QuadEquivalent a b) :
    QuadEquivalent (quadConj rationalRing a) (quadConj rationalRing b) :=
  ⟨h.left, rationalRingLaws.neg_congr h.right.left,
    rationalRingLaws.neg_congr h.right.right.left, rationalRingLaws.neg_congr h.right.right.right⟩

private theorem quad_had_congr {a b : Tail4} (h : QuadEquivalent a b) :
    QuadEquivalent (quadHad rationalRing a) (quadHad rationalRing b) :=
  ⟨rationalRingLaws.add_congr h.left h.right.left, sub_congr h.left h.right.left,
    rationalRingLaws.add_congr h.right.right.left h.right.right.right,
    sub_congr h.right.right.left h.right.right.right⟩

private theorem quad_scale_congr {s t : FiniteRatio} {a b : Tail4}
    (h : s.Equivalent t) (g : QuadEquivalent a b) :
    QuadEquivalent (quadScale rationalRing s a) (quadScale rationalRing t b) :=
  ⟨rationalRingLaws.mul_congr h g.left, rationalRingLaws.mul_congr h g.right.left,
    rationalRingLaws.mul_congr h g.right.right.left, rationalRingLaws.mul_congr h g.right.right.right⟩

private def exprOps : CommRingOps Expr (fun a b => Eq a b) where
  constant := fun b => Bool.rec Expr.zero Expr.one b
  add := Expr.add
  mul := Expr.mul
  neg := Expr.neg

private def exprQuad (n : Nat) : CoordinatePair (CoordinatePair Expr) :=
  CoordinatePair.of (CoordinatePair.of (.var n) (.var n.succ))
    (CoordinatePair.of (.var n.succ.succ) (.var n.succ.succ.succ))

private def quadVars (a : Tail4) (rest : Variables FiniteRatio) : Variables FiniteRatio :=
  Variables.cons a.u.u (.cons a.u.v (.cons a.v.u (.cons a.v.v rest)))

private def quadEval (vars : Variables FiniteRatio) (a : CoordinatePair (CoordinatePair Expr)) : Tail4 :=
  CoordinatePair.of (CoordinatePair.of (eval rationalRing vars a.u.u) (eval rationalRing vars a.u.v))
    (CoordinatePair.of (eval rationalRing vars a.v.u) (eval rationalRing vars a.v.v))

private theorem quad_certificate (vars : Variables FiniteRatio)
    (a b : CoordinatePair (CoordinatePair Expr))
    (hw : Eq (balance a.u.u b.u.u) (balance b.u.u a.u.u))
    (hx : Eq (balance a.u.v b.u.v) (balance b.u.v a.u.v))
    (hy : Eq (balance a.v.u b.v.u) (balance b.v.u a.v.u))
    (hz : Eq (balance a.v.v b.v.v) (balance b.v.v a.v.v)) :
    QuadEquivalent (quadEval vars a) (quadEval vars b) :=
  ⟨prove rationalRing rationalRingLaws vars a.u.u b.u.u hw,
    prove rationalRing rationalRingLaws vars a.u.v b.u.v hx,
    prove rationalRing rationalRingLaws vars a.v.u b.v.u hy,
    prove rationalRing rationalRingLaws vars a.v.v b.v.v hz⟩

private theorem quad_mul_assoc (a b c : Tail4) :
    QuadEquivalent (quadMul rationalRing (quadMul rationalRing a b) c)
      (quadMul rationalRing a (quadMul rationalRing b c)) :=
  let vars := quadVars a (quadVars b (quadVars c (Variables.nil rationalRing)))
  let A := exprQuad 0
  let B := exprQuad 4
  let C := exprQuad 8
  quad_certificate vars (quadMul exprOps (quadMul exprOps A B) C)
    (quadMul exprOps A (quadMul exprOps B C)) rfl rfl rfl rfl

private theorem quad_conj_mul (a b : Tail4) :
    QuadEquivalent (quadConj rationalRing (quadMul rationalRing a b))
      (quadMul rationalRing (quadConj rationalRing b) (quadConj rationalRing a)) :=
  let vars := quadVars a (quadVars b (Variables.nil rationalRing))
  let A := exprQuad 0
  let B := exprQuad 4
  quad_certificate vars (quadConj exprOps (quadMul exprOps A B))
    (quadMul exprOps (quadConj exprOps B) (quadConj exprOps A)) rfl rfl rfl rfl

private theorem quad_dot_mul_left (a b c : Tail4) :
    (quadDot rationalRing (quadMul rationalRing a b) (quadMul rationalRing a c)).Equivalent
      ((quadDot rationalRing a a).mul (quadDot rationalRing b c)) :=
  let vars := quadVars a (quadVars b (quadVars c (Variables.nil rationalRing)))
  let A := exprQuad 0
  let B := exprQuad 4
  let C := exprQuad 8
  prove rationalRing rationalRingLaws vars
    (quadDot exprOps (quadMul exprOps A B) (quadMul exprOps A C))
    (.mul (quadDot exprOps A A) (quadDot exprOps B C)) rfl

private theorem quad_dot_mul_right (a b c : Tail4) :
    (quadDot rationalRing (quadMul rationalRing b a) (quadMul rationalRing c a)).Equivalent
      ((quadDot rationalRing a a).mul (quadDot rationalRing b c)) :=
  let vars := quadVars a (quadVars b (quadVars c (Variables.nil rationalRing)))
  let A := exprQuad 0
  let B := exprQuad 4
  let C := exprQuad 8
  prove rationalRing rationalRingLaws vars
    (quadDot exprOps (quadMul exprOps B A) (quadMul exprOps C A))
    (.mul (quadDot exprOps A A) (quadDot exprOps B C)) rfl

private def tail4 (u : Feature6) : Tail4 := CoordinatePair.of u.pair23 u.pair45
private def decode4 (u : Feature6) : Tail4 := quadHad rationalRing (tail4 u)
private def spin4 (p : PythSpinor) : Tail4 :=
  CoordinatePair.of
    (CoordinatePair.of (RationalSpinorGram.coordinate p p.num.w) (RationalSpinorGram.coordinate p p.num.x))
    (CoordinatePair.of (RationalSpinorGram.coordinate p p.num.y) (RationalSpinorGram.coordinate p p.num.z))
private def encode4 (front : CoordinatePair FiniteRatio) (v : Tail4) : Feature6 :=
  let t := quadScale rationalRing RationalSpinorGram.half (quadHad rationalRing v)
  ⟨front, t.u, t.v⟩

private theorem act6_view (a b : PythSpinor) (u : Feature6) :
    Eq (act6 a b u)
      (encode4 u.pair01 (quadMul rationalRing
        (quadMul rationalRing (spin4 a) (decode4 u)) (spin4 b.conj))) := rfl

private theorem feature6_view (p : PythSpinor) :
    Eq (feature6 p)
      (encode4 (CoordinatePair.of RationalSpinorGram.half RationalSpinorGram.half) (spin4 p)) := rfl


private theorem quad_had_scaled_had (v : Tail4) :
    QuadEquivalent
      (quadHad rationalRing (quadScale rationalRing RationalSpinorGram.half (quadHad rationalRing v))) v :=
  let h := RationalSpinorGram.half
  let vars := Variables.cons h (quadVars v (Variables.nil rationalRing))
  let V := exprQuad 1
  have expand := quad_certificate vars (quadHad exprOps (quadScale exprOps e0 (quadHad exprOps V)))
    (quadScale exprOps (.add e0 e0) V) rfl rfl rfl rfl
  quad_trans expand (quad_trans (quad_scale_congr half_add_half (quad_refl v))
    ⟨rationalRingLaws.one_mul _, rationalRingLaws.one_mul _,
      rationalRingLaws.one_mul _, rationalRingLaws.one_mul _⟩)

private theorem quad_scaled_had_had (v : Tail4) :
    QuadEquivalent
      (quadScale rationalRing RationalSpinorGram.half (quadHad rationalRing (quadHad rationalRing v))) v :=
  let h := RationalSpinorGram.half
  let vars := Variables.cons h (quadVars v (Variables.nil rationalRing))
  let V := exprQuad 1
  have expand := quad_certificate vars (quadScale exprOps e0 (quadHad exprOps (quadHad exprOps V)))
    (quadScale exprOps (.add e0 e0) V) rfl rfl rfl rfl
  quad_trans expand (quad_trans (quad_scale_congr half_add_half (quad_refl v))
    ⟨rationalRingLaws.one_mul _, rationalRingLaws.one_mul _,
      rationalRingLaws.one_mul _, rationalRingLaws.one_mul _⟩)

private theorem encode4_congr {s t : CoordinatePair FiniteRatio} {u v : Tail4}
    (hs : s.u.Equivalent t.u) (ht : s.v.Equivalent t.v) (h : QuadEquivalent u v) :
    (encode4 s u).Equivalent (encode4 t v) :=
  have tail := quad_scale_congr (rationalRingLaws.refl RationalSpinorGram.half) (quad_had_congr h)
  ⟨hs, ht, tail.left, tail.right.left, tail.right.right.left, tail.right.right.right⟩

private theorem decode4_congr {u v : Feature6} (h : u.Equivalent v) :
    QuadEquivalent (decode4 u) (decode4 v) :=
  quad_had_congr ⟨h.right.right.left, h.right.right.right.left,
    h.right.right.right.right.left, h.right.right.right.right.right⟩

private theorem decode4_encode4 (s : CoordinatePair FiniteRatio) (v : Tail4) :
    QuadEquivalent (decode4 (encode4 s v)) v := quad_had_scaled_had v

private theorem encode4_decode4 (u : Feature6) :
    (encode4 u.pair01 (decode4 u)).Equivalent u :=
  have tail := quad_scaled_had_had (tail4 u)
  ⟨rationalRingLaws.refl _, rationalRingLaws.refl _,
    tail.left, tail.right.left, tail.right.right.left, tail.right.right.right⟩

private theorem decode4_act6 (a b : PythSpinor) (u : Feature6) :
    QuadEquivalent (decode4 (act6 a b u))
      (quadMul rationalRing (quadMul rationalRing (spin4 a) (decode4 u)) (spin4 b.conj)) :=
  Eq.subst (motive := fun z => QuadEquivalent (decode4 z)
      (quadMul rationalRing (quadMul rationalRing (spin4 a) (decode4 u)) (spin4 b.conj)))
    (act6_view a b u).symm (decode4_encode4 _ _)

private theorem decode4_feature6 (p : PythSpinor) :
    QuadEquivalent (decode4 (feature6 p)) (spin4 p) :=
  Eq.subst (motive := fun z => QuadEquivalent (decode4 z) (spin4 p))
    (feature6_view p).symm (decode4_encode4 _ _)

private theorem dot6_encode4 (s t : CoordinatePair FiniteRatio) (u v : Tail4) :
    (dot6 (encode4 s u) (encode4 t v)).Equivalent
      (((s.u.mul t.u).add (s.v.mul t.v)).add
        (RationalSpinorGram.half.mul (quadDot rationalRing u v))) :=
  let h := RationalSpinorGram.half
  let wx := (u.u.u.mul v.u.u).add (u.u.v.mul v.u.v)
  let yz := (u.v.u.mul v.v.u).add (u.v.v.mul v.v.v)
  rationalRingLaws.trans
    (fold_six (s.u.mul t.u) (s.v.mul t.v)
      ((h.mul (u.u.u.add u.u.v)).mul (h.mul (v.u.u.add v.u.v)))
      ((h.mul (u.u.u.sub u.u.v)).mul (h.mul (v.u.u.sub v.u.v)))
      ((h.mul (u.v.u.add u.v.v)).mul (h.mul (v.v.u.add v.v.v)))
      ((h.mul (u.v.u.sub u.v.v)).mul (h.mul (v.v.u.sub v.v.v))))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl _)
        (rationalRingLaws.add_congr (half_pair u.u.u u.u.v v.u.u v.u.v)
          (half_pair u.v.u u.v.v v.v.u v.v.v)))
      (rationalRingLaws.add_congr (rationalRingLaws.refl _)
        (rationalRingLaws.symm (rationalRingLaws.mul_add h wx yz))))

private theorem dot6_decode4 (u v : Feature6) :
    (dot6 u v).Equivalent
      (((u.pair01.u.mul v.pair01.u).add (u.pair01.v.mul v.pair01.v)).add
        (RationalSpinorGram.half.mul (quadDot rationalRing (decode4 u) (decode4 v)))) :=
  rationalRingLaws.trans
    (dot6_congr (equivalent_symm (encode4_decode4 u)) (equivalent_symm (encode4_decode4 v)))
    (dot6_encode4 u.pair01 v.pair01 (decode4 u) (decode4 v))

private theorem ratio_of_eq {a b : IntRatio} (h : Eq a b) : IntRatio.Equivalent a b :=
  Eq.subst (motive := fun x => IntRatio.Equivalent x b) h.symm (IntRatio.equivalent_refl b)

private theorem value_neg (a : Int) (d : Nat) :
    Eq (IntRatio.value a d).neg (IntRatio.value a.neg d) :=
  Nat.rec (motive := fun d => Eq (IntRatio.value a d).neg (IntRatio.value a.neg d))
    rfl (fun _ _ => rfl) d

private theorem value_add {x y : FiniteRatio} {a b : Int} {d : Nat}
    (h : IntRatio.Equivalent x.toRatio (IntRatio.value a d))
    (g : IntRatio.Equivalent y.toRatio (IntRatio.value b d)) :
    IntRatio.Equivalent (x.add y).toRatio (IntRatio.value (a.add b) d) :=
  (IntRatio.add_congr h g).trans (IntRatio.value_add_same a b d)

private theorem value_sub {x y : FiniteRatio} {a b : Int} {d : Nat}
    (h : IntRatio.Equivalent x.toRatio (IntRatio.value a d))
    (g : IntRatio.Equivalent y.toRatio (IntRatio.value b d)) :
    IntRatio.Equivalent (x.sub y).toRatio (IntRatio.value (a.sub b) d) :=
  (IntRatio.add_congr h ((IntRatio.neg_congr g).trans (ratio_of_eq (value_neg b d)))).trans
    (IntRatio.value_add_same a b.neg d)

private theorem spin4_mul (p q : PythSpinor) :
    QuadEquivalent (quadMul rationalRing (spin4 p) (spin4 q)) (spin4 (p.mul q)) :=
  let D := p.radius.mul q.radius
  let product := fun (a b : Int) => ratio_of_eq (RationalSpinorGram.coordinate_product p q a b)
  let finish := fun (x : FiniteRatio) (a : Int) (h : IntRatio.Equivalent x.toRatio (IntRatio.value a D)) =>
    h.trans (IntRatio.Equivalent.symm (ratio_of_eq
      (congrArg (fun d => IntRatio.value a d) (RationalSpinorGram.radius_mul p q))))
  ⟨finish _ (p.num.mul q.num).w
      (value_sub (value_sub (value_sub (product p.num.w q.num.w) (product p.num.x q.num.x))
        (product p.num.y q.num.y)) (product p.num.z q.num.z)),
    finish _ (p.num.mul q.num).x
      (value_sub (value_add (value_add (product p.num.w q.num.x) (product p.num.x q.num.w))
        (product p.num.y q.num.z)) (product p.num.z q.num.y)),
    finish _ (p.num.mul q.num).y
      (value_add (value_add (value_sub (product p.num.w q.num.y) (product p.num.x q.num.z))
        (product p.num.y q.num.w)) (product p.num.z q.num.x)),
    finish _ (p.num.mul q.num).z
      (value_add (value_sub (value_add (product p.num.w q.num.z) (product p.num.x q.num.y))
        (product p.num.y q.num.x)) (product p.num.z q.num.w))⟩

private theorem spin4_conj (p : PythSpinor) :
    QuadEquivalent (quadConj rationalRing (spin4 p)) (spin4 p.conj) :=
  quad_refl (spin4 p.conj)

private theorem coordinate_equivalent (p q : PythSpinor) (a b : Int)
    (h : Eq ((Int.ofNat q.radius).mul a) ((Int.ofNat p.radius).mul b)) :
    (RationalSpinorGram.coordinate p a).Equivalent (RationalSpinorGram.coordinate q b) :=
  (Int.mul_comm a (Int.ofNat q.radius)).trans
    (h.trans (Int.mul_comm (Int.ofNat p.radius) b))

private theorem spin4_equivalent {p q : PythSpinor} (h : p.Equivalent q) :
    QuadEquivalent (spin4 p) (spin4 q) :=
  ⟨coordinate_equivalent p q p.num.w q.num.w (congrArg Quaternion.w h),
    coordinate_equivalent p q p.num.x q.num.x (congrArg Quaternion.x h),
    coordinate_equivalent p q p.num.y q.num.y (congrArg Quaternion.y h),
    coordinate_equivalent p q p.num.z q.num.z (congrArg Quaternion.z h)⟩

private theorem spin4_unit (p : PythSpinor) :
    (quadDot rationalRing (spin4 p) (spin4 p)).Equivalent FiniteRatio.one :=
  RationalSpinorGram.dot_refl p

private theorem bilateral_dot (a b : PythSpinor) (x y : Tail4) :
    (quadDot rationalRing
      (quadMul rationalRing (quadMul rationalRing (spin4 a) x) (spin4 b.conj))
      (quadMul rationalRing (quadMul rationalRing (spin4 a) y) (spin4 b.conj))).Equivalent
      (quadDot rationalRing x y) :=
  rationalRingLaws.trans (quad_dot_mul_right (spin4 b.conj)
      (quadMul rationalRing (spin4 a) x) (quadMul rationalRing (spin4 a) y))
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (spin4_unit b.conj) (rationalRingLaws.refl _))
      (rationalRingLaws.trans (rationalRingLaws.one_mul _)
        (rationalRingLaws.trans (quad_dot_mul_left (spin4 a) x y)
          (rationalRingLaws.trans
            (rationalRingLaws.mul_congr (spin4_unit a) (rationalRingLaws.refl _))
            (rationalRingLaws.one_mul _)))))

private theorem bilateral_compose (a b c d x : Tail4) :
    QuadEquivalent
      (quadMul rationalRing (quadMul rationalRing c
        (quadMul rationalRing (quadMul rationalRing a x) b)) d)
      (quadMul rationalRing (quadMul rationalRing (quadMul rationalRing c a) x)
        (quadMul rationalRing b d)) :=
  quad_trans
    (quad_mul_congr (quad_symm (quad_mul_assoc c (quadMul rationalRing a x) b)) (quad_refl d))
    (quad_trans
      (quad_mul_congr
        (quad_mul_congr (quad_symm (quad_mul_assoc c a x)) (quad_refl b)) (quad_refl d))
      (quad_mul_assoc (quadMul rationalRing (quadMul rationalRing c a) x) b d))

/-- The existing six-coordinate embedding respects signed homogeneous representatives. -/
theorem feature6_respects_equivalent {p q : PythSpinor} (h : p.Equivalent q) :
    (feature6 p).Equivalent (feature6 q) :=
  encode4_congr (rationalRingLaws.refl _) (rationalRingLaws.refl _) (spin4_equivalent h)

/-- The coordinate action is well defined under represented input and factor equivalence. -/
theorem act6_respects_equivalent {a a' b b' : PythSpinor} {u v : Feature6}
    (ha : a.Equivalent a') (hb : b.Equivalent b') (hu : u.Equivalent v) :
    (act6 a b u).Equivalent (act6 a' b' v) :=
  have right := quad_trans (quad_symm (spin4_conj b))
    (quad_trans (quad_conj_congr (spin4_equivalent hb)) (spin4_conj b'))
  encode4_congr hu.left hu.right.left
    (quad_mul_congr
      (quad_mul_congr (spin4_equivalent ha) (decode4_congr hu)) right)

/-- The actual six-coordinate operation intertwines every certified bilateral spinor action. -/
theorem act6_feature6 (a b p : PythSpinor) :
    (act6 a b (feature6 p)).Equivalent (feature6 ((a.mul p).mul b.conj)) :=
  let front := CoordinatePair.of RationalSpinorGram.half RationalSpinorGram.half
  let A := spin4 a
  let P := spin4 p
  let B := spin4 b.conj
  let decoded := decode4 (feature6 p)
  let left := quadMul rationalRing (quadMul rationalRing A decoded) B
  let middle := quadMul rationalRing (quadMul rationalRing A P) B
  let product := quadMul rationalRing (spin4 (a.mul p)) B
  let right := spin4 ((a.mul p).mul b.conj)
  have decode : QuadEquivalent left middle :=
    quad_mul_congr
      (a := quadMul rationalRing A decoded) (b := quadMul rationalRing A P) (c := B) (d := B)
      (quad_mul_congr (a := A) (b := A) (c := decoded) (d := P)
        (quad_refl A) (decode4_feature6 p)) (quad_refl B)
  have multiply : QuadEquivalent middle product :=
    quad_mul_congr (a := quadMul rationalRing A P) (b := spin4 (a.mul p)) (c := B) (d := B)
      (spin4_mul a p) (quad_refl B)
  have finish : QuadEquivalent product right := spin4_mul (a.mul p) b.conj
  have tail : QuadEquivalent left right :=
    quad_trans (a := left) (b := middle) (c := right) decode
      (quad_trans (a := middle) (b := product) (c := right) multiply finish)
  have encoded : (encode4 front left).Equivalent (encode4 front right) :=
    encode4_congr (s := front) (t := front) (u := left) (v := right)
      (rationalRingLaws.refl RationalSpinorGram.half)
      (rationalRingLaws.refl RationalSpinorGram.half) tail
  have leftView : Eq (act6 a b (feature6 p)) (encode4 front left) :=
    act6_view a b (feature6 p)
  have rightView : Eq (feature6 ((a.mul p).mul b.conj)) (encode4 front right) :=
    feature6_view ((a.mul p).mul b.conj)
  Eq.subst (motive := fun x : Feature6 => x.Equivalent (feature6 ((a.mul p).mul b.conj)))
    leftView.symm
    (Eq.subst (motive := fun y : Feature6 => (encode4 front left).Equivalent y)
      rightView.symm encoded)

/-- Bilateral action preserves the unchanged dot on arbitrary six-coordinate inputs. -/
theorem dot6_act6 (a b : PythSpinor) (u v : Feature6) :
    (dot6 (act6 a b u) (act6 a b v)).Equivalent (dot6 u v) :=
  rationalRingLaws.trans
    (dot6_encode4 u.pair01 v.pair01
      (quadMul rationalRing (quadMul rationalRing (spin4 a) (decode4 u)) (spin4 b.conj))
      (quadMul rationalRing (quadMul rationalRing (spin4 a) (decode4 v)) (spin4 b.conj)))
    (rationalRingLaws.trans
      (rationalRingLaws.add_congr (rationalRingLaws.refl _)
        (rationalRingLaws.mul_congr (rationalRingLaws.refl _)
          (bilateral_dot a b (decode4 u) (decode4 v))))
      (rationalRingLaws.symm (dot6_decode4 u v)))

/-- First (a,b), then (c,d): both factor products have the same chronological order. -/
theorem act6_composition (a b c d : PythSpinor) (u : Feature6) :
    (act6 c d (act6 a b u)).Equivalent (act6 (c.mul a) (d.mul b) u) :=
  have inner := quad_mul_congr
    (quad_mul_congr (quad_refl (spin4 c)) (decode4_act6 a b u)) (quad_refl (spin4 d.conj))
  have right := quad_trans
    (quad_mul_congr (quad_symm (spin4_conj b)) (quad_symm (spin4_conj d)))
    (quad_trans (quad_symm (quad_conj_mul (spin4 d) (spin4 b)))
      (quad_trans (quad_conj_congr (spin4_mul d b)) (spin4_conj (d.mul b))))
  have factors := quad_mul_congr
    (quad_mul_congr (spin4_mul c a) (quad_refl (decode4 u))) right
  encode4_congr (rationalRingLaws.refl _) (rationalRingLaws.refl _)
    (quad_trans inner (quad_trans
      (bilateral_compose (spin4 a) (spin4 b.conj) (spin4 c) (spin4 d.conj) (decode4 u)) factors))

/-- Dot preservation is consumed by the existing all-size signed energy interface. -/
theorem act6_energy_invariant (a b : PythSpinor) (u : Nat → Feature6)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w (fun i j => dot6 (act6 a b (u i)) (act6 a b (u j))) n).Equivalent
      (RationalFiniteGramEnergy.energy w (fun i j => dot6 (u i) (u j)) n) :=
  RationalFiniteGramEnergy.energy_congr w _ _ (fun i j => dot6_act6 a b (u i) (u j)) n

/-- Acted spinor features retain the existing square certificate, including empty and repeated families. -/
theorem act6_feature_energy_squares (a b : PythSpinor) (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    (RationalFiniteGramEnergy.energy w
      (fun i j => dot6 (act6 a b (feature6 (p i))) (act6 a b (feature6 (p j)))) n).Equivalent
      (RationalSpinorGram.squareCertificate p w n) :=
  rationalRingLaws.trans (act6_energy_invariant a b (fun i => feature6 (p i)) w n)
    (feature_energy_squares p w n)

/-- No weight sign, sample distinctness or positive-size assumption is introduced. -/
theorem act6_feature_energy_nonnegative (a b : PythSpinor) (p : Nat → PythSpinor)
    (w : Nat → FiniteRatio) (n : Nat) :
    FiniteRatio.zero.Le (RationalFiniteGramEnergy.energy w
      (fun i j => dot6 (act6 a b (feature6 (p i))) (act6 a b (feature6 (p j)))) n) :=
  have total := act6_energy_invariant a b (fun i => feature6 (p i)) w n
  (IntRatio.le_congr (IntRatio.equivalent_refl FiniteRatio.zero.toRatio) total).mpr
    (feature_energy_nonnegative p w n)


private theorem quad_one_mul (v : Tail4) :
    QuadEquivalent (quadMul rationalRing (spin4 PythSpinor.one) v) v :=
  let vars := quadVars v (Variables.nil rationalRing)
  let V := exprQuad 0
  let E := CoordinatePair.of (CoordinatePair.of Expr.one Expr.zero)
    (CoordinatePair.of Expr.zero Expr.zero)
  quad_certificate vars (quadMul exprOps E V) V rfl rfl rfl rfl

private theorem quad_mul_one (v : Tail4) :
    QuadEquivalent (quadMul rationalRing v (spin4 PythSpinor.one)) v :=
  let vars := quadVars v (Variables.nil rationalRing)
  let V := exprQuad 0
  let E := CoordinatePair.of (CoordinatePair.of Expr.one Expr.zero)
    (CoordinatePair.of Expr.zero Expr.zero)
  quad_certificate vars (quadMul exprOps V E) V rfl rfl rfl rfl

/-- The identity factors fix every represented six-coordinate input. -/
theorem act6_identity (u : Feature6) :
    (act6 PythSpinor.one PythSpinor.one u).Equivalent u :=
  have fixed := quad_trans
    (quad_mul_congr (quad_one_mul (decode4 u)) (quad_refl (spin4 PythSpinor.one)))
    (quad_mul_one (decode4 u))
  equivalent_trans
    (encode4_congr (rationalRingLaws.refl _) (rationalRingLaws.refl _) fixed)
    (encode4_decode4 u)

end Omega.LagrangeSchur.RationalSpinorFeatureSix
