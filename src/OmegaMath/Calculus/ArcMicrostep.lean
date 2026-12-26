/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Jet2
public import OmegaMath.Algebra.Quaternion.OverRing

/-!
Omega original.

Quaternions whose coordinates are second-order jets, and the arc step `1 + ηv - ½η²N(v)` along a
pure direction `v`. Modulo `η³` it has squared norm one, and it is the only solution of
`q (1 - ½ηv) = 1 + ½ηv`. Everything holds over every commutative ring that contains one half.
-/

noncomputable section

@[expose] public section

namespace Omega.Calculus.ArcMicrostep

open Polynomial (Variables Expr e0 e1 balance prove)
open RingQuaternion (scale normSq conj)

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- A quaternion whose coordinates are second-order jets in `η`. -/
abbrev JetQuaternion (A : Type) : Type := RingQuaternion (RingJet2 A)

/-- Equality of jet quaternions: all three coefficients of all four coordinates agree. -/
def Equivalent (a b : JetQuaternion A) : Prop :=
  RingQuaternion.Equivalent (RingJet2.ring r) a b

/-- The Hamilton product of jet quaternions, with every term from `η³` on dropped. -/
def mul (a b : JetQuaternion A) : JetQuaternion A := RingQuaternion.mul (RingJet2.ring r) a b

/-- The jet quaternion one. -/
def one : JetQuaternion A := RingQuaternion.one (RingJet2.ring r)

/-- A quaternion as a jet quaternion without higher coefficients. -/
def lift (a : RingQuaternion A) : JetQuaternion A :=
  ⟨RingJet2.const r a.w, RingJet2.const r a.x, RingJet2.const r a.y, RingJet2.const r a.z⟩

/-- The jet quaternion `1 + kηv + cη²`. -/
def curve (k c : A) (v : RingQuaternion A) : JetQuaternion A :=
  let J := RingJet2.ring r
  let η := RingJet2.eta r
  RingQuaternion.add J (RingQuaternion.one J)
    (RingQuaternion.add J (scale J (J.mul (RingJet2.const r k) η) (lift r v))
      (RingQuaternion.scalar J (J.mul (RingJet2.const r c) (J.mul η η))))

/-- The jet quaternion `1 + kηv`. -/
def line (k : A) (v : RingQuaternion A) : JetQuaternion A := curve r k r.zero v

/-- The arc step `1 + ηv - ½η²N(v)`, where `half` stands for one half. -/
def arc (half : A) (v : RingQuaternion A) : JetQuaternion A :=
  curve r r.one (r.neg (r.mul half (normSq r v))) v

variable {r} (law : r.Laws)
include law

private theorem jetLaws : (RingJet2.ring r).Laws := RingJet2.ringLaws law

private theorem jetProve (vars : Variables A) (a b : RingJet2 Expr)
    (h₀ : Eq (balance a.j0 b.j0) (balance b.j0 a.j0))
    (h₁ : Eq (balance a.j1 b.j1) (balance b.j1 a.j1))
    (h₂ : Eq (balance a.j2 b.j2) (balance b.j2 a.j2)) :
    RingJet2.Equivalent r
      ⟨Polynomial.eval r vars a.j0, Polynomial.eval r vars a.j1, Polynomial.eval r vars a.j2⟩
      ⟨Polynomial.eval r vars b.j0, Polynomial.eval r vars b.j1, Polynomial.eval r vars b.j2⟩ :=
  And.intro (prove r law vars a.j0 b.j0 h₀)
    (And.intro (prove r law vars a.j1 b.j1 h₁) (prove r law vars a.j2 b.j2 h₂))

/-- Every jet quaternion equals itself. -/
theorem equivalent_refl (a : JetQuaternion A) : Equivalent r a a :=
  RingQuaternion.refl (jetLaws law) a

/-- Equality of jet quaternions is symmetric. -/
theorem equivalent_symm {a b : JetQuaternion A} (h : Equivalent r a b) : Equivalent r b a :=
  RingQuaternion.symm (jetLaws law) h

/-- Equality of jet quaternions is transitive. -/
theorem equivalent_trans {a b c : JetQuaternion A} (h : Equivalent r a b) (k : Equivalent r b c) :
    Equivalent r a c := RingQuaternion.trans (jetLaws law) h k

/-- A product of jet quaternions depends only on the values of its factors. -/
theorem mul_congr {a b c d : JetQuaternion A} (h : Equivalent r a b) (k : Equivalent r c d) :
    Equivalent r (mul r a c) (mul r b d) := RingQuaternion.mul_congr (jetLaws law) h k

private theorem const_congr {a b : A} (h : r.eqv a b) :
    RingJet2.Equivalent r (RingJet2.const r a) (RingJet2.const r b) :=
  And.intro h (And.intro (law.refl r.zero) (law.refl r.zero))

/-- The curve depends only on the values of its two coefficients and its direction. -/
theorem curve_congr {k k' c c' : A} {v v' : RingQuaternion A} (hk : r.eqv k k')
    (hc : r.eqv c c') (hv : RingQuaternion.Equivalent r v v') :
    Equivalent r (curve r k c v) (curve r k' c' v') :=
  let J := RingJet2.ring r
  let L := jetLaws law
  let η := RingJet2.eta r
  RingQuaternion.add_congr L (RingQuaternion.refl L (RingQuaternion.one J))
    (RingQuaternion.add_congr L
      (RingQuaternion.scale_congr L (L.mul_congr (const_congr law hk) (L.refl η))
        (And.intro (const_congr law hv.left) (And.intro (const_congr law hv.right.left)
          (And.intro (const_congr law hv.right.right.left)
            (const_congr law hv.right.right.right)))))
      (RingQuaternion.scalar_congr L
        (L.mul_congr (const_congr law hc) (L.refl (J.mul η η)))))

private def symbols (n : Nat) : RingQuaternion Expr := RingQuaternion.variables n

/-- The squared norm of `1 + ηv + cη²` is `1 + 2wη + (2c + N(v))η²`, where `w` is the real
coordinate of `v`. -/
theorem curve_normSq (c : A) (v : RingQuaternion A) :
    (RingJet2.ring r).eqv (normSq (RingJet2.ring r) (curve r r.one c v))
      ⟨r.one, r.add v.w v.w, r.add (r.add c c) (normSq r v)⟩ :=
  let e := RingQuaternion.exprRing
  let V := symbols Nat.zero.succ
  jetProve law (Variables.cons c (RingQuaternion.values v (Variables.nil r)))
    (normSq (RingJet2.ring e) (curve e .one e0 V))
    ⟨.one, e.add V.w V.w, e.add (e.add e0 e0) (normSq e V)⟩ rfl rfl rfl

/-- The product of `q = 1 + ηv + cη²` with its conjugate is one modulo `η³` exactly when twice
the real coordinate of `v` is zero and `2c = -N(v)`. -/
theorem curve_unit_iff (c : A) (v : RingQuaternion A) :
    let q := curve r r.one c v
    Iff (Equivalent r (mul r q (conj (RingJet2.ring r) q)) (one r))
      (And (r.eqv (r.add v.w v.w) r.zero) (r.eqv (r.add (r.add c c) (normSq r v)) r.zero)) :=
  let J := RingJet2.ring r
  let L := jetLaws law
  let q := curve r r.one c v
  have product := RingQuaternion.mul_conj_self L q
  have norm := curve_normSq law c v
  Iff.intro
    (fun h =>
      have unit : J.eqv (normSq J q) J.one :=
        (RingQuaternion.scalar_equivalent_iff L).mp
          (RingQuaternion.trans L (RingQuaternion.symm L product) h)
      have flat := L.trans (L.symm norm) unit
      And.intro flat.right.left flat.right.right)
    (fun h => RingQuaternion.trans L product (RingQuaternion.scalar_congr L
      (L.trans norm (And.intro (law.refl r.one) (And.intro h.left h.right)))))

private theorem pure_form {v : RingQuaternion A} (pure : RingQuaternion.Pure r v) :
    RingQuaternion.Equivalent r v ⟨r.zero, v.x, v.y, v.z⟩ :=
  And.intro pure (And.intro (law.refl v.x) (And.intro (law.refl v.y) (law.refl v.z)))

private theorem double_half {half : A} (hHalf : r.eqv (r.add half half) r.one) (n : A) :
    r.eqv (r.add (r.add (r.neg (r.mul half n)) (r.neg (r.mul half n))) n) r.zero :=
  let vars := Variables.cons half (Variables.cons n (Variables.nil r))
  let m := (e0.mul e1).neg
  law.trans (prove r law vars ((m.add m).add e1)
      (((Expr.one).sub (e0.add e0)).mul e1) rfl)
    (law.trans (law.mul_congr (law.trans (law.sub_congr (law.refl r.one) hHalf)
      (law.add_neg r.one)) (law.refl n)) (law.zero_mul n))

/-- For a pure `v`, the arc step `q = 1 + ηv - ½η²N(v)` satisfies `q q* = 1` modulo `η³`. -/
theorem arc_mul_conj {half : A} (hHalf : r.eqv (r.add half half) r.one) {v : RingQuaternion A}
    (pure : RingQuaternion.Pure r v) :
    Equivalent r (mul r (arc r half v) (conj (RingJet2.ring r) (arc r half v))) (one r) :=
  (curve_unit_iff law (r.neg (r.mul half (normSq r v))) v).mpr
    (And.intro (law.trans (law.add_congr pure pure) (law.add_zero r.zero))
      (double_half law hHalf (normSq r v)))

/-- For every `v`, the coefficient `-½N(v)` of `η²` is the only one for which `1 + ηv + cη²` can
have squared norm one modulo `η³`. -/
theorem arc_coefficient_unique {half : A} (hHalf : r.eqv (r.add half half) r.one) (c : A)
    (v : RingQuaternion A)
    (unit : Equivalent r (mul r (curve r r.one c v)
      (conj (RingJet2.ring r) (curve r r.one c v))) (one r)) :
    r.eqv c (r.neg (r.mul half (normSq r v))) :=
  let n := normSq r v
  have h := ((curve_unit_iff law c v).mp unit).right
  let vars := Variables.cons half (Variables.cons c (Variables.cons n (Variables.nil r)))
  let e2 := Expr.var Nat.zero.succ.succ
  law.trans (law.symm (law.one_mul c)) (law.trans (law.mul_congr (law.symm hHalf) (law.refl c))
    (law.trans (prove r law vars ((e0.add e0).mul e1)
        ((e0.mul ((e1.add e1).add e2)).add (e0.mul e2).neg) rfl)
      (law.trans (law.add_congr (law.trans (law.mul_congr (law.refl half) h) (law.mul_zero half))
        (law.refl _)) (law.zero_add _))))

/-! ### The Cayley form -/

private def pureSymbols : RingQuaternion Expr :=
  ⟨.zero, .var Nat.zero.succ, .var Nat.zero.succ.succ, .var Nat.zero.succ.succ.succ⟩

private theorem jetCertify (vars : Variables A) (a b : JetQuaternion Expr)
    (w₀ : Eq (balance a.w.j0 b.w.j0) (balance b.w.j0 a.w.j0))
    (w₁ : Eq (balance a.w.j1 b.w.j1) (balance b.w.j1 a.w.j1))
    (w₂ : Eq (balance a.w.j2 b.w.j2) (balance b.w.j2 a.w.j2))
    (x₀ : Eq (balance a.x.j0 b.x.j0) (balance b.x.j0 a.x.j0))
    (x₁ : Eq (balance a.x.j1 b.x.j1) (balance b.x.j1 a.x.j1))
    (x₂ : Eq (balance a.x.j2 b.x.j2) (balance b.x.j2 a.x.j2))
    (y₀ : Eq (balance a.y.j0 b.y.j0) (balance b.y.j0 a.y.j0))
    (y₁ : Eq (balance a.y.j1 b.y.j1) (balance b.y.j1 a.y.j1))
    (y₂ : Eq (balance a.y.j2 b.y.j2) (balance b.y.j2 a.y.j2))
    (z₀ : Eq (balance a.z.j0 b.z.j0) (balance b.z.j0 a.z.j0))
    (z₁ : Eq (balance a.z.j1 b.z.j1) (balance b.z.j1 a.z.j1))
    (z₂ : Eq (balance a.z.j2 b.z.j2) (balance b.z.j2 a.z.j2)) :
    let value (t : RingJet2 Expr) : RingJet2 A :=
      ⟨Polynomial.eval r vars t.j0, Polynomial.eval r vars t.j1, Polynomial.eval r vars t.j2⟩
    Equivalent r ⟨value a.w, value a.x, value a.y, value a.z⟩
      ⟨value b.w, value b.x, value b.y, value b.z⟩ :=
  And.intro (jetProve law vars a.w b.w w₀ w₁ w₂) (And.intro (jetProve law vars a.x b.x x₀ x₁ x₂)
    (And.intro (jetProve law vars a.y b.y y₀ y₁ y₂) (jetProve law vars a.z b.z z₀ z₁ z₂)))

/-- The arc step with the coefficient one written as `h + h` and the real coordinate removed. -/
private theorem arc_form {half : A} (hHalf : r.eqv (r.add half half) r.one)
    {v : RingQuaternion A} (pure : RingQuaternion.Pure r v) :
    let u : RingQuaternion A := ⟨r.zero, v.x, v.y, v.z⟩
    let t := r.add half half
    Equivalent r (arc r half v)
      (curve r t (r.neg (r.mul (r.mul t half) (normSq r u))) u) :=
  have hv := pure_form law pure
  curve_congr law (law.symm hHalf)
    (law.neg_congr (law.mul_congr
      (law.symm (law.trans (law.mul_congr hHalf (law.refl half)) (law.one_mul half)))
      (RingQuaternion.normSq_congr law hv))) hv

/-- For a pure `v`, the arc step `q = 1 + ηv - ½η²N(v)` satisfies `q (1 - ½ηv) = 1 + ½ηv` and
`(1 - ½ηv) q = 1 + ½ηv` modulo `η³`. -/
theorem arc_cayley {half : A} (hHalf : r.eqv (r.add half half) r.one) {v : RingQuaternion A}
    (pure : RingQuaternion.Pure r v) :
    And (Equivalent r (mul r (arc r half v) (line r (r.neg half) v)) (line r half v))
      (Equivalent r (mul r (line r (r.neg half) v) (arc r half v)) (line r half v)) :=
  let u : RingQuaternion A := ⟨r.zero, v.x, v.y, v.z⟩
  have hv := pure_form law pure
  have shape := arc_form law hHalf pure
  let flat (k : A) : Equivalent r (line r k v) (line r k u) :=
    curve_congr law (law.refl k) (law.refl r.zero) hv
  let e := RingQuaternion.exprRing
  let U := pureSymbols
  let vars := Variables.cons half (Variables.cons v.x (Variables.cons v.y (Variables.cons v.z
    (Variables.nil r))))
  let t := e0.add e0
  let Q := curve e t ((t.mul e0).mul (normSq e U)).neg U
  let D := line e e0.neg U
  And.intro
    (equivalent_trans law (mul_congr law shape (flat (r.neg half)))
      (equivalent_trans law
        (jetCertify law vars (mul e Q D) (line e e0 U) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl) (equivalent_symm law (flat half))))
    (equivalent_trans law (mul_congr law (flat (r.neg half)) shape)
      (equivalent_trans law
        (jetCertify law vars (mul e D Q) (line e e0 U) rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl) (equivalent_symm law (flat half))))

/-- For every `v`, the jet quaternion `1 - kηv` has a two-sided inverse modulo `η³`. -/
theorem line_inverse (k : A) (v : RingQuaternion A) :
    Exists (fun s : JetQuaternion A =>
      And (Equivalent r (mul r (line r (r.neg k) v) s) (one r))
        (Equivalent r (mul r s (line r (r.neg k) v)) (one r))) :=
  let build {B : Type} {R : B → B → Prop} (ring : CommRingOps B R) (k : B)
      (v : RingQuaternion B) : JetQuaternion B :=
    let J := RingJet2.ring ring
    let u := scale J (J.mul (RingJet2.const ring k) (RingJet2.eta ring)) (lift ring v)
    RingQuaternion.add J (line ring k v) (mul ring u u)
  let e := RingQuaternion.exprRing
  let V := symbols Nat.zero.succ
  let vars := Variables.cons k (RingQuaternion.values v (Variables.nil r))
  Exists.intro (build r k v) (And.intro
    (jetCertify law vars (mul e (line e e0.neg V) (build e e0 V)) (one e)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (jetCertify law vars (mul e (build e e0 V) (line e e0.neg V)) (one e)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

/-- For a pure `v`, a jet quaternion `q` satisfies `q (1 - ½ηv) = 1 + ½ηv` modulo `η³` exactly
when it is the arc step `1 + ηv - ½η²N(v)`. -/
theorem arc_unique {half : A} (hHalf : r.eqv (r.add half half) r.one) {v : RingQuaternion A}
    (pure : RingQuaternion.Pure r v) (q : JetQuaternion A) :
    Iff (Equivalent r (mul r q (line r (r.neg half) v)) (line r half v))
      (Equivalent r q (arc r half v)) :=
  let L := jetLaws law
  let d := line r (r.neg half) v
  have solved := (arc_cayley law hHalf pure).left
  Iff.intro
    (fun h => (line_inverse law half v).elim (fun s hs =>
      have strip (x : JetQuaternion A) : Equivalent r (mul r (mul r x d) s) x :=
        equivalent_trans law (RingQuaternion.mul_assoc L x d s)
          (equivalent_trans law (mul_congr law (equivalent_refl law x) hs.left)
            (RingQuaternion.mul_one L x))
      equivalent_trans law (equivalent_symm law (strip q))
        (equivalent_trans law (mul_congr law
          (equivalent_trans law h (equivalent_symm law solved)) (equivalent_refl law s))
          (strip (arc r half v)))))
    (fun h => equivalent_trans law (mul_congr law h (equivalent_refl law d)) solved)

/-- For a pure `v` and any start `x₀`, the point `x₀ (1 + ηv - ½η²N(v))` has the squared norm of
`x₀` modulo `η³`. -/
theorem arc_step_normSq {half : A} (hHalf : r.eqv (r.add half half) r.one)
    (x₀ : RingQuaternion A) {v : RingQuaternion A} (pure : RingQuaternion.Pure r v) :
    (RingJet2.ring r).eqv (normSq (RingJet2.ring r) (mul r (lift r x₀) (arc r half v)))
      (RingJet2.const r (normSq r x₀)) :=
  let J := RingJet2.ring r
  let L := jetLaws law
  let q := arc r half v
  let e := RingQuaternion.exprRing
  let V := symbols Nat.zero
  have unit : J.eqv (normSq J q) J.one :=
    (RingQuaternion.scalar_equivalent_iff L).mp
      (RingQuaternion.trans L (RingQuaternion.symm L (RingQuaternion.mul_conj_self L q))
        (arc_mul_conj law hHalf pure))
  have base : J.eqv (normSq J (lift r x₀)) (RingJet2.const r (normSq r x₀)) :=
    jetProve law (RingQuaternion.values x₀ (Variables.nil r))
      (normSq (RingJet2.ring e) (lift e V)) (RingJet2.const e (normSq e V)) rfl rfl rfl
  L.trans (RingQuaternion.normSq_mul L (lift r x₀) q)
    (L.trans (L.mul_congr base unit) (L.mul_one _))

/-- For a pure `v` and any start `x₀`, the point `x = x₀ (1 + ηv - ½η²N(v))` satisfies
`x x* = N(x₀)` modulo `η³`. -/
theorem arc_step_mul_conj {half : A} (hHalf : r.eqv (r.add half half) r.one)
    (x₀ : RingQuaternion A) {v : RingQuaternion A} (pure : RingQuaternion.Pure r v) :
    let x := mul r (lift r x₀) (arc r half v)
    Equivalent r (mul r x (conj (RingJet2.ring r) x))
      (RingQuaternion.scalar (RingJet2.ring r) (RingJet2.const r (normSq r x₀))) :=
  let L := jetLaws law
  RingQuaternion.trans L (RingQuaternion.mul_conj_self L _)
    (RingQuaternion.scalar_congr L (arc_step_normSq law hHalf x₀ pure))

/-- For a pure `v`, the point `x = x₀ (1 + ηv - ½η²N(v))` satisfies `x x* = 1` modulo `η³` exactly
when the start `x₀` has squared norm one. -/
theorem arc_step_unit_iff {half : A} (hHalf : r.eqv (r.add half half) r.one)
    (x₀ : RingQuaternion A) {v : RingQuaternion A} (pure : RingQuaternion.Pure r v) :
    let x := mul r (lift r x₀) (arc r half v)
    Iff (Equivalent r (mul r x (conj (RingJet2.ring r) x)) (one r)) (r.eqv (normSq r x₀) r.one) :=
  let L := jetLaws law
  have h := arc_step_mul_conj law hHalf x₀ pure
  Iff.intro
    (fun g => ((RingQuaternion.scalar_equivalent_iff L).mp
      (RingQuaternion.trans L (RingQuaternion.symm L h) g)).left)
    (fun g => RingQuaternion.trans L h (RingQuaternion.scalar_congr L (const_congr law g)))

omit law

/-- For a rational start `x₀` with `x₀ x₀* = 1` and a pure rational direction `v`, the point
`x = x₀ (1 + ηv - ½η²N(v))` satisfies `x x* = 1` modulo `η³`. -/
theorem rational_arc_step {x₀ v : RingQuaternion FiniteRatio}
    (unit : RingQuaternion.Equivalent rationalRing
      (RingQuaternion.mul rationalRing x₀ (conj rationalRing x₀))
      (RingQuaternion.one rationalRing))
    (pure : RingQuaternion.Pure rationalRing v) :
    let R := rationalRing
    let half : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
    let x := mul R (lift R x₀) (arc R half v)
    Equivalent R (mul R x (conj (RingJet2.ring R) x)) (one R) :=
  let law := rationalRingLaws
  have norm := (RingQuaternion.scalar_equivalent_iff law).mp
    (RingQuaternion.trans law (RingQuaternion.symm law (RingQuaternion.mul_conj_self law x₀)) unit)
  (arc_step_unit_iff law (half := ⟨Int.one, Nat.zero.succ⟩) Omega.rfl x₀ pure).mpr norm

/-- Over the finite ratios one half exists, so for a pure rational direction `v` the arc step has
squared norm one modulo `η³` and is the only solution of `q (1 - ½ηv) = 1 + ½ηv`. -/
theorem rational_arc {v : RingQuaternion FiniteRatio} (pure : RingQuaternion.Pure rationalRing v) :
    let R := rationalRing
    let half : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
    let q := arc R half v
    And (Equivalent R (mul R q (conj (RingJet2.ring R) q)) (one R))
      (∀ p, Iff (Equivalent R (mul R p (line R (R.neg half) v)) (line R half v))
        (Equivalent R p q)) :=
  let law := rationalRingLaws
  have hHalf : FiniteRatio.Equivalent
      (FiniteRatio.add ⟨Int.one, Nat.zero.succ⟩ ⟨Int.one, Nat.zero.succ⟩) FiniteRatio.one :=
    Omega.rfl
  And.intro (arc_mul_conj law hHalf pure) (arc_unique law hHalf pure)

end Omega.Calculus.ArcMicrostep
