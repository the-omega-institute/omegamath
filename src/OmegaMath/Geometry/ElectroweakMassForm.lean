/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Qubit
public import OmegaMath.Matrix.GramDeterminant

/-!
Omega original. AXIOM-Ω §11, gauge (iii)–(iv). The clock is i, so the
ordered spatial basis for the connection is (j,k,i). A nonzero minor gives
rank three in a domain. Generation of the kernel over the coefficient ring
and a basis change over that ring require separate unit hypotheses.
-/

noncomputable section
@[expose] public section

namespace Omega.Electroweak
open Polynomial
open Qubit (Vector)
open RingQuaternion (Equiv mul one conj scalar)

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def clock (c s : A) : RingQuaternion A := ⟨c, s, r.zero, r.zero⟩
def action (a t q : RingQuaternion A) := mul r (mul r a q) t

/-- The tangent vector ξ − y i at 1. -/
def motion (ξ : Vector A) (y : A) : RingQuaternion A :=
  ⟨r.zero, r.sub ξ.z y, ξ.x, ξ.y⟩

variable {r} (law : r.Laws)
include law

theorem stabilizer (a t : RingQuaternion A) :
    Iff (Equiv r (action r a t (one r)) (one r)) (Equiv r (mul r a t) (one r)) :=
  have h := RingQuaternion.mul_congr law (RingQuaternion.mul_one law a) (RingQuaternion.refl law t)
  Iff.intro (RingQuaternion.trans law (RingQuaternion.symm law h)) (RingQuaternion.trans law h)

theorem diagonal (a : RingQuaternion A) (c s : A) (unit : r.eqv (r.add (r.square c) (r.square s)) r.one) :
    let t := clock r c s
    Iff (Equiv r (action r a t (one r)) (one r)) (Equiv r a (conj r t)) :=
  let t := clock r c s
  let b := conj r t
  have n := law.trans (prove r law (.cons c (.cons s (.nil r)))
    (RingQuaternion.normSq exprRing (clock exprRing e0 e1)) (e0.square.add e1.square) rfl) unit
  have right := RingQuaternion.trans law (RingQuaternion.mul_conj_self law t)
    (RingQuaternion.scalar_congr law n)
  have left := RingQuaternion.trans law (RingQuaternion.conj_mul_self law t)
    (RingQuaternion.scalar_congr law n)
  Iff.intro (fun h =>
    have h₁ := RingQuaternion.mul_congr law ((stabilizer law a t).mp h) (RingQuaternion.refl law b)
    have h₂ := RingQuaternion.trans law (RingQuaternion.mul_assoc law a t b)
      (RingQuaternion.trans law (RingQuaternion.mul_congr law (RingQuaternion.refl law a) right)
        (RingQuaternion.mul_one law a))
    RingQuaternion.trans law (RingQuaternion.symm law h₂)
      (RingQuaternion.trans law h₁ (RingQuaternion.one_mul law b)))
    (fun h => (stabilizer law a t).mpr (RingQuaternion.trans law
      (RingQuaternion.mul_congr law h (RingQuaternion.refl law t)) left))

private theorem sub_zero (a b : A) : Iff (r.eqv (r.sub a b) r.zero) (r.eqv a b) :=
  Iff.intro (fun h => law.add_left_cancel (a := r.neg b)
    (law.trans (law.add_comm _ _) (law.trans h (law.symm
      (law.trans (law.add_comm _ _) (law.add_neg b))))))
    (fun h => law.trans (law.sub_congr h (law.refl b)) (law.add_neg b))

/-- The residual generator Q = T₃ + Y. -/
theorem motion_kernel (ξ : Vector A) (y : A) :
    Iff (Equiv r (motion r ξ y) (scalar r r.zero))
      (And (r.eqv ξ.x r.zero) (And (r.eqv ξ.y r.zero) (r.eqv ξ.z y))) :=
  Iff.intro (fun h => ⟨h.right.right.left, h.right.right.right, (sub_zero law _ _).mp h.right.left⟩)
    (fun h => ⟨law.refl _, (sub_zero law _ _).mpr h.right.right, h.left, h.right.left⟩)

omit law
variable (r)

/-- The four slots of a quaternion are used only as a real four-vector (W₁,W₂,W₃,B). -/
abbrev Field (A : Type) := RingQuaternion A

structure Matrix (A : Type) where
  row₁ : Field A
  row₂ : Field A
  row₃ : Field A
  row₄ : Field A

def apply (m : Matrix A) (v : Field A) : Field A :=
  let f := fun u => RingQuaternion.dot r u v
  ⟨f m.row₁, f m.row₂, f m.row₃, f m.row₄⟩

def leading (m : Matrix A) : A :=
  GramDeterminant.det3 r m.row₁.w m.row₁.x m.row₁.y m.row₂.w m.row₂.x m.row₂.y
    m.row₃.w m.row₃.x m.row₃.y

/-- Cofactor expansion along the last column. -/
def det4 (m : Matrix A) : A :=
  let a := m.row₁
  let b := m.row₂
  let c := m.row₃
  let d := m.row₄
  let term := fun (k : A) (x y z : Field A) =>
    r.mul k (GramDeterminant.det3 r x.w x.x x.y y.w y.x y.y z.w z.x z.y)
  r.add (r.sub (term d.z a b c) (term c.z a b d)) (r.sub (term b.z a c d) (term a.z b c d))

def shifted (l : A) (m : Matrix A) : Matrix A :=
  let sub := RingQuaternion.sub r
  let o := r.zero
  ⟨sub ⟨l,o,o,o⟩ m.row₁, sub ⟨o,l,o,o⟩ m.row₂, sub ⟨o,o,l,o⟩ m.row₃, sub ⟨o,o,o,l⟩ m.row₄⟩

def zMassSq (g h : A) := r.add (r.square g) (r.square h)
def neutral (g h : A) (v : Field A) := r.sub (r.mul g v.y) (r.mul h v.z)
def charged (v : Field A) := r.add (r.square v.w) (r.square v.x)
def derivative (g h : A) (v : Field A) :=
  motion r ⟨r.mul g v.w, r.mul g v.x, r.mul g v.y⟩ (r.mul h v.z)
def massForm (g h : A) (v : Field A) :=
  r.add (r.mul (r.square g) (charged r v)) (r.square (neutral r g h v))

def massMatrix (g h : A) : Matrix A :=
  let a := r.square g
  let b := r.neg (r.mul g h)
  let o := r.zero
  ⟨⟨a,o,o,o⟩, ⟨o,a,o,o⟩, ⟨o,o,a,b⟩, ⟨o,o,b,r.square h⟩⟩

def e₁ : Field A := ⟨r.one, r.zero, r.zero, r.zero⟩
def e₂ : Field A := ⟨r.zero, r.one, r.zero, r.zero⟩
def zBoson (g h : A) : Field A := ⟨r.zero, r.zero, g, r.neg h⟩
def photon (g h : A) : Field A := ⟨r.zero, r.zero, h, g⟩

def mass (g h : A) := apply r (massMatrix r g h)
def zero : Field A := scalar r r.zero

private def vars (g h : A) (tail : Variables A) := Variables.cons g (.cons h tail)
private def V := RingQuaternion.variables Nat.zero.succ.succ

open RingQuaternion (dot scale certify values)

variable {r}
include law

theorem derivative_norm (g h : A) (v : Field A) :
    r.eqv (RingQuaternion.normSq r (derivative r g h v)) (massForm r g h v) :=
  let e := exprRing
  prove r law (vars g h (values v (.nil r))) (RingQuaternion.normSq e (derivative e e0 e1 V))
    (massForm e e0 e1 V) rfl

theorem gram (g h : A) (u v : Field A) :
    r.eqv (dot r u (mass r g h v)) (dot r (derivative r g h u) (derivative r g h v)) :=
  let e := exprRing
  let w := RingQuaternion.variables Nat.zero.succ.succ.succ.succ.succ.succ
  prove r law (vars g h (values u (values v (.nil r)))) (dot e V (mass e e0 e1 w))
    (dot e (derivative e e0 e1 V) (derivative e e0 e1 w)) rfl

theorem symmetric (g h : A) (u v : Field A) :
    r.eqv (dot r u (mass r g h v)) (dot r v (mass r g h u)) :=
  law.trans (gram law g h u v) (law.trans (RingQuaternion.dot_comm law _ _) (law.symm (gram law g h v u)))

theorem quadratic (g h : A) (v : Field A) : r.eqv (dot r v (mass r g h v)) (massForm r g h v) :=
  law.trans (gram law g h v v) (derivative_norm law g h v)

theorem charged_one (g h : A) :
    Equiv r (mass r g h (e₁ r)) (scale r (r.square g) (e₁ r)) :=
  let e := exprRing
  certify law (vars g h (.nil r)) (mass e e0 e1 (e₁ e))
    (scale e (e.square e0) (e₁ e)) rfl rfl rfl rfl

theorem charged_two (g h : A) :
    Equiv r (mass r g h (e₂ r)) (scale r (r.square g) (e₂ r)) :=
  let e := exprRing
  certify law (vars g h (.nil r)) (mass e e0 e1 (e₂ e))
    (scale e (e.square e0) (e₂ e)) rfl rfl rfl rfl

theorem neutral_eigen (g h : A) :
    Equiv r (mass r g h (zBoson r g h)) (scale r (zMassSq r g h) (zBoson r g h)) :=
  let e := exprRing
  certify law (vars g h (.nil r)) (mass e e0 e1 (zBoson e e0 e1))
    (scale e (zMassSq e e0 e1) (zBoson e e0 e1)) rfl rfl rfl rfl

theorem photon_null (g h : A) :
    Equiv r (mass r g h (photon r g h)) (zero r) :=
  let e := exprRing
  certify law (vars g h (.nil r)) (mass e e0 e1 (photon e e0 e1))
    (zero e) rfl rfl rfl rfl

theorem orthogonal (g h : A) :
    let z := zBoson r g h
    let p := photon r g h
    And (r.eqv (dot r (e₁ r) (e₂ r)) r.zero)
      (And (r.eqv (dot r (e₁ r) z) r.zero) (And (r.eqv (dot r (e₁ r) p) r.zero)
        (And (r.eqv (dot r (e₂ r) z) r.zero) (And (r.eqv (dot r (e₂ r) p) r.zero)
          (r.eqv (dot r z p) r.zero))))) :=
  let e := exprRing
  let z := zBoson e e0 e1
  let p := photon e e0 e1
  let v := vars g h (.nil r)
  ⟨prove r law v (dot e (e₁ e) (e₂ e)) .zero rfl,
    prove r law v (dot e (e₁ e) z) .zero rfl, prove r law v (dot e (e₁ e) p) .zero rfl,
    prove r law v (dot e (e₂ e) z) .zero rfl, prove r law v (dot e (e₂ e) p) .zero rfl,
    prove r law v (dot e z p) .zero rfl⟩

/-- Orthogonal resolution of every vector, with the common denominator cleared. -/
theorem decomposition (g h : A) (v : Field A) :
    let d := zMassSq r g h
    let z := zBoson r g h
    let p := photon r g h
    Equiv r (scale r d v) (RingQuaternion.add r
      (RingQuaternion.add r (scale r (r.mul d v.w) (e₁ r)) (scale r (r.mul d v.x) (e₂ r)))
      (RingQuaternion.add r (scale r (dot r z v) z) (scale r (dot r p v) p))) :=
  let e := exprRing
  let d := zMassSq e e0 e1
  let z := zBoson e e0 e1
  let p := photon e e0 e1
  certify law (vars g h (values v (.nil r))) (scale e d V) (RingQuaternion.add e
    (RingQuaternion.add e (scale e (d.mul V.w) (e₁ e)) (scale e (d.mul V.x) (e₂ e)))
    (RingQuaternion.add e (scale e (dot e z V) z) (scale e (dot e p V) p))) rfl rfl rfl rfl

theorem mass_decomposition (g h : A) (v : Field A) :
    let d := zMassSq r g h
    r.eqv (r.mul d (massForm r g h v)) (r.add (r.mul (r.mul d (r.square g)) (charged r v))
      (r.mul d (r.square (dot r (zBoson r g h) v)))) :=
  let e := exprRing
  let d := zMassSq e e0 e1
  prove r law (vars g h (values v (.nil r))) (d.mul (massForm e e0 e1 V))
    (((d.mul e0.square).mul (charged e V)).add (d.mul (dot e (zBoson e e0 e1) V).square)) rfl

/-- The matrix of eigenvectors has determinant g²+h². -/
theorem frame_det (g h : A) :
    r.eqv (det4 r ⟨e₁ r, e₂ r, zBoson r g h, photon r g h⟩) (zMassSq r g h) :=
  let e := exprRing
  prove r law (vars g h (.nil r)) (det4 e ⟨e₁ e, e₂ e, zBoson e e0 e1, photon e e0 e1⟩)
    (zMassSq e e0 e1) rfl

theorem characteristic (g h l : A) :
    r.eqv (det4 r (shifted r l (massMatrix r g h)))
      (r.mul (r.mul l (r.square (r.sub l (r.square g)))) (r.sub l (zMassSq r g h))) :=
  let e := exprRing
  prove r law (vars g h (.cons l (.nil r))) (det4 e (shifted e e2 (massMatrix e e0 e1)))
    ((e2.mul (e2.sub e0.square).square).mul (e2.sub (zMassSq e e0 e1))) rfl

theorem determinant_zero (g h : A) : r.eqv (det4 r (massMatrix r g h)) r.zero :=
  prove r law (vars g h (.nil r)) (det4 exprRing (massMatrix exprRing e0 e1)) .zero rfl

theorem leading_minor (g h : A) :
    r.eqv (leading r (massMatrix r g h)) (r.mul (r.square (r.square g)) (r.square g)) :=
  prove r law (vars g h (.nil r)) (leading exprRing (massMatrix exprRing e0 e1))
    (e0.square.square.mul e0.square) rfl

/-- For any common density scale, the charged and neutral eigenvalues satisfy
mW² (g²+h²) = mZ² g². -/
theorem weinberg (g h k : A) :
    let w := r.mul k (dot r (e₁ r) (mass r g h (e₁ r)))
    let z := r.mul k (zMassSq r g h)
    r.eqv (r.mul w (zMassSq r g h)) (r.mul z (r.square g)) :=
  let e := exprRing
  let d := zMassSq e e0 e1
  prove r law (vars g h (.cons k (.nil r))) ((e2.mul (dot e (e₁ e) (mass e e0 e1 (e₁ e)))).mul d)
    ((e2.mul d).mul e0.square) rfl

omit law
def Regular (r : CommRingOps A rel) (g : A) : Prop :=
  ∀ a : A, r.eqv (r.mul g a) r.zero → r.eqv a r.zero

include law

theorem rank_three (g h : A) (ng : Not (r.eqv g r.zero)) (reg : Regular r g) :
    And (r.eqv (det4 r (massMatrix r g h)) r.zero)
      (Not (r.eqv (leading r (massMatrix r g h)) r.zero)) :=
  have step : ∀ {x}, r.eqv (r.mul (r.square g) x) r.zero → r.eqv x r.zero :=
    fun p => reg _ (reg _ (law.trans (law.symm (law.mul_assoc _ _ _)) p))
  ⟨determinant_zero law g h, fun p =>
    have q := law.trans (law.symm (leading_minor law g h)) p
    ng (reg _ (step (step (law.trans (law.symm (law.mul_assoc _ _ _)) q))))⟩

private theorem components (g h : A) (v : Field A) :
    let n := neutral r g h v
    Equiv r (mass r g h v)
      ⟨r.mul (r.square g) v.w, r.mul (r.square g) v.x, r.mul g n, r.neg (r.mul h n)⟩ :=
  let e := exprRing
  let n := neutral e e0 e1 V
  certify law (vars g h (values v (.nil r))) (mass e e0 e1 V)
    ⟨e0.square.mul V.w, e0.square.mul V.x, e0.mul n, (e1.mul n).neg⟩ rfl rfl rfl rfl

theorem null_equations (g h : A) (v : Field A) (p : Equiv r (mass r g h v) (zero r)) :
    let n := neutral r g h v
    And (r.eqv (r.mul (r.square g) v.w) r.zero) (And (r.eqv (r.mul (r.square g) v.x) r.zero)
      (And (r.eqv (r.mul g n) r.zero) (r.eqv (r.mul h n) r.zero))) :=
  have q := RingQuaternion.trans law (RingQuaternion.symm law (components law g h v)) p
  ⟨q.left, q.right.left, q.right.right.left,
    law.trans (law.symm (law.neg_neg _)) (law.trans (law.neg_congr q.right.right.right) law.neg_zero)⟩

theorem kernel (g h : A) (reg : Regular r g) (v : Field A) :
    Iff (Equiv r (mass r g h v) (zero r))
      (And (r.eqv v.w r.zero) (And (r.eqv v.x r.zero) (r.eqv (r.mul g v.y) (r.mul h v.z)))) :=
  have step : ∀ {x}, r.eqv (r.mul (r.square g) x) r.zero → r.eqv x r.zero :=
    fun p => reg _ (reg _ (law.trans (law.symm (law.mul_assoc _ _ _)) p))
  have vanish : ∀ {x}, r.eqv x r.zero → ∀ a, r.eqv (r.mul a x) r.zero :=
    fun p a => law.trans (law.mul_congr (law.refl a) p) (law.mul_zero _)
  Iff.intro (fun p =>
    have q := null_equations law g h v p
    ⟨step q.left, step q.right.left, (sub_zero law _ _).mp (reg _ q.right.right.left)⟩)
    (fun q =>
      have n := (sub_zero law _ _).mpr q.right.right
      RingQuaternion.trans law (components law g h v)
        ⟨vanish q.left _, vanish q.right.left _, vanish n _, law.trans (law.neg_congr (vanish n _)) law.neg_zero⟩)

/-- Over a domain this is proportionality after passing to the fraction field.
Over ℤ, g=h=2 and (0,0,1,1) explain why the factor g cannot simply be dropped. -/
theorem photon_line (g h : A) (reg : Regular r g) (v : Field A)
    (p : Equiv r (mass r g h v) (zero r)) :
    Equiv r (scale r g v) (scale r v.z (photon r g h)) :=
  have q := (kernel law g h reg v).mp p
  have vanish : ∀ {x}, r.eqv x r.zero → r.eqv (r.mul g x) (r.mul v.z r.zero) :=
    fun t => law.trans (law.mul_congr (law.refl g) t)
      (law.trans (law.mul_zero _) (law.symm (law.mul_zero _)))
  ⟨vanish q.left, vanish q.right.left, law.trans q.right.right (law.mul_comm _ _), law.mul_comm _ _⟩

theorem photon_span (g h b : A) (inv : r.eqv (r.mul b g) r.one) (v : Field A)
    (p : Equiv r (mass r g h v) (zero r)) :
    Equiv r v (scale r (r.mul b v.z) (photon r g h)) :=
  have undo := fun x : A => law.trans (law.symm (law.mul_assoc b g x))
    (law.trans (law.mul_congr inv (law.refl x)) (law.one_mul x))
  have reg : Regular r g := fun a t => law.trans (law.symm (undo a))
    (law.trans (law.mul_congr (law.refl b) t) (law.mul_zero b))
  have step : ∀ {x y}, r.eqv (r.mul g x) (r.mul v.z y) → r.eqv x (r.mul (r.mul b v.z) y) :=
    fun t => law.trans (law.symm (undo _))
      (law.trans (law.mul_congr (law.refl b) t) (law.symm (law.mul_assoc _ _ _)))
  have q := photon_line law g h reg v p
  ⟨step q.left, step q.right.left, step q.right.right.left, step q.right.right.right⟩

omit law

/-- Coefficients in the order xx, yy, zz, xy, xz, yz. -/
structure Form (A : Type) where
  a : A
  b : A
  c : A
  d : A
  e : A
  f : A

variable (r)

def evalForm (q : Form A) (v : Vector A) : A :=
  let diag := Qubit.dot r ⟨q.a, q.b, q.c⟩ ⟨r.square v.x, r.square v.y, r.square v.z⟩
  let mixed := Qubit.dot r ⟨q.d, q.e, q.f⟩ ⟨r.mul v.x v.y, r.mul v.x v.z, r.mul v.y v.z⟩
  r.add diag (r.mul r.two mixed)

/-- Three integral quarter-turns, all of determinant +1. -/
def Custodial (q : Form A) : Prop :=
  ∀ x y z : A,
    let a := evalForm r q ⟨x,y,z⟩
    And (r.eqv a (evalForm r q ⟨r.neg y,x,z⟩))
      (And (r.eqv a (evalForm r q ⟨r.neg z,y,x⟩))
        (r.eqv a (evalForm r q ⟨x,r.neg z,y⟩)))

private def Q : Form Expr := ⟨e0,e1,e2,e3,e4,e5⟩
private def coeffs (q : Form A) : Variables A :=
  .cons q.a (.cons q.b (.cons q.c (.cons q.d (.cons q.e (.cons q.f (.nil r))))))

variable {r}
include law

/-- A quarter-turn changes the sign of the mixed term in its plane.
The resulting 4d=4e=4f=0 requires two applications of regularity of 2. -/
theorem rigidity (q : Form A) (inv : Custodial r q) (two : Regular r r.two) :
    And (r.eqv q.a q.b) (And (r.eqv q.a q.c)
      (And (r.eqv q.d r.zero) (And (r.eqv q.e r.zero) (r.eqv q.f r.zero)))) :=
  let v := coeffs r q
  let f := evalForm exprRing Q
  have axis := inv r.one r.zero r.zero
  have first := law.symm (prove r law v (f ⟨.one,.zero,.zero⟩) e0 rfl)
  have kill : ∀ {a b d : A}, r.eqv a b → r.eqv (r.sub a b) (r.mul r.two (r.mul r.two d)) →
      r.eqv d r.zero := fun h k => two _ (two _ (law.trans (law.symm k) ((sub_zero law _ _).mpr h)))
  let fourTimes := fun x => Expr.two.mul (Expr.two.mul x)
  ⟨law.trans (law.trans first axis.left) (prove r law v (f ⟨Expr.zero.neg,.one,.zero⟩) e1 rfl),
    law.trans (law.trans first axis.right.left) (prove r law v (f ⟨Expr.zero.neg,.zero,.one⟩) e2 rfl),
    kill (inv r.one r.one r.zero).left (prove r law v
      ((f ⟨.one,.one,.zero⟩).sub (f ⟨Expr.one.neg,.one,.zero⟩)) (fourTimes e3) rfl),
    kill (inv r.one r.zero r.one).right.left (prove r law v
      ((f ⟨.one,.zero,.one⟩).sub (f ⟨Expr.one.neg,.zero,.one⟩)) (fourTimes e4) rfl),
    kill (inv r.zero r.one r.one).right.right (prove r law v
      ((f ⟨.zero,.one,.one⟩).sub (f ⟨.zero,Expr.one.neg,.one⟩)) (fourTimes e5) rfl)⟩

theorem unique_density (q : Form A) (inv : Custodial r q) (two : Regular r r.two)
    (g h : A) (v : Field A) :
    r.eqv (evalForm r q ⟨r.mul g v.w, r.mul g v.x, neutral r g h v⟩)
      (r.mul q.a (massForm r g h v)) :=
  have p := rigidity law q inv two
  have d := p.right.right
  let a := r.mul g v.w
  let b := r.mul g v.x
  let c := neutral r g h v
  have row : ∀ {x y z u w t : A}, r.eqv x u → r.eqv y w → r.eqv z t → ∀ s : Vector A,
      r.eqv (Qubit.dot r ⟨x,y,z⟩ s) (Qubit.dot r ⟨u,w,t⟩ s) :=
    fun i j k s => law.add_congr (law.mul_congr i (law.refl s.x))
      (law.add_congr (law.mul_congr j (law.refl s.y)) (law.mul_congr k (law.refl s.z)))
  have diag := row (law.refl q.a) (law.symm p.left) (law.symm p.right.left)
    ⟨r.square a, r.square b, r.square c⟩
  have off := row d.left d.right.left d.right.right ⟨r.mul a b, r.mul a c, r.mul b c⟩
  let e := exprRing
  let x := e0.mul V.w
  let y := e0.mul V.x
  law.trans (law.add_congr diag (law.mul_congr (law.refl r.two) off))
    (prove r law (vars g h (values v (.cons q.a (.nil r))))
      (evalForm e ⟨e6,e6,e6,.zero,.zero,.zero⟩ ⟨x,y,neutral e e0 e1 V⟩)
      (e6.mul (massForm e e0 e1 V)) rfl)

end Omega.Electroweak
