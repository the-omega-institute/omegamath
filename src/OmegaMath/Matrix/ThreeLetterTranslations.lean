/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Determinant.Perturbation

/-!
Omega original.

Right translations on the six permutations of three letters, as integer matrices of size six. Two
sums of transpositions have different characteristic polynomials. Two other combinations have equal
characteristic polynomials and equal traces of all powers, although one of them lies in the
standard part of the space and the other one in its complement.
-/

noncomputable section

@[expose] public section

namespace Omega.ThreeLetterTranslations

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate (values)
open Determinant (det expand minor each rowsFrom each_rowsFrom)

/-! ### The matrices -/

/-- The entry of a list of natural numbers at a position, zero beyond the end. -/
def entry (l : List Nat) (k : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ rest k => Nat.rec (motive := fun _ => Nat) a (fun k _ => rest k) k) l k

/-- The six permutations of the letters `0, 1, 2`, listed by their values. -/
def element (a : Nat) : Nat → Nat :=
  let p := fun x y z : Nat => List.cons x (.cons y (.cons z .nil))
  entry (List.rec (motive := fun _ => Nat → List Nat) (fun _ => .nil)
    (fun l _ rest k => Nat.rec (motive := fun _ => List Nat) l (fun k _ => rest k) k)
      (.cons (p 0 1 2) (.cons (p 0 2 1) (.cons (p 1 0 2) (.cons (p 1 2 0) (.cons (p 2 0 1)
        (.cons (p 2 1 0) .nil)))))) a)

private def both (a b : Bool) : Bool := Bool.rec .false b a

/-- The matrix of the right translation by the permutation `g`. The entry in row `a` and column `b`
is one when the permutation `a` followed on the right by `g` is `b`, and zero otherwise. -/
def translation (g a b : Nat) : Int :=
  let same := fun k => Nat.beq (element a (element g k)) (element b k)
  Bool.rec Int.zero Int.one (Bool.rec Bool.false (Bool.rec Bool.false (same 2) (same 1)) (same 0))

/-- The identity matrix as the translation by the identity permutation. -/
def one : Nat → Nat → Int := translation 0

/-- The product of two matrices of size six. -/
def times (m m' : Nat → Nat → Int) (i j : Nat) : Int :=
  Determinant.sumFrom intRing 6 0 (fun k => (m i k).mul (m' k j))

/-- The translation by the transposition of the first two letters plus twice the translation by the
transposition of the last two letters. -/
def twoSwaps (i j : Nat) : Int := (translation 2 i j).add ((Int.ofNat 2).mul (translation 1 i j))

/-- The sum of the translations by the three transpositions. -/
def threeSwaps (i j : Nat) : Int :=
  ((translation 2 i j).add (translation 1 i j)).add (translation 5 i j)

/-- Three times the projection to the standard part: twice the identity minus the translations by
the two three-cycles. -/
def projection (i j : Nat) : Int :=
  (((Int.ofNat 2).mul (one i j)).sub (translation 3 i j)).sub (translation 4 i j)

/-- Three times the matrix `X = Q (I + R)`, with the projection `Q` and the translation `R` by the
transposition of the first two letters. -/
def inside : Nat → Nat → Int := times projection (fun i j => (one i j).add (translation 2 i j))

/-- Three times the matrix `Y = 2 (I - Q)`. -/
def outside (i j : Nat) : Int :=
  ((Int.ofNat 6).mul (one i j)).sub ((Int.ofNat 2).mul (projection i j))

/-! ### Characteristic polynomials -/

private def exprRing : CommRingOps Expr Eq where
  constant := fun b => Bool.rec (.const Int.zero) (.const Int.one) b
  add := .add
  mul := .mul
  neg := Expr.neg

private def evalRow (v : Nat → Int) (w : Nat → Expr) (j : Nat) : Int := (w j).eval v

private theorem eval_expand (v : Nat → Int) (c : Nat) (l : List (Nat → Expr))
    (g : List (Nat → Expr) → Expr) (h : List (Nat → Int) → Int)
    (same : ∀ p, Eq ((g p).eval v) (h (each (evalRow v) p))) :
    Eq ((expand exprRing c g l).eval v)
      (expand intRing c h (each (evalRow v) l)) :=
  List.rec (motive := fun l => ∀ (g : List (Nat → Expr) → Expr) (h : List (Nat → Int) → Int),
      (∀ p, Eq ((g p).eval v) (h (each (evalRow v) p))) →
        Eq ((expand exprRing c g l).eval v)
          (expand intRing c h (each (evalRow v) l)))
    (fun _ _ _ => rfl)
    (fun w l ih g h same => (Expr.certify (values (.cons ((w c).eval v) (.cons ((g l).eval v)
        (.cons ((expand exprRing c (fun p => g (.cons w p)) l).eval v) .nil))))
        (((Expr.var 0).mul (.var 1)).add (Expr.var 2).neg)
        (((Expr.var 0).mul (.var 1)).sub (.var 2)) rfl).trans
      (Eq.map₂ (fun a b : Int => (((w c).eval v).mul a).sub b) (same l)
        (ih (fun p => g (.cons w p)) (fun p => h (.cons (evalRow v w) p))
          (fun p => same (.cons w p))))) l g h same

private theorem eval_minor (v : Nat → Int) (n c : Nat) (l : List (Nat → Expr)) :
    Eq ((minor exprRing n c l).eval v)
      (minor intRing n c (each (evalRow v) l)) :=
  Nat.rec (motive := fun n => ∀ (c : Nat) (l : List (Nat → Expr)),
      Eq ((minor exprRing n c l).eval v) (minor intRing n c (each (evalRow v) l)))
    (fun c l => List.casesOn (motive := fun l => Eq ((minor exprRing 0 c l).eval v)
      (minor intRing 0 c (each (evalRow v) l))) l rfl (fun _ _ => rfl))
    (fun n ih c l => eval_expand v c l (minor exprRing n c.succ) (minor intRing n c.succ)
      (ih c.succ)) n c l

private theorem eval_det (v : Nat → Int) (n : Nat) (m : Nat → Nat → Expr) (e : Expr)
    (same : Eq (det exprRing n m).normalize e.normalize) :
    Eq (det intRing n (fun i j => (m i j).eval v)) (e.eval v) :=
  (Eq.subst (motive := fun l => Eq ((det exprRing n m).eval v) (minor intRing n 0 l))
    (each_rowsFrom (evalRow v) n 0 m)
      (eval_minor v n 0 (rowsFrom n 0 m))).symm.trans (Expr.certify v _ e same)

private def x : Expr := .var 0
private def y : Expr := .var 1
private def k (n : Nat) : Expr := .const (.ofNat n)

private def pencil (m : Nat → Nat → Int) (i j : Nat) : Expr :=
  (x.mul (.const (one i j))).sub (y.mul (.const (m i j)))

/-- The characteristic polynomial of `twoSwaps` is `(x^2-9)(x^2-3)^2`, stated in homogeneous form.
  -/
theorem det_twoSwaps (s t : Int) :
    Eq (det intRing 6 (fun i j => (s.mul (one i j)).sub (t.mul (twoSwaps i j))))
      (((s.mul s).sub ((Int.ofNat 9).mul (t.mul t))).mul
        (((s.mul s).sub ((Int.ofNat 3).mul (t.mul t))).mul
          ((s.mul s).sub ((Int.ofNat 3).mul (t.mul t))))) :=
  let q := (x.mul x).sub ((k 3).mul (y.mul y))
  eval_det (values (.cons s (.cons t .nil))) 6 (pencil twoSwaps)
    (((x.mul x).sub ((k 9).mul (y.mul y))).mul (q.mul q)) rfl

/-- The characteristic polynomial of `threeSwaps` is `x^4(x^2-9)`, stated in homogeneous form. -/
theorem det_threeSwaps (s t : Int) :
    Eq (det intRing 6 (fun i j => (s.mul (one i j)).sub (t.mul (threeSwaps i j))))
      (((s.mul s).mul (s.mul s)).mul ((s.mul s).sub ((Int.ofNat 9).mul (t.mul t)))) :=
  eval_det (values (.cons s (.cons t .nil))) 6 (pencil threeSwaps)
    (((x.mul x).mul (x.mul x)).mul ((x.mul x).sub ((k 9).mul (y.mul y)))) rfl

/-- The matrices `inside` and `outside` have the same characteristic polynomial. For the matrices
`X` and `Y` it is `x^4(x-2)^2`. The homogeneous form also covers `a I + b X` and `a I + b Y`. -/
theorem det_inside_outside (s t : Int) :
    let value := ((s.mul s).mul (s.mul s)).mul
      ((s.sub ((Int.ofNat 6).mul t)).mul (s.sub ((Int.ofNat 6).mul t)))
    And (Eq (det intRing 6 (fun i j => (s.mul (one i j)).sub (t.mul (inside i j)))) value)
      (Eq (det intRing 6 (fun i j => (s.mul (one i j)).sub (t.mul (outside i j)))) value) :=
  let q := x.sub ((k 6).mul y)
  let e := ((x.mul x).mul (x.mul x)).mul (q.mul q)
  let env := values (.cons s (.cons t .nil))
  ⟨eval_det env 6 (pencil inside) e rfl, eval_det env 6 (pencil outside) e rfl⟩

/-! ### Traces of powers -/

private theorem six {motive : Nat → Prop} (h0 : motive 0) (h1 : motive 1) (h2 : motive 2)
    (h3 : motive 3) (h4 : motive 4) (h5 : motive 5) (i : Nat) (hi : Nat.lt i 6) : motive i :=
  match i with
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | .succ (.succ (.succ (.succ (.succ (.succ i))))) => False.elim (Nat.not_succ_le_zero i
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi)))))))

/-- The projection keeps `inside` and annihilates `outside`. In the scaled form the first product is
three times `inside` and the second product is zero. -/
theorem projection_times (i j : Nat) (hi : Nat.lt i 6) (hj : Nat.lt j 6) :
    And (Eq (times projection inside i j) ((Int.ofNat 3).mul (inside i j)))
      (Eq (times projection outside i j) Int.zero) :=
  six (motive := fun i => ∀ j, Nat.lt j 6 →
      And (Eq (times projection inside i j) ((Int.ofNat 3).mul (inside i j)))
        (Eq (times projection outside i j) Int.zero))
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (six ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) i hi j hj

/-- The powers of a matrix of size six, starting with the identity matrix. -/
def power (m : Nat → Nat → Int) (n : Nat) : Nat → Nat → Int :=
  Nat.rec one (fun _ p => times p m) n

/-- The power of an integer. -/
def intPower (a : Int) (n : Nat) : Int := Nat.rec Int.one (fun _ p => p.mul a) n

/-- The sum of the six diagonal entries. -/
def trace (m : Nat → Nat → Int) : Int := Determinant.sumFrom intRing 6 0 (fun i => m i i)

private def ScaledEntry (m : Nat → Nat → Int) (p q a b : Int) (i j : Nat) : Prop :=
  Eq (times (fun i k => (p.mul (one i k)).add (q.mul (m i k)))
      (fun k j => (a.mul (one k j)).add (b.mul (m k j))) i j)
    (((p.mul a).mul (one i j)).add
      (((p.mul b).add ((q.mul a).add ((Int.ofNat 6).mul (q.mul b)))).mul (m i j)))

private def Scaled (m : Nat → Nat → Int) : Prop :=
  ∀ (p q a b : Int) (i j : Nat), Nat.lt i 6 → Nat.lt j 6 → ScaledEntry m p q a b i j

private theorem scaled_entry (m : Nat → Nat → Int) (p q a b : Int) (i j : Nat)
    (same : Eq (Determinant.sumFrom exprRing 6 0 (fun l =>
        ((x.mul (.const (one i l))).add (y.mul (.const (m i l)))).mul
          (((Expr.var 2).mul (.const (one l j))).add
            ((Expr.var 3).mul (.const (m l j)))))).normalize
      (((x.mul (.var 2)).mul (.const (one i j))).add
        (((x.mul (.var 3)).add ((y.mul (.var 2)).add ((k 6).mul (y.mul (.var 3))))).mul
          (.const (m i j)))).normalize) : ScaledEntry m p q a b i j :=
  Expr.certify (values (.cons p (.cons q (.cons a (.cons b .nil))))) _ _ same

private theorem inside_scaled : Scaled inside := fun p q a b i j hi hj =>
  let c := scaled_entry inside p q a b
  six (motive := fun i => ∀ j, Nat.lt j 6 → ScaledEntry inside p q a b i j)
    (six (c 0 0 rfl) (c 0 1 rfl) (c 0 2 rfl) (c 0 3 rfl) (c 0 4 rfl) (c 0 5 rfl))
    (six (c 1 0 rfl) (c 1 1 rfl) (c 1 2 rfl) (c 1 3 rfl) (c 1 4 rfl) (c 1 5 rfl))
    (six (c 2 0 rfl) (c 2 1 rfl) (c 2 2 rfl) (c 2 3 rfl) (c 2 4 rfl) (c 2 5 rfl))
    (six (c 3 0 rfl) (c 3 1 rfl) (c 3 2 rfl) (c 3 3 rfl) (c 3 4 rfl) (c 3 5 rfl))
    (six (c 4 0 rfl) (c 4 1 rfl) (c 4 2 rfl) (c 4 3 rfl) (c 4 4 rfl) (c 4 5 rfl))
    (six (c 5 0 rfl) (c 5 1 rfl) (c 5 2 rfl) (c 5 3 rfl) (c 5 4 rfl) (c 5 5 rfl)) i hi j hj

private theorem outside_scaled : Scaled outside := fun p q a b i j hi hj =>
  let c := scaled_entry outside p q a b
  six (motive := fun i => ∀ j, Nat.lt j 6 → ScaledEntry outside p q a b i j)
    (six (c 0 0 rfl) (c 0 1 rfl) (c 0 2 rfl) (c 0 3 rfl) (c 0 4 rfl) (c 0 5 rfl))
    (six (c 1 0 rfl) (c 1 1 rfl) (c 1 2 rfl) (c 1 3 rfl) (c 1 4 rfl) (c 1 5 rfl))
    (six (c 2 0 rfl) (c 2 1 rfl) (c 2 2 rfl) (c 2 3 rfl) (c 2 4 rfl) (c 2 5 rfl))
    (six (c 3 0 rfl) (c 3 1 rfl) (c 3 2 rfl) (c 3 3 rfl) (c 3 4 rfl) (c 3 5 rfl))
    (six (c 4 0 rfl) (c 4 1 rfl) (c 4 2 rfl) (c 4 3 rfl) (c 4 4 rfl) (c 4 5 rfl))
    (six (c 5 0 rfl) (c 5 1 rfl) (c 5 2 rfl) (c 5 3 rfl) (c 5 4 rfl) (c 5 5 rfl)) i hi j hj

private theorem sum_congr (f g : Nat → Int) (h : ∀ i, Nat.lt i 6 → Eq (f i) (g i)) :
    Eq (Determinant.sumFrom intRing 6 0 f) (Determinant.sumFrom intRing 6 0 g) :=
  Eq.map₂ Int.add (h 0 (Nat.le_add_right 1 5)) (Eq.map₂ Int.add (h 1 (Nat.le_add_right 2 4))
    (Eq.map₂ Int.add (h 2 (Nat.le_add_right 3 3)) (Eq.map₂ Int.add (h 3 (Nat.le_add_right 4 2))
      (Eq.map₂ Int.add (h 4 (Nat.le_add_right 5 1)) (congrArg
        (fun t : Int => t.add Int.zero) (h 5 (Nat.le_refl 6)))))))

private theorem sum_scale (f g : Nat → Int) :
    Eq ((Int.ofNat 6).mul (Determinant.sumFrom intRing 6 0 (fun i => (f i).mul (g i))))
      (Determinant.sumFrom intRing 6 0 (fun i => ((Int.ofNat 6).mul (f i)).mul (g i))) :=
  let l := List.cons (f 0) (.cons (f 1) (.cons (f 2) (.cons (f 3) (.cons (f 4) (.cons (f 5)
    (.cons (g 0) (.cons (g 1) (.cons (g 2) (.cons (g 3) (.cons (g 4) (.cons (g 5) .nil)))))))))))
  let u := fun i => Expr.var i
  let w := fun i => Expr.var (Nat.add 6 i)
  Expr.certify (values l)
    ((k 6).mul (Determinant.sumFrom exprRing 6 0 (fun i => (u i).mul (w i))))
    (Determinant.sumFrom exprRing 6 0 (fun i => ((k 6).mul (u i)).mul (w i))) rfl

private def member (m : Nat → Nat → Int) (a b : Int) (i j : Nat) : Int :=
  (a.mul (one i j)).add (b.mul (m i j))

private theorem power_entry (m : Nat → Nat → Int) (scaled : Scaled m) (a b : Int) (n : Nat) :
    ∀ i j, Nat.lt i 6 → Nat.lt j 6 → Eq ((Int.ofNat 6).mul (power (member m a b) n i j))
      ((((Int.ofNat 6).mul (intPower a n)).mul (one i j)).add
        (((intPower (a.add ((Int.ofNat 6).mul b)) n).sub (intPower a n)).mul (m i j))) :=
  let s := a.add ((Int.ofNat 6).mul b)
  let v := fun i => Expr.var i
  Nat.rec (motive := fun n => ∀ i j, Nat.lt i 6 → Nat.lt j 6 →
      Eq ((Int.ofNat 6).mul (power (member m a b) n i j))
        ((((Int.ofNat 6).mul (intPower a n)).mul (one i j)).add
          (((intPower s n).sub (intPower a n)).mul (m i j))))
    (fun i j _ _ => Expr.certify (values (.cons (one i j) (.cons (m i j) .nil)))
      ((k 6).mul (v 0)) ((((k 6).mul (.const Int.one)).mul (v 0)).add
        (((Expr.const Int.one).sub (.const Int.one)).mul (v 1))) rfl)
    (fun n ih i j hi hj =>
      let A := intPower a n
      let B := intPower s n
      (sum_scale (power (member m a b) n i) (fun l => member m a b l j)).trans
        ((sum_congr _ (fun l => ((((Int.ofNat 6).mul A).mul (one i l)).add
            ((B.sub A).mul (m i l))).mul (member m a b l j)) (fun l hl =>
              congrArg (fun t : Int => t.mul (member m a b l j)) (ih i l hi hl))).trans
          ((scaled ((Int.ofNat 6).mul A) (B.sub A) a b i j hi hj).trans
            (Expr.certify (values (.cons a (.cons b (.cons A (.cons B (.cons (one i j)
                (.cons (m i j) .nil)))))))
              (((((k 6).mul (v 2)).mul (v 0)).mul (v 4)).add
                (((((k 6).mul (v 2)).mul (v 1)).add ((((v 3).sub (v 2)).mul (v 0)).add
                  ((k 6).mul (((v 3).sub (v 2)).mul (v 1))))).mul (v 5)))
              ((((k 6).mul ((v 2).mul (v 0))).mul (v 4)).add
                ((((v 3).mul ((v 0).add ((k 6).mul (v 1)))).sub ((v 2).mul (v 0))).mul (v 5)))
              rfl)))) n

private theorem trace_power (m : Nat → Nat → Int) (scaled : Scaled m) (a b : Int) (n : Nat)
    (unit : Eq (trace one) (.ofNat 6)) (diagonal : Eq (trace m) (.ofNat 12)) :
    Eq (trace (power (member m a b) n)) (((Int.ofNat 4).mul (intPower a n)).add
      ((Int.ofNat 2).mul (intPower (a.add ((Int.ofNat 6).mul b)) n))) :=
  let A := intPower a n
  let B := intPower (a.add ((Int.ofNat 6).mul b)) n
  let v := fun i => Expr.var i
  let f := fun i => power (member m a b) n i i
  have clear : Eq ((Int.ofNat 6).mul (Determinant.sumFrom intRing 6 0 f))
      (Determinant.sumFrom intRing 6 0 (fun i => (Int.ofNat 6).mul (f i))) :=
    Expr.certify (values (.cons (f 0) (.cons (f 1) (.cons (f 2) (.cons (f 3) (.cons (f 4)
      (.cons (f 5) .nil))))))) ((k 6).mul (Determinant.sumFrom exprRing 6 0 v))
      (Determinant.sumFrom exprRing 6 0 (fun i => (k 6).mul (v i))) rfl
  have collect : ∀ g h : Nat → Int, Eq
      (Determinant.sumFrom intRing 6 0 (fun i => (((Int.ofNat 6).mul A).mul (g i)).add
        ((B.sub A).mul (h i))))
      ((((Int.ofNat 6).mul A).mul (Determinant.sumFrom intRing 6 0 g)).add
        ((B.sub A).mul (Determinant.sumFrom intRing 6 0 h))) := fun g h =>
    let l := List.cons A (.cons B (.cons (g 0) (.cons (g 1) (.cons (g 2) (.cons (g 3)
      (.cons (g 4) (.cons (g 5) (.cons (h 0) (.cons (h 1) (.cons (h 2) (.cons (h 3)
        (.cons (h 4) (.cons (h 5) .nil)))))))))))))
    let u := fun i => v (Nat.add 2 i)
    let w := fun i => v (Nat.add 8 i)
    Expr.certify (values l)
      (Determinant.sumFrom exprRing 6 0 (fun i => (((k 6).mul (v 0)).mul (u i)).add
        (((v 1).sub (v 0)).mul (w i))))
      ((((k 6).mul (v 0)).mul (Determinant.sumFrom exprRing 6 0 u)).add
        (((v 1).sub (v 0)).mul (Determinant.sumFrom exprRing 6 0 w))) rfl
  Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero 5) (clear.trans
    ((sum_congr _ _ (fun i hi => power_entry m scaled a b n i i hi hi)).trans
      ((collect (fun i => one i i) (fun i => m i i)).trans
        ((Eq.map₂ (fun c d : Int => (((Int.ofNat 6).mul A).mul c).add ((B.sub A).mul d))
          unit diagonal).trans
          (Expr.certify (values (.cons A (.cons B .nil)))
            ((((k 6).mul (v 0)).mul (k 6)).add (((v 1).sub (v 0)).mul (k 12)))
            ((k 6).mul (((k 4).mul (v 0)).add ((k 2).mul (v 1)))) rfl)))))

/-- For all integers `a` and `b` and every exponent `n`, the matrices `a I + b M` with `M` equal to
`inside` or to `outside` have the same trace of the power `n`, namely `4 a^n + 2 (a+6b)^n`. For
`a = 0` and `b = 1` this is the statement that the powers of `X` and of `Y` have the traces
`2^(n+1)` for `n > 0`, multiplied by `3^n`, and the trace `6` for `n = 0`. -/
theorem trace_powers (a b : Int) (n : Nat) :
    let value := ((Int.ofNat 4).mul (intPower a n)).add
      ((Int.ofNat 2).mul (intPower (a.add ((Int.ofNat 6).mul b)) n))
    And (Eq (trace (power (fun i j => (a.mul (one i j)).add (b.mul (inside i j))) n)) value)
      (Eq (trace (power (fun i j => (a.mul (one i j)).add (b.mul (outside i j))) n)) value) :=
  ⟨trace_power inside inside_scaled a b n rfl rfl,
    trace_power outside outside_scaled a b n rfl rfl⟩

end Omega.ThreeLetterTranslations
