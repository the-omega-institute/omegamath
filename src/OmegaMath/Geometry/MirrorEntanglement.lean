/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
public import OmegaMath.Geometry.CompositeReflection
public import OmegaMath.Algebra.Quaternion.HopfKernel

/-!
Omega original. AXIOM-Ω §8, Theorem comp (v) and Example mirror.
Read the last bit as a complex coordinate. The two-qubit dot product
is Re Tr(U† V). All normalizations are cleared, including concurrence.
-/

noncomputable section
@[expose] public section

namespace Omega.Composite
open Polynomial
open RingQuaternion (Complex ComplexMatrix)

abbrev Qubit (A : Type) := Vec Nat.zero.succ A
abbrev PairState (A : Type) := Vec Nat.zero.succ.succ A

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

def amplitude (u : Qubit A) (i : Bool) : Complex A :=
  ⟨u (cons i Bool.false), u (cons i Bool.true)⟩

def entry (u : PairState A) (i j : Bool) : Complex A :=
  amplitude (fun a => u (cons i a)) j

def matrix (u : PairState A) : ComplexMatrix A :=
  ⟨entry u .false .false, entry u .false .true, entry u .true .false, entry u .true .true⟩

def tensor (u v : Qubit A) : PairState A := fun a =>
  let z := Complex.mul r (amplitude u (head a)) (amplitude v (head (tail a)))
  Bool.rec z.re z.im (tail (tail a))

def determinant (m : ComplexMatrix A) : Complex A :=
  let a := Complex.mul r m.upUp m.downDown
  let b := Complex.mul r m.upDown m.downUp
  ⟨r.sub a.re b.re, r.sub a.im b.im⟩

def det2 (w : PairState A) : Complex A := determinant r (matrix w)

def concurrenceSqNum (w : PairState A) : A :=
  r.mul (r.square r.two) (Complex.normSq r (det2 r w))

def componentwise (x y u v : Qubit A) : PairState A :=
  tensor r (reflect r x u) (reflect r y v)

def realPair (u v : Complex A) : A := r.add (r.mul u.re v.re) (r.mul u.im v.im)
def imagPair (u v : Complex A) : A := r.sub (r.mul u.re v.im) (r.mul u.im v.re)

def imag (u v : Qubit A) : A :=
  r.add (imagPair r (amplitude u .false) (amplitude v .false))
    (imagPair r (amplitude u .true) (amplitude v .true))

/-- Real and imaginary parts of the local Hermitian return pairing. -/
def localReal (x u : Qubit A) : A :=
  r.sub (r.mul r.two (r.square (dot r x u))) (r.mul (normSq r x) (normSq r u))
def localImag (x u : Qubit A) : A := r.mul (r.mul r.two (dot r x u)) (imag r u x)

private def coords (z : Complex A) (t : Variables A) := Variables.cons z.re (.cons z.im t)
private def p : Complex Expr := ⟨e0, e1⟩
private def q : Complex Expr := ⟨e2, e3⟩
private def s : Complex Expr := ⟨e4, e5⟩
private def t : Complex Expr := ⟨e6, e7⟩

variable {r} (law : r.Laws)
include law

theorem dot_trace (u v : PairState A) :
    r.eqv (dot r u v) (ComplexMatrix.trace r
      (ComplexMatrix.mul r (ComplexMatrix.adjoint r (matrix u)) (matrix v))).re :=
  have atom := fun (a b : Complex A) =>
    prove r law (coords a (coords b (.nil r))) (realPair exprRing p q)
      (Complex.mul exprRing (Complex.conj exprRing p) q).re rfl
  let a := matrix u
  let b := matrix v
  law.trans (law.add_congr (law.add_congr (atom a.upUp b.upUp) (atom a.upDown b.upDown))
    (law.add_congr (atom a.downUp b.downUp) (atom a.downDown b.downDown)))
    (law.add_add_add_comm _ _ _ _)

/-- The determinant of every complex product vanishes, including nonunit factors. -/
theorem det_tensor (u v : Qubit A) :
    Complex.Equiv r (det2 r (tensor r u v)) ⟨r.zero, r.zero⟩ :=
  let e := exprRing
  let vars := coords (amplitude u .false) (coords (amplitude u .true)
    (coords (amplitude v .false) (coords (amplitude v .true) (.nil r))))
  let a := Complex.mul e (Complex.mul e p s) (Complex.mul e q t)
  let b := Complex.mul e (Complex.mul e p t) (Complex.mul e q s)
  ⟨prove r law vars (a.re.sub b.re) .zero rfl, prove r law vars (a.im.sub b.im) .zero rfl⟩

theorem det_componentwise (x y u v : Qubit A) :
    Complex.Equiv r (det2 r (componentwise r x y u v)) ⟨r.zero, r.zero⟩ :=
  det_tensor law (reflect r x u) (reflect r y v)

private theorem tensor_atom (a b c d : Complex A) :
    r.eqv (realPair r (Complex.mul r a b) (Complex.mul r c d))
      (r.sub (r.mul (realPair r a c) (realPair r b d)) (r.mul (imagPair r a c) (imagPair r b d))) :=
  let e := exprRing
  prove r law (coords a (coords b (coords c (coords d (.nil r)))))
    (realPair e (Complex.mul e p q) (Complex.mul e s t))
    (((realPair e p s).mul (realPair e q t)).sub ((imagPair e p s).mul (imagPair e q t))) rfl

/-- The imaginary cross term is essential even though the metric is real. -/
theorem dot_tensor (u v x y : Qubit A) :
    r.eqv (dot r (tensor r u v) (tensor r x y))
      (r.sub (r.mul (dot r u x) (dot r v y)) (r.mul (imag r u x) (imag r v y))) :=
  have row := fun (a c : Complex A) =>
    let b := amplitude v .false
    let d := amplitude y .false
    let f := amplitude v .true
    let g := amplitude y .true
    law.trans (law.add_congr (tensor_atom law a b c d) (tensor_atom law a f c g))
      (prove r law (.cons (realPair r a c) (.cons (imagPair r a c)
        (.cons (realPair r b d) (.cons (imagPair r b d)
          (.cons (realPair r f g) (.cons (imagPair r f g) (.nil r)))))))
        (((e0.mul e2).sub (e1.mul e3)).add ((e0.mul e4).sub (e1.mul e5)))
        ((e0.mul (e2.add e4)).sub (e1.mul (e3.add e5))) rfl)
  let a := amplitude u .false
  let b := amplitude u .true
  let c := amplitude x .false
  let d := amplitude x .true
  law.trans (law.add_congr (row a c) (row b d))
    (prove r law (.cons (realPair r a c) (.cons (imagPair r a c)
      (.cons (realPair r b d) (.cons (imagPair r b d)
        (.cons (dot r v y) (.cons (imag r v y) (.nil r)))))))
      (((e0.mul e4).sub (e1.mul e5)).add ((e2.mul e4).sub (e3.mul e5)))
      (((e0.add e2).mul e4).sub ((e1.add e3).mul e5)) rfl)

theorem norm_tensor (u v : Qubit A) :
    r.eqv (normSq r (tensor r u v)) (r.mul (normSq r u) (normSq r v)) :=
  have atom := fun (z : Complex A) =>
    prove r law (coords z (.nil r)) (imagPair exprRing p p) .zero rfl
  have zero : r.eqv (imag r v v) r.zero := law.trans
    (law.add_congr (atom (amplitude v .false)) (atom (amplitude v .true))) (law.add_zero _)
  law.trans (dot_tensor law u v u v)
    (law.trans (law.add_congr (law.refl _) (law.trans (law.neg_congr
      (law.trans (law.mul_congr (law.refl _) zero) (law.mul_zero _))) law.neg_zero)) (law.add_zero _))

private theorem imag_reflect (x u : Qubit A) :
    r.eqv (imag r u (reflect r x u)) (localImag r x u) :=
  let coeff := r.mul r.two (dot r x u)
  have atom := fun (a b : Complex A) =>
    let z : Complex Expr := ⟨(e4.mul q.re).sub (e5.mul p.re), (e4.mul q.im).sub (e5.mul p.im)⟩
    prove r law (coords a (coords b (.cons coeff (.cons (normSq r x) (.nil r)))))
      (imagPair exprRing p z) (e4.mul (imagPair exprRing p q)) rfl
  law.trans (law.add_congr (atom (amplitude u .false) (amplitude x .false))
    (atom (amplitude u .true) (amplitude x .true))) (law.symm (law.mul_add _ _ _))

theorem componentwise_overlap (x y u v : Qubit A) :
    r.eqv (dot r (tensor r u v) (componentwise r x y u v))
      (r.sub (r.mul (localReal r x u) (localReal r y v))
        (r.mul (localImag r x u) (localImag r y v))) :=
  law.trans (dot_tensor law u v (reflect r x u) (reflect r y v))
    (law.sub_congr (law.mul_congr (overlap law x u) (overlap law y v))
      (law.mul_congr (imag_reflect law x u) (imag_reflect law y v)))

theorem composite_overlap (x y u v : Qubit A) :
    let w := tensor r u v
    let a := tensor r x y
    r.eqv (dot r w (reflect r a w)) (r.sub (r.mul r.two (r.square (dot r a w)))
      (r.mul (r.mul (normSq r x) (normSq r y)) (r.mul (normSq r u) (normSq r v)))) :=
  law.trans (overlap law (tensor r x y) (tensor r u v))
    (law.sub_congr (law.refl _) (law.mul_congr (norm_tensor law x y) (norm_tensor law u v)))


omit law
variable (r)

def ketZero : Qubit A := fun a => Bool.rec
  (motive := fun _ => A) (Bool.rec r.one r.zero (head a)) r.zero (tail a)

def plus : Qubit A := fun a => Bool.rec r.one r.zero (tail a)

def axis := tensor r (ketZero r) (ketZero r)
def input := tensor r (plus r) (plus r)
def mirror := reflect r (axis r) (input r)
def separate := componentwise r (ketZero r) (ketZero r) (plus r) (plus r)

def signs : ComplexMatrix A :=
  let neg : Complex A := ⟨r.neg r.one, r.zero⟩
  ⟨⟨r.one, r.zero⟩, neg, neg, neg⟩

variable {r}
include law

/-- With w = 2|++⟩ the squared lengths are 1 and 4, and the pairing is 1. -/
theorem mirror_data :
    And (r.eqv (normSq r (axis r)) r.one)
      (And (r.eqv (normSq r (input r)) (r.square r.two)) (r.eqv (dot r (axis r) (input r)) r.one)) :=
  let e := exprRing
  ⟨prove r law (.nil r) (normSq e (axis e)) .one rfl,
    prove r law (.nil r) (normSq e (input e)) Expr.two.square rfl,
    prove r law (.nil r) (dot e (axis e) (input e)) .one rfl⟩

theorem mirror_entries : ComplexMatrix.Equiv r (matrix (mirror r)) (signs r) :=
  let e := exprRing
  let a := matrix (mirror e)
  let b := signs e
  ⟨⟨prove r law (.nil r) a.upUp.re b.upUp.re rfl, prove r law (.nil r) a.upUp.im .zero rfl⟩,
    ⟨prove r law (.nil r) a.upDown.re b.upDown.re rfl, prove r law (.nil r) a.upDown.im .zero rfl⟩,
    ⟨prove r law (.nil r) a.downUp.re b.downUp.re rfl, prove r law (.nil r) a.downUp.im .zero rfl⟩,
    ⟨prove r law (.nil r) a.downDown.re b.downDown.re rfl,
      prove r law (.nil r) a.downDown.im .zero rfl⟩⟩

theorem mirror_norm : r.eqv (normSq r (mirror r)) (r.square r.two) :=
  law.trans (isometry law (axis r) (input r) (input r) (mirror_data law).left)
    (mirror_data law).right.left

private theorem det_congr {a b : ComplexMatrix A} (h : ComplexMatrix.Equiv r a b) :
    Complex.Equiv r (determinant r a) (determinant r b) :=
  have mul : ∀ {u v x y : Complex A}, Complex.Equiv r u v → Complex.Equiv r x y →
      Complex.Equiv r (Complex.mul r u x) (Complex.mul r v y) :=
    fun p q => ⟨law.sub_congr (law.mul_congr p.left q.left) (law.mul_congr p.right q.right),
      law.add_congr (law.mul_congr p.left q.right) (law.mul_congr p.right q.left)⟩
  have d := mul h.left h.right.right.right
  have e := mul h.right.left h.right.right.left
  ⟨law.sub_congr d.left e.left, law.sub_congr d.right e.right⟩

theorem mirror_det : Complex.Equiv r (det2 r (mirror r)) ⟨r.neg r.two, r.zero⟩ :=
  have h := det_congr law (mirror_entries law)
  let d := determinant exprRing (signs exprRing)
  ⟨law.trans h.left (prove r law (.nil r) d.re Expr.two.neg rfl),
    law.trans h.right (prove r law (.nil r) d.im .zero rfl)⟩

/-- The squared concurrence numerator and denominator both equal 16. -/
theorem maximal_concurrence :
    And (r.eqv (concurrenceSqNum r (mirror r)) (r.square (r.square r.two)))
      (r.eqv (concurrenceSqNum r (mirror r)) (r.square (normSq r (mirror r)))) :=
  have d := mirror_det law
  have modulus := law.trans (law.add_congr (law.mul_congr d.left d.left)
    (law.mul_congr d.right d.right))
    (prove r law (.nil r) (Expr.two.neg.square.add Expr.zero.square) Expr.two.square rfl)
  have num := law.mul_congr (law.refl (r.square r.two)) modulus
  have den := law.symm (mirror_norm law)
  ⟨num, law.trans num (law.mul_congr den den)⟩

private theorem neg_two_ne (h : Not (r.eqv r.two r.zero)) : Not (r.eqv (r.neg r.two) r.zero) :=
  fun e => h (law.trans (law.symm (law.neg_neg r.two)) (law.trans (law.neg_congr e) law.neg_zero))

/-- No factorization, even up to the coefficient equivalence. -/
theorem entangled (h : Not (r.eqv r.two r.zero)) (u v : Qubit A) :
    Not (Equiv r (tensor r u v) (mirror r)) :=
  fun eq =>
    have cell := fun i j =>
      And.intro (eq (cons i (cons j Bool.false))) (eq (cons i (cons j Bool.true)))
    have d := det_congr law (a := matrix (tensor r u v)) (b := matrix (mirror r))
      ⟨cell .false .false, cell .false .true, cell .true .false, cell .true .true⟩
    neg_two_ne law h (law.trans (law.symm (mirror_det law).left)
      (law.trans (law.symm d.left) (det_tensor law u v).left))

theorem mirror_overlaps :
    And (r.eqv (dot r (input r) (separate r)) r.zero)
      (r.eqv (dot r (input r) (mirror r)) (r.neg r.two)) :=
  let e := exprRing
  let s := localReal e (ketZero e) (plus e)
  let t := localImag e (ketZero e) (plus e)
  have data := mirror_data law
  have h := data.right.right
  ⟨law.trans (componentwise_overlap law (ketZero r) (ketZero r) (plus r) (plus r))
      (prove r law (.nil r) (s.square.sub t.square) .zero rfl),
    law.trans (overlap law (axis r) (input r))
      (law.trans (law.sub_congr (law.mul_congr (law.refl _) (law.mul_congr h h))
        (law.mul_congr data.left data.right.left))
        (prove r law (.nil r) ((Expr.two.mul Expr.one.square).sub (Expr.one.mul Expr.two.square))
          Expr.two.neg rfl))⟩

theorem violates_round_trip (h : Not (r.eqv r.two r.zero)) :
    Not (r.eqv (dot r (input r) (separate r))
      (r.sub (r.mul r.two (r.square (dot r (axis r) (input r))))
        (r.mul (normSq r (axis r)) (normSq r (input r))))) :=
  fun eq =>
    have actual := mirror_overlaps law
    neg_two_ne law h (law.trans (law.symm actual.right)
      (law.trans (overlap law (axis r) (input r)) (law.trans (law.symm eq) actual.left)))

omit law


/- The official Init proofs of several integer ring laws use propext.
Reduce a hypothetical factorization modulo three instead. The three-element
tables give a direct proof of the ring laws, and -2 survives reduction. -/
private inductive Residue where
  | zero
  | pos
  | neg

private def mod3 : CommRingOps Residue Eq where
  constant := fun b => Bool.rec Residue.zero Residue.pos b
  neg := fun a => Residue.rec .zero .neg .pos a
  add := fun a b => Residue.rec b (Residue.rec .pos .neg .zero b) (Residue.rec .neg .zero .pos b) a
  mul := fun a b => Residue.rec .zero b (Residue.rec .zero .neg .pos b) a

private theorem table : mod3.Laws :=
  CommRingOps.Laws.intro (fun _ => rfl) Eq.symm Eq.trans (Eq.map₂ mod3.add) (Eq.map₂ mod3.mul)
    (congrArg mod3.neg)
    (by intro a b; cases a <;> cases b <;> exact Omega.rfl)
    (by intro a b c; cases a <;> cases b <;> cases c <;> exact Omega.rfl)
    (by intro a; cases a <;> exact Omega.rfl)
    (by intro a; cases a <;> exact Omega.rfl)
    (by intro a b; cases a <;> cases b <;> exact Omega.rfl)
    (by intro a b c; cases a <;> cases b <;> cases c <;> exact Omega.rfl)
    (by intro a; cases a <;> exact Omega.rfl)
    (by intro a; cases a <;> exact Omega.rfl)
    (by intro a b c; cases a <;> cases b <;> cases c <;> exact Omega.rfl)

private def digit : Nat → Residue :=
  Nat.rec (motive := fun _ => Residue) .zero (fun _ a => mod3.add a .pos)

private def reduce : Int → Residue :=
  Int.rec (motive := fun _ => Residue) digit (fun n => mod3.neg (digit n.succ))

private theorem digit_add (m n : Nat) : Eq (digit (m.add n)) (mod3.add (digit m) (digit n)) :=
  Nat.rec (motive := fun k => Eq (digit (m.add k)) (mod3.add (digit m) (digit k)))
    (table.add_zero _).symm (fun k ih =>
      (congrArg (fun a => mod3.add a .pos) ih).trans (table.add_assoc _ (digit k) _)) n

private theorem digit_mul (m n : Nat) : Eq (digit (m.mul n)) (mod3.mul (digit m) (digit n)) :=
  Nat.rec (motive := fun k => Eq (digit (m.mul k)) (mod3.mul (digit m) (digit k)))
    (table.mul_zero _).symm (fun k ih => (digit_add (m.mul k) m).trans
      ((Eq.map₂ mod3.add ih (table.mul_one _).symm).trans (table.mul_add _ _ _).symm)) n

private theorem reduce_negNat (m : Nat) : Eq (reduce (Int.negOfNat m)) (mod3.neg (digit m)) :=
  Nat.rec (motive := fun k => Eq (reduce (Int.negOfNat k)) (mod3.neg (digit k))) rfl (fun _ _ => rfl) m

private theorem reduce_neg (z : Int) : Eq (reduce z.neg) (mod3.neg (reduce z)) :=
  Int.rec (motive := fun w => Eq (reduce w.neg) (mod3.neg (reduce w)))
    reduce_negNat (fun _ => (table.neg_neg _).symm) z

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Int.subNatNat in
private theorem reduce_sub (m n : Nat) :
    Eq (reduce (Int.subNatNat m n)) (mod3.sub (digit m) (digit n)) :=
  let pack := fun a b : Nat => Int.negOfNat.match_1 (fun _ => Int) b (fun _ => Int.ofNat a) Int.negSucc
  let P := fun i j => Eq (reduce (Int.subNatNat i j)) (mod3.sub (digit i) (digit j))
  have base : ∀ i, P i Nat.zero := fun i =>
    (congrArg reduce (Eq.map₂ pack (Nat.sub_zero i) (Nat.zero_sub i))).trans (table.add_zero _).symm
  Nat.rec (motive := fun i => ∀ j, P i j)
    (fun j => Nat.rec (motive := P Nat.zero) (base Nat.zero) (fun k _ => rfl) j)
    (fun i ih j => Nat.rec (motive := P i.succ) (base i.succ)
      (fun k _ =>
        have cancel : ∀ a b, Eq (mod3.sub a b) (mod3.sub (mod3.add a .pos) (mod3.add b .pos)) :=
          by intro a b; cases a <;> cases b <;> exact Omega.rfl
        (congrArg reduce (Eq.map₂ pack (Nat.succ_sub_succ_eq_sub i k)
          (Nat.succ_sub_succ_eq_sub k i))).trans ((ih k).trans (cancel _ _))) j) m n

private theorem reduce_add (z w : Int) : Eq (reduce (z.add w)) (mod3.add (reduce z) (reduce w)) :=
  let P := fun a b : Int => Eq (reduce (a.add b)) (mod3.add (reduce a) (reduce b))
  Int.rec (motive := fun a => P a w)
    (fun m => Int.rec (motive := P (Int.ofNat m)) (digit_add m) (fun n => reduce_sub m n.succ) w)
    (fun m => Int.rec (motive := P (Int.negSucc m))
      (fun n => (reduce_sub n m.succ).trans (table.add_comm _ _))
      (fun n => (congrArg (fun k => mod3.neg (digit k)) (congrArg Nat.succ (Nat.succ_add m n).symm)).trans
        ((congrArg mod3.neg (digit_add m.succ n.succ)).trans (table.neg_add _ _))) w) z

private theorem reduce_mul (z w : Int) : Eq (reduce (z.mul w)) (mod3.mul (reduce z) (reduce w)) :=
  let P := fun a b : Int => Eq (reduce (a.mul b)) (mod3.mul (reduce a) (reduce b))
  have neg := fun m n : Nat => (reduce_negNat (m.mul n)).trans (congrArg mod3.neg (digit_mul m n))
  Int.rec (motive := fun a => P a w)
    (fun m => Int.rec (motive := P (Int.ofNat m)) (digit_mul m)
      (fun n => (neg m n.succ).trans (table.mul_neg _ _).symm) w)
    (fun m => Int.rec (motive := P (Int.negSucc m))
      (fun n => (neg m.succ n).trans (table.neg_mul _ _).symm)
      (fun n => (digit_mul m.succ n.succ).trans
        ((table.neg_mul _ _).trans ((congrArg mod3.neg (table.mul_neg _ _)).trans
          (table.neg_neg _))).symm) w) z


private theorem reduce_tensor (u v : Qubit Int) (a : Basis Nat.zero.succ.succ) :
    Eq (reduce (tensor intRing u v a)) (tensor mod3 (fun i => reduce (u i)) (fun i => reduce (v i)) a) :=
  let i := head a
  let j := head (tail a)
  let x := amplitude u i
  let y := amplitude v j
  let P := fun k : Bool =>
    let b := cons i (cons j (n := Nat.zero) k)
    Eq (reduce (tensor intRing u v b)) (tensor mod3 (fun l => reduce (u l)) (fun l => reduce (v l)) b)
  Bool.rec (motive := P)
    ((reduce_add (x.re.mul y.re) (x.im.mul y.im).neg).trans
      (Eq.map₂ mod3.add (reduce_mul x.re y.re) ((reduce_neg _).trans
        (congrArg mod3.neg (reduce_mul x.im y.im)))))
    ((reduce_add (x.re.mul y.im) (x.im.mul y.re)).trans
      (Eq.map₂ mod3.add (reduce_mul x.re y.im) (reduce_mul x.im y.re))) (tail (tail a))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem reduce_mirror (a : Basis Nat.zero.succ.succ) :
    Eq (reduce (mirror intRing a)) (mirror mod3 a) :=
  let P := fun i j k : Bool =>
    let b := cons i (cons j (n := Nat.zero) k)
    Eq (reduce (mirror intRing b)) (mirror mod3 b)
  have all : ∀ i j k, P i j k := by intro i j k; cases i <;> cases j <;> cases k <;> exact Omega.rfl
  all (head a) (head (tail a)) (tail (tail a))

theorem int_entangled :
    Not (Exists (fun u => Exists (fun v => Eq (tensor intRing u v) (mirror intRing)))) :=
  fun h => h.elim fun u hu => hu.elim fun v hv =>
    have two : Not (Eq mod3.two mod3.zero) := fun e =>
      Eq.subst (motive := fun a => Residue.rec (motive := fun _ => Prop) False True True a) e True.intro
    entangled table two (fun i => reduce (u i)) (fun i => reduce (v i)) fun i =>
      (reduce_tensor u v i).symm.trans ((congrArg reduce (congrFun hv i)).trans (reduce_mirror i))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
theorem int_failure :
    Not (Eq (dot intRing (input intRing) (separate intRing))
      (dot intRing (input intRing) (mirror intRing))) :=
  fun h => Int.not_nonneg_negSucc Nat.one
    (Eq.subst (motive := Int.NonNeg) h (Int.NonNeg.mk Nat.zero))

end Omega.Composite
