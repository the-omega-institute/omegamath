/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Bool
public import OmegaMath.Algebra.ClosedWord.Symplectic
public import OmegaMath.Harmonic.ChebyshevHecke.S5

/-!
Omega original.

Integer certificates for a tetrahedral frame. The frame characters use the binary
symplectic form. The reset determinant and octahedral bounds are homogeneous in
the numerator p and denominator q. Literal substitutions of Pauli labels use a
separate Gaussian integer calculation.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.TetrahedralFrame

/-- The symplectic character indexed by x. -/
def chi (x u : F4) : Int :=
  F2.rec (motive := fun _ => Int) Int.one (.negSucc 0) (sympAxis x u)

/-- The four character rows have Gram matrix four times the identity. -/
theorem gram (x y : F4) :
    let k := fun u => (chi x u).mul (chi y u)
    Eq (((k .zero).add (k .one)).add ((k .two).add (k .three)))
      (Bool.rec (motive := fun _ => Int) Int.zero (.ofNat 4) (F4.beq x y)) :=
  F4.rec (motive := fun a => ∀ b,
    let k := fun u => (chi a u).mul (chi b u)
    Eq (((k .zero).add (k .one)).add ((k .two).add (k .three)))
      (Bool.rec (motive := fun _ => Int) Int.zero (.ofNat 4) (F4.beq a b)))
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl) x y

/-- An invertible affine map contributes only the displacement sign. -/
theorem covariance (a b x u : F4) (h : Not (Eq a .zero)) :
    Eq (chi ((a.mul x).add b) (a.mul u)) ((chi b (a.mul u)).mul (chi x u)) :=
  let sign := F2.rec (motive := fun _ => Int) Int.one (.negSucc 0)
  have product (i j : F2) : Eq (sign (i.add j)) ((sign j).mul (sign i)) :=
    F2.rec (motive := fun i => ∀ j, Eq (sign (i.add j)) ((sign j).mul (sign i)))
      (F2.rec rfl rfl) (F2.rec rfl rfl) i j
  (congrArg sign ((sympAxis_add_left _ _ _).trans
    (congrArg (fun t => F2.add t (sympAxis b (a.mul u))) (sympAxis_mul h x u)))).trans
    (product _ _)

/-- Nonnegative diagonal q - p and nonnegative determinant, with off-diagonal
squared modulus 2p². -/
def Minor (p q : Nat) : Prop :=
  Exists fun a => And (Eq (p.add a) q)
    (Nat.le ((p.mul p).add (p.mul p)) (a.mul (q.add p)))

private theorem determinant (p a : Nat) :
    Eq ((a.mul ((p.add a).add p)).add (p.mul p)) ((p.add a).mul (p.add a)) :=
  let q := p.add a
  (congrArg (fun n => Nat.add n (p.mul p)) (Nat.mul_add a q p)).trans
    ((Nat.add_assoc _ _ _).trans
      ((congrArg (Nat.add (a.mul q)) (Nat.add_mul a p p).symm).trans
        ((congrArg (fun n => Nat.add (a.mul q) (n.mul p)) (Nat.add_comm a p)).trans
          ((Eq.map₂ Nat.add (Nat.mul_comm a q) rfl).trans
            ((Nat.mul_add q a p).symm.trans (congrArg q.mul (Nat.add_comm a p)))))))

private theorem three (n : Nat) : Eq (Nat.mul 3 n) ((n.add n).add n) :=
  (Nat.succ_mul 2 n).trans (congrArg (fun t => Nat.add t n) (Nat.two_mul n))

/-- The two principal-minor tests are equivalent to the squared threshold. -/
theorem cp (p q : Nat) : Iff (Minor p q) (Nat.le (Nat.mul 3 (p.mul p)) (q.mul q)) :=
  have det (a : Nat) (e : Eq (p.add a) q) :
      Eq ((a.mul (q.add p)).add (p.mul p)) (q.mul q) :=
    Eq.subst (motive := fun z => Eq ((a.mul (z.add p)).add (p.mul p)) (z.mul z))
      e (determinant p a)
  ⟨fun h =>
    let ⟨a, e, le⟩ := h
    Nat.le_trans (Nat.le_of_eq (three _)) (Nat.le_trans (Nat.add_le_add le (Nat.le_refl _))
      (Nat.le_of_eq (det a e))),
    fun h =>
      have b := Nat.le_trans (Nat.le_of_eq (three _).symm) h
      have small := Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans (Nat.le_add_left _ _) b)
      let ⟨a, e⟩ := Nat.le.dest small
      ⟨a, e, Nat.le_of_add_le_add_right (Nat.le_trans b (Nat.le_of_eq (det a e).symm))⟩⟩

/-- Reversible axes always pass. A constant axis must pass the reset test. -/
def allowed (p q : Nat) (a : F4) : Bool :=
  Bool.or (F4.beq a .zero).not (Nat.ble (Nat.mul 3 (p.mul p)) (q.mul q))

/-- The Boolean channel test accepts precisely the permutations and the resets
with nonnegative minors. -/
theorem allowed_iff (p q : Nat) (f : AxisMap) :
    Iff (Eq (allowed p q f.mult) .true) (Or f.IsReversible (Minor p q)) :=
  Bool.or_eq_true_iff.trans
    ⟨Or.rec (fun h => Or.inl (fun e => Bool.ne_false_of_eq_true h
        (congrArg Bool.not ((F4.beq_eq_true_iff _ _).mpr e))))
      (fun h => Or.inr ((cp p q).mpr (Nat.le_of_ble_eq_true h))),
      Or.rec (fun h => Or.inl (congrArg Bool.not (Bool.eq_false_iff.mpr
        (fun e => h ((F4.beq_eq_true_iff _ _).mp e)))))
        (fun h => Or.inr (Nat.ble_eq_true_of_le ((cp p q).mp h)))⟩

/-- Sum over all four values of an axis parameter. -/
def count4 (f : F4 → Nat) := ((f .zero).add (f .one)).add ((f .two).add (f .three))

/-- Count independent triples of allowed affine substitutions, including all shifts. -/
def channelCount (p q : Nat) : Nat :=
  let t := count4 fun a => count4 fun _ => Bool.rec (motive := fun _ => Nat) 0 1 (allowed p q a)
  (t.mul t).mul t

/-- The threshold includes its boundary. Above it only reversible words remain. -/
theorem phaseCount (p q : Nat) :
    And (Nat.le (Nat.mul 3 (p.mul p)) (q.mul q) → Eq (channelCount p q) 4096)
      (Nat.lt (q.mul q) (Nat.mul 3 (p.mul p)) → Eq (channelCount p q) 1728) :=
  let count := fun b =>
    let t := count4 fun a => count4 fun _ =>
      Bool.rec (motive := fun _ => Nat) 0 1 (Bool.or (F4.beq a .zero).not b)
    (t.mul t).mul t
  ⟨fun h => congrArg count (Nat.ble_eq_true_of_le h),
    fun h => (Bool.eq_false_or_eq_true (Nat.ble (Nat.mul 3 (p.mul p)) (q.mul q))).elim
      (fun e => False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true e) h))
      (fun e => congrArg count e)⟩

/-- Signed weights of the two vertices on one octahedral axis, in units of 1/(6q). -/
abbrev Pair := Prod Int Int

/-- Total weight on this axis. -/
def mass (x : Pair) := x.fst.add x.snd

/-- Difference of the two opposite weights. -/
def bias (x : Pair) := x.fst.sub x.snd

/-- Sum of absolute weights on this axis. -/
def cost (x : Pair) := x.fst.natAbs.add x.snd.natAbs

/-- Equal mass on all three axes, with chosen positive orientation. -/
def coeff (p q : Nat) : Pair :=
  ⟨Int.ofNat (q.add (Nat.mul 3 p)), (Int.ofNat q).sub (.ofNat (Nat.mul 3 p))⟩

private theorem triangle (a b : Int) :
    Nat.le (a.add b).natAbs (a.natAbs.add b.natAbs) :=
  have upper (x y : Int) : (x.add y).le (.ofNat (x.natAbs.add y.natAbs)) :=
    Int.add_le_add Int.le_natAbs Int.le_natAbs
  (Int.natAbs_eq (a.add b)).elim
    (fun h => Int.ofNat_le.mp (Eq.subst (motive := fun x => x.le
      (.ofNat (a.natAbs.add b.natAbs))) h (upper a b)))
    (fun h =>
      have e := Int.neg_add.symm.trans ((congrArg Int.neg h).trans (Int.neg_neg _))
      Int.ofNat_le.mp (Eq.subst (motive := fun x => x.le
        (.ofNat (a.natAbs.add b.natAbs))) e (Eq.subst (motive := fun n =>
          (a.neg.add b.neg).le (Int.ofNat n)) (Eq.map₂ Nat.add (Int.natAbs_neg a)
            (Int.natAbs_neg b)) (upper a.neg b.neg))))

/-- Every normalized representation pays at least its total mass and at least
the sum of the three absolute biases. -/
theorem bounds (x y z : Pair) (p q : Nat)
    (t : Eq (((mass x).add (mass y)).add (mass z)) (.ofNat (Nat.mul 6 q)))
    (a : Eq (bias x).natAbs (Nat.mul 6 p)) (b : Eq (bias y).natAbs (Nat.mul 6 p))
    (c : Eq (bias z).natAbs (Nat.mul 6 p)) :
    let s := ((cost x).add (cost y)).add (cost z)
    And (Nat.le (Nat.mul 6 q) s) (Nat.le (Nat.mul 3 (Nat.mul 6 p)) s) :=
  have lower (u : Pair) (e : Eq (bias u).natAbs (Nat.mul 6 p)) : Nat.le (Nat.mul 6 p) (cost u) :=
    Nat.le_trans (Nat.le_of_eq e.symm) (Nat.le_trans (triangle u.fst u.snd.neg)
      (Nat.le_of_eq (congrArg (Nat.add _) (Int.natAbs_neg _))))
  ⟨Nat.le_trans (Nat.le_of_eq (congrArg Int.natAbs t.symm))
      (Nat.le_trans (triangle _ _) (Nat.add_le_add
        (Nat.le_trans (triangle _ _) (Nat.add_le_add (triangle _ _) (triangle _ _)))
        (triangle _ _))),
    Nat.le_trans (Nat.le_of_eq (three _)) (Nat.add_le_add
      (Nat.add_le_add (lower x a) (lower y b)) (lower z c))⟩

/-- The symmetric coefficients have the required mass and bias. -/
theorem certificate (p q : Nat) :
    And (Eq (mass (coeff p q)) (.ofNat (q.add q)))
      (Eq (bias (coeff p q)) (.ofNat (Nat.mul 6 p))) :=
  let a := Int.ofNat q
  let b := Int.ofNat (Nat.mul 3 p)
  have cancel (x y : Int) : Eq ((x.add y).add (x.sub y)) (x.add x) :=
    (Int.add_assoc _ _ _).trans (congrArg x.add
      ((Int.add_comm y (x.sub y)).trans (Int.sub_add_cancel x y)))
  ⟨cancel a b, (Eq.map₂ Int.add (Int.add_comm a b) (Int.neg_sub a b)).trans
    ((cancel b a).trans (congrArg Int.ofNat (Nat.add_mul 3 3 p).symm))⟩

/-- Three equal axis masses sum to 6q. -/
theorem normalized (p q : Nat) :
    let m := mass (coeff p q)
    Eq ((m.add m).add m) (Int.ofNat (Nat.mul 6 q)) :=
  let e := (certificate p q).left
  (Eq.map₂ Int.add (Eq.map₂ Int.add e e) e).trans
    (congrArg Int.ofNat ((three _).symm.trans
      ((congrArg (Nat.mul 3) (Nat.two_mul q).symm).trans (Nat.mul_assoc 3 2 q).symm)))

/-- The second coefficient is nonnegative exactly inside the octahedron. -/
theorem stabilizerCriterion (p q : Nat) :
    Iff (Exists fun a => Eq (coeff p q).snd (Int.ofNat a)) (Nat.le (Nat.mul 3 p) q) :=
  ⟨fun h =>
    let ⟨a, e⟩ := h
    have sum : Eq (a.add (Nat.mul 3 p)) q := Int.ofNat_inj.mp
      ((congrArg (fun x => Int.add x (.ofNat (Nat.mul 3 p))) e.symm).trans
        (Int.sub_add_cancel (Int.ofNat q) (Int.ofNat (Nat.mul 3 p))))
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq sum),
    fun h => ⟨_, (Int.ofNat_sub h).symm⟩⟩

private theorem cost_of_le {a b : Nat} (h : Nat.le b a) :
    Eq ((a.add b).add ((Int.ofNat a).sub (.ofNat b)).natAbs) (a.add a) :=
  (congrArg (Nat.add (a.add b)) (congrArg Int.natAbs (Int.ofNat_sub h).symm)).trans
    ((Nat.add_assoc _ _ _).trans (congrArg (Nat.add a)
      ((Nat.add_comm _ _).trans (Nat.sub_add_cancel h))))

/-- The symmetric coefficients attain the larger lower bound in both regimes. -/
theorem attainment (p q : Nat) :
    let v := Nat.mul 3 (cost (coeff p q))
    And (Nat.le (Nat.mul 3 p) q → Eq v (Nat.mul 6 q))
      (Nat.le q (Nat.mul 3 p) → Eq v (Nat.mul 3 (Nat.mul 6 p))) :=
  let a := Nat.mul 3 p
  ⟨fun h => (congrArg (Nat.mul 3) ((cost_of_le h).trans (Nat.two_mul q).symm)).trans
      (Nat.mul_assoc 3 2 q).symm,
    fun h => congrArg (Nat.mul 3) ((Eq.map₂ Nat.add (Nat.add_comm q a)
      ((Int.natAbs_neg _).symm.trans
        (congrArg Int.natAbs (Int.neg_sub (.ofNat q) (.ofNat a))))).trans
        ((cost_of_le h).trans (Nat.add_mul 3 3 p).symm))⟩

/-- The octahedral constraint implies the squared minor threshold. -/
theorem octahedronCP (p q : Nat) (h : Nat.le (Nat.mul 3 p) q) :
    Nat.le (Nat.mul 3 (p.mul p)) (q.mul q) :=
  have l : Nat.le p q :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_of_eq (three _).symm) h)
  Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc 3 p p).symm) (Nat.mul_le_mul h l)

/-- Traces of the identity and the three traceless Pauli matrices. -/
def traceTest : F4 → Int := F4.rec Int.two Int.zero Int.zero Int.zero

/-- Pauli coordinates of the rank-one input from the vector (-1,2). -/
def rankOne : F4 → Int := F4.rec (.ofNat 5) (.negSucc 3) Int.zero (.negSucc 2)

/-- Expectation on the negative eigenstate of the displaced Pauli label. -/
def opposite (b u : F4) : Int :=
  Bool.rec (motive := fun _ => Int)
    (Bool.rec Int.zero (.negSucc 0) (F4.beq b u)) Int.one (F4.beq .zero u)

/-- Twice the output expectation for a literal substitution on Pauli labels. -/
def expectation (f : AxisMap) (v : F4 → Int) : Int :=
  let term := fun u => (v u).mul (opposite f.shift (f.act u))
  ((term .zero).add (term .one)).add ((term .two).add (term .three))

/-- The three substitutions permuting X,Y,Z cyclically and fixing the identity. -/
def good (f : AxisMap) := Bool.and (F4.beq f.mult .zero).not (F4.beq f.shift .zero)

private theorem casesMap {P : AxisMap → Prop}
    (a : ∀ b, P ⟨.zero, b⟩) (b : ∀ b, P ⟨.one, b⟩)
    (c : ∀ b, P ⟨.two, b⟩) (d : ∀ b, P ⟨.three, b⟩) (f : AxisMap) : P f :=
  F4.rec (motive := fun m => ∀ s, P ⟨m, s⟩) a b c d f.mult f.shift

/-- Trace preservation on the four basis matrices singles out exactly the three rotations. -/
theorem literalTP (f : AxisMap) :
    Iff (∀ u, Eq (traceTest (f.act u)) (traceTest u)) (Eq (good f) .true) :=
  have ne : Not (Eq Int.two Int.zero) := fun h => Nat.succ_ne_zero 1 (Int.ofNat_inj.mp h)
  have moved {g : AxisMap} (h : Eq (traceTest (g.act .zero)) Int.zero)
      (k : Eq (good g) .false) :
      Iff (∀ u, Eq (traceTest (g.act u)) (traceTest u)) (Eq (good g) .true) :=
    ⟨fun t => False.elim (ne ((t .zero).symm.trans h)),
      fun t => False.elim (Bool.ne_false_of_eq_true t k)⟩
  have rotation {g : AxisMap} (h : ∀ u, Eq (traceTest (g.act u)) (traceTest u))
      (k : Eq (good g) .true) :
      Iff (∀ u, Eq (traceTest (g.act u)) (traceTest u)) (Eq (good g) .true) :=
    ⟨fun _ => k, fun _ => h⟩
  casesMap (P := fun g => Iff (∀ u, Eq (traceTest (g.act u)) (traceTest u)) (Eq (good g) .true))
    (F4.rec ⟨fun t => False.elim (ne (t .one)), fun t => False.elim (Bool.false_ne_true t)⟩
      (moved rfl rfl) (moved rfl rfl) (moved rfl rfl))
    (F4.rec (rotation (F4.rec rfl rfl rfl rfl) rfl)
      (moved rfl rfl) (moved rfl rfl) (moved rfl rfl))
    (F4.rec (rotation (F4.rec rfl rfl rfl rfl) rfl)
      (moved rfl rfl) (moved rfl rfl) (moved rfl rfl))
    (F4.rec (rotation (F4.rec rfl rfl rfl rfl) rfl)
      (moved rfl rfl) (moved rfl rfl) (moved rfl rfl)) f

/-- Every other substitution has a negative output test on one of two positive inputs. -/
theorem obstruction (f : AxisMap) (h : Eq (good f) .false) :
    Or (Eq (expectation f traceTest) (.negSucc 1)) (Eq (expectation f rankOne) (.negSucc 1)) :=
  casesMap (P := fun g => Eq (good g) .false →
    Or (Eq (expectation g traceTest) (.negSucc 1)) (Eq (expectation g rankOne) (.negSucc 1)))
    (F4.rec (fun _ => Or.inr rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
      (fun _ => Or.inl rfl))
    (F4.rec (fun e => False.elim (Bool.false_ne_true e.symm))
      (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl))
    (F4.rec (fun e => False.elim (Bool.false_ne_true e.symm))
      (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl))
    (F4.rec (fun e => False.elim (Bool.false_ne_true e.symm))
      (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)) f h

open Chebyshev.S5 (Gaussian)

/-- Pauli matrices in the order I,X,Y,Z. A false bit denotes the first row or column. -/
def pauli (u : F4) (r c : Bool) : Gaussian :=
  let z := Gaussian.ofInt Int.zero
  let o := Gaussian.ofInt Int.one
  let s := Bool.rec (motive := fun _ => Int) Int.one (.negSucc 0) r
  let diag := F2.beq (F2.ofBool r) (F2.ofBool c)
  F4.rec (motive := fun _ => Gaussian)
    (Bool.rec z o diag) (Bool.rec o z diag)
    (Bool.rec ⟨Int.zero, s.neg⟩ z diag) (Bool.rec z (Gaussian.ofInt s) diag) u

/-- The signed sum of the three traceless matrices has diagonal entries ±1
and squared off-diagonal modulus two. -/
theorem resetEntries (x : F4) :
    let b := fun i j =>
      let t := fun u => (Gaussian.ofInt (chi x u)).mul (pauli u i j)
      ((t .one).add (t .two)).add (t .three)
    And (Eq (b .false .false) (Gaussian.ofInt (chi x .three)))
      (And (Eq (b .true .true) (Gaussian.ofInt (chi x .three).neg))
        (And (Eq ((b .false .true).mul (b .true .false)) (Gaussian.ofInt Int.two))
          (Eq ((chi x .three).mul (chi x .three)) Int.one))) :=
  F4.rec ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ x

/-- Twice the Choi matrix, output bit first and input matrix transposed. -/
def twiceChoi (f : AxisMap) (r c : F4) : Gaussian :=
  let t := fun u => (pauli (f.act u) r.high c.high).mul (pauli u c.low r.low)
  ((t .zero).add (t .one)).add ((t .two).add (t .three))

/-- The Gram product of the matrix with its conjugate transpose. -/
def gramEntry (J : F4 → F4 → Gaussian) (r c : F4) : Gaussian :=
  let t := fun u => (J r u).mul ⟨(J c u).re, (J c u).im.neg⟩
  ((t .zero).add (t .one)).add ((t .two).add (t .three))

/-- A positive Gram certificate for every surviving substitution. -/
theorem literalGram (f : AxisMap) (h : Eq (good f) .true) (r c : F4) :
    Eq (gramEntry (twiceChoi f) r c) ((Gaussian.ofInt (.ofNat 4)).mul (twiceChoi f r c)) :=
  let test := fun g i j => Eq (gramEntry (twiceChoi g) i j)
    ((Gaussian.ofInt (.ofNat 4)).mul (twiceChoi g i j))
  have no {A : Prop} (e : Eq Bool.false .true) : A := False.elim (Bool.false_ne_true e)
  casesMap (P := fun g => Eq (good g) .true → ∀ i j, test g i j)
    (F4.rec no no no no)
    (F4.rec (fun _ => F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)) no no no)
    (F4.rec (fun _ => F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)) no no no)
    (F4.rec (fun _ => F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)) no no no) f h r c

/-- Count the substitutions that pass the trace and positivity certificates. -/
def literal := count4 fun a => count4 fun b =>
  Bool.rec (motive := fun _ => Nat) 0 1 (good ⟨a, b⟩)

/-- Three independent literal substitutions give 27 positive words. -/
theorem counts :
    And (Eq literal 3) (And (Eq ((literal.mul literal).mul literal) 27)
      (And (Eq (Nat.sub (Nat.mul 64 64) (Nat.mul 8 8)) 4032) (Eq 4032 (Nat.mul 96 42)))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A matrix indexed by the two binary coordinates of a field element. -/
abbrev Matrix := F4 → F4 → Gaussian

/-- Difference in the Gaussian integers. -/
def difference (z w : Gaussian) : Gaussian := ⟨z.re.sub w.re, z.im.sub w.im⟩

/-- Two-row minor on the indicated columns. -/
def minor2 (J : Matrix) (r s i j : F4) :=
  difference ((J r i).mul (J s j)) ((J r j).mul (J s i))

/-- Three-row minor expanded on its first row. -/
def minor3 (J : Matrix) (r s t i j k : F4) :=
  (difference ((J r i).mul (minor2 J s t j k)) ((J r j).mul (minor2 J s t i k))).add
    ((J r k).mul (minor2 J s t i j))

/-- Four-row determinant expanded on its first row. -/
def det (J : Matrix) :=
  let term := fun i j k l => (J .zero i).mul (minor3 J .one .two .three j k l)
  (difference (term .zero .one .two .three) (term .one .zero .two .three)).add
    (difference (term .two .zero .one .three) (term .three .zero .one .two))

/-- Coefficients of a monic quartic, from degree three down to the constant. -/
abbrev Quartic := Prod Gaussian (Prod Gaussian (Prod Gaussian Gaussian))

/-- Coefficients of det(tI - J) by the signed sums of principal minors. -/
def characteristic (J : Matrix) : Quartic :=
  let d := fun i => J i i
  let e := fun i j => minor2 J i j i j
  let k := fun i j l => minor3 J i j l i j l
  let z := Gaussian.ofInt Int.zero
  let trace := ((d .zero).add (d .one)).add ((d .two).add (d .three))
  let pairs := (((e .zero .one).add (e .zero .two)).add (e .zero .three)).add
    (((e .one .two).add (e .one .three)).add (e .two .three))
  let triples := ((k .zero .one .two).add (k .zero .one .three)).add
    ((k .zero .two .three).add (k .one .two .three))
  ⟨difference z trace, pairs, difference z triples, det J⟩

/-- For nonzero multiplier the polynomials are t³(t-4) and (t²-4)².
For zero multiplier they are (t²-2t-2)² and (t²-2t-2)(t²+2t-2).
In each case the first polynomial is the one with zero shift. -/
def polynomial (f : AxisMap) : Quartic :=
  let z := Gaussian.ofInt Int.zero
  let four := Gaussian.ofInt (.ofNat 4)
  let negFour := Gaussian.ofInt (.negSucc 3)
  let negEight := Gaussian.ofInt (.negSucc 7)
  let unshifted := F4.beq f.shift .zero
  Bool.rec (motive := fun _ => Quartic)
    (Bool.rec ⟨z, negEight, z, Gaussian.ofInt (.ofNat 16)⟩ ⟨negFour, z, z, z⟩ unshifted)
    (Bool.rec ⟨z, negEight, z, four⟩ ⟨negFour, z, Gaussian.ofInt (.ofNat 8), four⟩ unshifted)
    (F4.beq f.mult .zero)

set_option maxHeartbeats 2000000 in
-- Reduce four signed sums of principal minors for each of the sixteen matrices.
/-- Coefficient-wise characteristic polynomial certificate for all sixteen substitutions. -/
theorem literalSpectrum (f : AxisMap) :
    Eq (characteristic (twiceChoi f)) (polynomial f) :=
  casesMap (P := fun g => Eq (characteristic (twiceChoi g)) (polynomial g))
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl) f

end Omega.ClosedWord.TetrahedralFrame
