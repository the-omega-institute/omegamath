/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Data.List.Basic
public import OmegaMath.Combinatorics.SevenInequalities.Basic

/-!
Omega original.

The integer vectors that satisfy the seven inequalities form a monoid under addition. An explicit
algorithm writes each of them as a sum of thirteen vectors with natural multiplicities, and these
thirteen vectors are exactly the nonzero vectors of the monoid that do not split further.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open LinearCertificate

/-- Names of the thirteen vectors: five coordinate vectors and eight signed vectors, where a
final `b` marks the exchange of the second and third coordinates. -/
inductive Atom where
  | e1 | e3 | e3b | e4 | e5 | t | u | ub | v | vb | w | wb | z

/-- The thirteen vectors. -/
def atom (i : Atom) : Vec5 :=
  Atom.rec
    ⟨.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0⟩
    ⟨.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0⟩
    ⟨.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0⟩
    ⟨.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0⟩
    ⟨.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1⟩
    ⟨.ofNat 1, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0⟩
    ⟨.ofNat 0, .negSucc 0, .ofNat 1, .ofNat 1, .ofNat 0⟩
    ⟨.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0⟩
    ⟨.ofNat 0, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 1⟩
    ⟨.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1⟩
    ⟨.ofNat 1, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 1⟩
    ⟨.ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1⟩
    ⟨.ofNat 2, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 1⟩ i

/-- The thirteen names in table order. -/
def atoms : List Atom :=
  (.cons .e1 (.cons .e3 (.cons .e3b (.cons .e4 (.cons .e5 (.cons .t (.cons .u (.cons .ub (.cons
    .v (.cons .vb (.cons .w (.cons .wb (.cons .z .nil)))))))))))))

/-- An integer multiple of a vector. -/
def Vec5.scale (k : Int) (v : Vec5) : Vec5 :=
  ⟨k.mul v.a, k.mul v.b, k.mul v.c, k.mul v.d, k.mul v.e⟩

/-- The sum of the listed vectors with the given integer coefficients. -/
def weightedSum (coefficient : Atom → Int) : List Atom → Vec5 :=
  List.rec .zero (fun i _ rest => ((atom i).scale (coefficient i)).add rest)

/-- The sum of the thirteen vectors with the given natural multiplicities. -/
def combination (n : Atom → Nat) : Vec5 := weightedSum (fun i => .ofNat (n i)) atoms

/-- The integer coefficients of the decomposition. With `clamp` the larger of a number and zero,
the negative parts `r` of `b` and `s` of `c` are first covered by the positive part of `d` and then
by `e`; the remaining vector is split according to its deficit `k - e2` in the last coordinate. -/
def integerCoefficient (v : Vec5) : Atom → Int :=
  let k := clamp v.d.neg
  let r := clamp v.b.neg
  let s := clamp v.c.neg
  let D := v.d.add k
  let q1 := clamp (D.sub r)
  let q2 := clamp (D.sub s)
  let x := D.sub q1
  let y := r.sub x
  let x' := D.sub q2
  let y' := s.sub x'
  let e1 := (v.e.sub y).sub y'
  let g := clamp (e1.sub k)
  let e2 := e1.sub g
  let deficit := k.sub e2
  let B := ((v.b.add r).sub s).sub deficit
  let C := ((v.c.add s).sub r).sub deficit
  let w := clamp ((e2.sub B).sub C)
  let q3 := clamp (B.sub (e2.sub w))
  let p := B.sub q3
  let p' := (e2.sub w).sub p
  Atom.rec (v.a.sub k) q3 (C.sub p') ((D.sub x).sub x') g (deficit.sub w) x x' y y' p p' w

/-- The natural multiplicities of the decomposition. -/
def multiplicity (v : Vec5) (i : Atom) : Nat := (integerCoefficient v i).toNat

/-- The expression form of a weighted sum. -/
def sumForm (coefficient : Atom → Expr) : List Atom → Form :=
  List.rec (Form.constant .zero) (fun i _ rest =>
    ⟨((coefficient i).mul (.const (atom i).a)).add rest.a,
      ((coefficient i).mul (.const (atom i).b)).add rest.b,
      ((coefficient i).mul (.const (atom i).c)).add rest.c,
      ((coefficient i).mul (.const (atom i).d)).add rest.d,
      ((coefficient i).mul (.const (atom i).e)).add rest.e⟩)

private theorem ofNat_toNat {a : Int} (h : Int.NonNeg a) : Eq (.ofNat a.toNat) a :=
  Int.NonNeg.rec (motive := fun a _ => Eq (.ofNat a.toNat) a) (fun _ => rfl) h

private theorem weightedSum_congr (f g : Atom → Int) (h : ∀ i, Eq (f i) (g i)) (l : List Atom) :
    Eq (weightedSum f l) (weightedSum g l) :=
  List.rec (motive := fun l => Eq (weightedSum f l) (weightedSum g l)) rfl
    (fun i _ ih => Eq.map₂ (fun (k : Int) (w : Vec5) => ((atom i).scale k).add w) (h i) ih) l

private def vr (i : Nat) : Expr := .var i

/-- The expressions behind the decomposition, over the five coordinates and the eight clamped
values: the five intermediate quantities and then the thirteen coefficients. -/
private structure Plan where
  clamps : List Alternative
  bounds : List Expr
  stages : List Expr
  coefficient : Atom → Expr

private def bound (p t : Expr) (rest : List Expr) : List Expr := .cons p (.cons (p.sub t) rest)

private def plan : Plan :=
  let b := vr 1
  let c := vr 2
  let d := vr 3
  let k := vr 5
  let r := vr 6
  let s := vr 7
  let q1 := vr 8
  let q2 := vr 9
  let g := vr 10
  let w := vr 11
  let q3 := vr 12
  let D := d.add k
  let x := D.sub q1
  let y := r.sub x
  let x' := D.sub q2
  let y' := s.sub x'
  let e1 := ((vr 4).sub y).sub y'
  let e2 := e1.sub g
  let deficit := k.sub e2
  let B := ((b.add r).sub s).sub deficit
  let C := ((c.add s).sub r).sub deficit
  let t7 := (e2.sub B).sub C
  let t8 := B.sub (e2.sub w)
  let p := B.sub q3
  let p' := (e2.sub w).sub p
  ⟨.cons (clampAlternative k d.neg) (.cons (clampAlternative r b.neg)
      (.cons (clampAlternative s c.neg) (.cons (clampAlternative q1 (D.sub r))
        (.cons (clampAlternative q2 (D.sub s)) (.cons (clampAlternative g (e1.sub k))
          (.cons (clampAlternative w t7) (.cons (clampAlternative q3 t8) .nil))))))),
    bound k d.neg (bound r b.neg (bound s c.neg (bound q1 (D.sub r) (bound q2 (D.sub s)
      (bound g (e1.sub k) (bound w t7 (bound q3 t8 .nil))))))),
    .cons e1 (.cons deficit (.cons e2 (.cons B (.cons C .nil)))),
    Atom.rec ((vr 0).sub k) q3 (C.sub p') ((D.sub x).sub x') g (deficit.sub w) x x' y y'
      p p' w⟩

/-- The five coordinates followed by the eight clamped values. -/
private def planValues (v : Vec5) : Nat → Int :=
  let k := clamp v.d.neg
  let r := clamp v.b.neg
  let s := clamp v.c.neg
  let D := v.d.add k
  let q1 := clamp (D.sub r)
  let q2 := clamp (D.sub s)
  let e1 := (v.e.sub (r.sub (D.sub q1))).sub (s.sub (D.sub q2))
  let g := clamp (e1.sub k)
  let e2 := e1.sub g
  let deficit := k.sub e2
  let B := ((v.b.add r).sub s).sub deficit
  let C := ((v.c.add s).sub r).sub deficit
  let w := clamp ((e2.sub B).sub C)
  let q3 := clamp (B.sub (e2.sub w))
  values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e (.cons k (.cons r (.cons s
    (.cons q1 (.cons q2 (.cons g (.cons w (.cons q3 .nil)))))))))))))

private def goals : List Expr :=
  List.append plan.stages (List.rec (motive := fun _ => List Expr) .nil
    (fun i _ rest => .cons (plan.coefficient i) rest) atoms)

private def certificates : List Certificate :=
      (.cons (.skip (.cases (.cases (.cases (.cases (.close 0 0 (digits 14 10000000100100))
        (.close 0 0 (digits 16 1010012100101100))) (.absurd 0 (digits 17 10010000100001001)))
        (.cases (.cases (.close 0 0 (digits 14 10000000100100)) (.close 0 0 (digits 14
        10011100101100))) (.cases (.close 0 0 (digits 20 10100000100000100100)) (.close 0 0
        (digits 21 110100000100100100100))))) (.cases (.cases (.cases (.close 0 0 (digits 14
        10000000100100)) (.close 0 0 (digits 20 11000000000100100100))) (.absurd 0 (digits 18
        100000000100000001))) (.cases (.cases (.close 0 0 (digits 14 10000000100100)) (.close 0 0
        (digits 14 10010100101100))) (.absurd 0 (digits 18 100000000100000001))))))
      (.cons (.close 0 0 (digits 20 10000000000000000000))
      (.cons (.skip (.skip (.skip (.skip (.skip (.cases (.close 0 0 (digits 13 1000000000100))
        (.close 0 0 (digits 5 10100))))))))
      (.cons (.cases (.skip (.cases (.close 0 0 (digits 19 1000010000001100100)) (.cases (.cases
        (.cases (.close 0 0 (digits 29 10000000000000000100000000100)) (.close 0 0 (digits 28
        1000100000000100100100100100))) (.absurd 0 (digits 11 10100000001))) (.cases (.cases
        (.close 0 0 (digits 29 10000000000000000100000000100)) (.close 0 0 (digits 24
        100000000000100100100100))) (.absurd 0 (digits 11 10100000001)))))) (.skip (.cases
        (.close 0 0 (digits 19 1000001000001100100)) (.close 0 0 (digits 20
        10000000000001100100)))))
      (.cons (.cases (.cases (.close 0 0 (digits 22 1000000100000010100100)) (.skip (.cases
        (.cases (.cases (.close 0 0 (digits 32 10000000000000000000100000000100)) (.close 0 0
        (digits 31 1000010000000000100100100100100))) (.cases (.close 0 0 (digits 32
        10000000000000000000100000000100)) (.close 0 0 (digits 26 10000000000000100100100100))))
        (.absurd 0 (digits 8 10100001))))) (.cases (.close 0 0 (digits 22
        1000000010000010100100)) (.close 0 0 (digits 23 10000000000000010100100))))
      (.cons (.cases (.close 0 0 (digits 11 10000000100)) (.close 0 0 (digits 9 100000100)))
      (.cons (.close 0 0 (digits 28 1000000000000000000000000000))
      (.cons (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.cases (.close 0 0 (digits 6
        100100)) (.close 0 0 (digits 31 1000000000000000000000000000100))))))))))
      (.cons (.skip (.cases (.close 0 0 (digits 28 1001000000000000001010000100)) (.close 0 0
        (digits 27 110000000000000000000000100))))
      (.cons (.close 0 0 (digits 27 100000000000000000000000000))
      (.cons (.cases (.skip (.skip (.skip (.skip (.skip (.cases (.close 0 0 (digits 21
        100000000000000100100)) (.close 0 0 (digits 15 100000000000100)))))))) (.skip (.skip
        (.skip (.skip (.skip (.cases (.close 0 0 (digits 15 201100000100100)) (.close 0 0 (digits
        15 100000000000100)))))))))
      (.cons (.skip (.skip (.skip (.cases (.close 0 0 (digits 24 100000000000000000000100))
        (.close 0 0 (digits 23 10000000000000000000100))))))
      (.cons (.skip (.skip (.skip (.skip (.cases (.close 0 0 (digits 27
        100000000000000000000000100)) (.close 0 0 (digits 24 100000000000000000000100)))))))
      (.cons (.close 0 0 (digits 28 1000000000000000000000000000))
      (.cons (.close 0 0 (digits 31 1000000000000000000000000000000))
      (.cons (.skip (.skip (.skip (.skip (.skip (.skip (.cases (.close 0 0 (digits 15
        100010000000100)) (.cases (.close 0 0 (digits 19 1000000000000100100)) (.close 0 0
        (digits 18 100000000000000100))))))))))
      (.cons (.close 0 0 (digits 39 100000000000000000000000000000000000000))
      (.cons (.close 0 0 (digits 37 1000000000000000000000000000000000000))
      .nil))))))))))))))))))

private theorem coefficients_nonneg (v : Vec5) (h : Admissible v) :
    ∀ i : Atom, Int.NonNeg (integerCoefficient v i) :=
  let env := planValues v
  have alternatives : AllHold env plan.clamps :=
    ⟨clamp_cases env _ _ rfl, clamp_cases env _ _ rfl, clamp_cases env _ _ rfl,
      clamp_cases env _ _ rfl, clamp_cases env _ _ rfl, clamp_cases env _ _ rfl,
      clamp_cases env _ _ rfl, clamp_cases env _ _ rfl, True.intro⟩
  have all : AllNonneg env (List.append Form.variables.conditions plan.bounds) :=
    match h with
    | ⟨h0, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h0, h1, h2, h3, h4, h5, h6, clamp_nonneg _, clamp_ge _, clamp_nonneg _, clamp_ge _,
        clamp_nonneg _, clamp_ge _, clamp_nonneg _, clamp_ge _, clamp_nonneg _, clamp_ge _,
        clamp_nonneg _, clamp_ge _, clamp_nonneg _, clamp_ge _, clamp_nonneg _, clamp_ge _,
        True.intro⟩
  match chain env plan.clamps alternatives goals certificates _ rfl all with
  | ⟨_, _, _, _, _, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, _⟩ =>
    Atom.rec g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13

private theorem integer_decomposition (v : Vec5) :
    Eq (weightedSum (integerCoefficient v) atoms) v :=
  let env := planValues v
  let y := sumForm plan.coefficient atoms
  let x := Form.variables
  Vec5.ext (Expr.certify env y.a x.a rfl) (Expr.certify env y.b x.b rfl)
    (Expr.certify env y.c x.c rfl) (Expr.certify env y.d x.d rfl) (Expr.certify env y.e x.e rfl)

/-- The algorithm writes every admissible integer vector as a sum of the thirteen vectors with
natural multiplicities. -/
theorem combination_multiplicity (v : Vec5) (h : Admissible v) :
    Eq (combination (multiplicity v)) v :=
  (weightedSum_congr _ _ (fun i => ofNat_toNat (coefficients_nonneg v h i)) atoms).trans
    (integer_decomposition v)

private theorem add_zero (v : Vec5) : Eq (v.add .zero) v :=
  Vec5.ext (Int.add_zero v.a) (Int.add_zero v.b) (Int.add_zero v.c) (Int.add_zero v.d)
    (Int.add_zero v.e)

private theorem zero_add (v : Vec5) : Eq (Vec5.zero.add v) v :=
  Vec5.ext (Int.zero_add v.a) (Int.zero_add v.b) (Int.zero_add v.c) (Int.zero_add v.d)
    (Int.zero_add v.e)

private theorem scale_zero_add (v w : Vec5) : Eq ((v.scale (.ofNat 0)).add w) w :=
  let part := fun a b : Int => (congrArg (fun t : Int => t.add b) (Int.zero_mul a)).trans
    (Int.zero_add b)
  Vec5.ext (part v.a w.a) (part v.b w.b) (part v.c w.c) (part v.d w.d) (part v.e w.e)

private theorem scale_succ_add (k : Nat) (v w : Vec5) :
    Eq ((v.scale (.ofNat k.succ)).add w) (v.add ((v.scale (.ofNat k)).add w)) :=
  let part := fun a b : Int =>
    let env := values (.cons a (.cons b (.cons (.ofNat k) .nil)))
    Expr.certify env ((((Expr.var 2).add (.const Int.one)).mul (.var 0)).add (.var 1))
      ((Expr.var 0).add (((Expr.var 2).mul (.var 0)).add (.var 1))) rfl
  Vec5.ext (part v.a w.a) (part v.b w.b) (part v.c w.c) (part v.d w.d) (part v.e w.e)

private theorem dot_scale (i : Index) (k : Int) (v : Vec5) :
    Eq ((row i).dot (v.scale k)) (k.mul ((row i).dot v)) :=
  let x := Form.variables
  let y : Form := ⟨(Expr.var 5).mul x.a, (Expr.var 5).mul x.b, (Expr.var 5).mul x.c,
    (Expr.var 5).mul x.d, (Expr.var 5).mul x.e⟩
  let r := Form.constant (row i)
  let law := fun i : Index => Eq ((Form.constant (row i)).dot y).normalize
    ((Expr.var 5).mul ((Form.constant (row i)).dot x)).normalize
  Expr.certify (v.pairValues ⟨k, k, k, k, k⟩) (r.dot y) ((Expr.var 5).mul (r.dot x))
    (Index.rec (motive := law) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl i)

/-- The zero vector satisfies the seven inequalities. -/
theorem admissible_zero : Admissible .zero :=
  ⟨.mk 0, .mk 0, .mk 0, .mk 0, .mk 0, .mk 0, .mk 0⟩

/-- Sums of admissible vectors are admissible. -/
theorem admissible_add {v w : Vec5} (hv : Admissible v) (hw : Admissible w) :
    Admissible (v.add w) :=
  (readings_nonneg_iff (v.add w)).mp (fun i => Eq.subst (motive := Int.NonNeg)
    (dot_add i v w).symm (Int.nonneg_add ((readings_nonneg_iff v).mpr hv i)
      ((readings_nonneg_iff w).mpr hw i)))

/-- Every one of the thirteen vectors is admissible. -/
theorem atom_admissible (i : Atom) : Admissible (atom i) :=
  Atom.rec (motive := fun i => Admissible (atom i))
    ⟨.mk 1, .mk 0, .mk 1, .mk 0, .mk 0, .mk 0, .mk 0⟩
    ⟨.mk 0, .mk 0, .mk 0, .mk 1, .mk 1, .mk 1, .mk 0⟩
    ⟨.mk 0, .mk 0, .mk 0, .mk 1, .mk 1, .mk 0, .mk 1⟩
    ⟨.mk 0, .mk 0, .mk 1, .mk 0, .mk 1, .mk 1, .mk 1⟩
    ⟨.mk 0, .mk 1, .mk 0, .mk 0, .mk 0, .mk 1, .mk 1⟩
    ⟨.mk 1, .mk 0, .mk 0, .mk 2, .mk 1, .mk 0, .mk 0⟩
    ⟨.mk 0, .mk 0, .mk 1, .mk 0, .mk 1, .mk 0, .mk 2⟩
    ⟨.mk 0, .mk 0, .mk 1, .mk 0, .mk 1, .mk 2, .mk 0⟩
    ⟨.mk 0, .mk 1, .mk 0, .mk 0, .mk 0, .mk 0, .mk 2⟩
    ⟨.mk 0, .mk 1, .mk 0, .mk 0, .mk 0, .mk 2, .mk 0⟩
    ⟨.mk 1, .mk 1, .mk 0, .mk 1, .mk 0, .mk 1, .mk 0⟩
    ⟨.mk 1, .mk 1, .mk 0, .mk 1, .mk 0, .mk 0, .mk 1⟩
    ⟨.mk 2, .mk 1, .mk 0, .mk 2, .mk 0, .mk 0, .mk 0⟩ i

private theorem scale_admissible (n : Nat) {v : Vec5} (h : Admissible v) :
    Admissible (v.scale (.ofNat n)) :=
  (readings_nonneg_iff _).mp (fun i => Eq.subst (motive := Int.NonNeg)
    (dot_scale i (.ofNat n) v).symm
    (Int.nonneg_mul (.mk n) ((readings_nonneg_iff v).mpr h i)))

private theorem weightedSum_admissible (n : Atom → Nat) (l : List Atom) :
    Admissible (weightedSum (fun i => .ofNat (n i)) l) :=
  List.rec (motive := fun l => Admissible (weightedSum (fun i => .ofNat (n i)) l))
    admissible_zero
    (fun i _ ih => admissible_add (scale_admissible (n i) (atom_admissible i)) ih) l

/-- An integer vector satisfies the seven inequalities exactly when it is a sum of the thirteen
vectors with natural multiplicities. -/
theorem admissible_iff_combination (v : Vec5) :
    Iff (Admissible v) (Exists (fun n : Atom → Nat => Eq v (combination n))) :=
  Iff.intro (fun h => Exists.intro (multiplicity v) (combination_multiplicity v h).symm)
    (fun ⟨n, h⟩ => Eq.subst (motive := Admissible) h.symm (weightedSum_admissible n atoms))

/-- The decomposition into the thirteen vectors is not unique: twice the fourth coordinate vector
is also the sum of the two signed vectors `u` and `ub`. -/
theorem combination_not_injective :
    Exists (fun n : Atom → Nat => Exists (fun m : Atom → Nat =>
      And (Eq (combination n) (combination m)) (Not (Eq (n .e4) (m .e4))))) :=
  let first : Atom → Nat := Atom.rec 0 0 0 2 0 0 0 0 0 0 0 0 0
  let second : Atom → Nat := Atom.rec 0 0 0 0 0 0 1 1 0 0 0 0 0
  have same : Eq (combination first) (combination second) := Vec5.ext rfl rfl rfl rfl rfl
  have differ : Not (Eq 2 0) := Nat.succ_ne_zero 1
  ⟨first, second, same, differ⟩

/-- A nonzero admissible vector that is not a sum of two nonzero admissible vectors. -/
def Indecomposable (v : Vec5) : Prop :=
  And (Admissible v) (And (Not (Eq v .zero))
    (∀ x y : Vec5, Admissible x → Admissible y → Eq v (x.add y) → Or (Eq x .zero) (Eq y .zero)))

/-- An admissible vector whose first reading is at most zero is the zero vector. -/
theorem eq_zero_of_order_nonpos (v : Vec5) (h : Admissible v)
    (small : Int.NonNeg ((((row .i1).dot v).sub Int.one).neg.sub Int.one)) : Eq v .zero :=
  let x := Form.variables
  let z := Form.constant .zero
  let hs : List Expr := .cons ((((Form.constant (row .i1)).dot x).sub (.const Int.one)).neg.sub
    (.const Int.one)) x.conditions
  have all : AllNonneg v.values hs := And.intro small ((x.conditions_iff v.values).mpr h)
  Vec5.ext
    (equal v.values x.a z.a hs (.close 0 0 (digits 8 11200301)) (.close 0 0 (digits 2 10)) rfl
      rfl all)
    (equal v.values x.b z.b hs (.close 2 0 (digits 8 30001201)) (.close 0 0 (digits 7 1300411))
      rfl rfl all)
    (equal v.values x.c z.c hs (.close 2 0 (digits 7 3001201)) (.close 0 0 (digits 8 10300411))
      rfl rfl all)
    (equal v.values x.d z.d hs (.close 3 0 (digits 5 30511)) (.close 4 0 (digits 8 55102002)) rfl
      rfl all)
    (equal v.values x.e z.e hs (.close 4 0 (digits 6 301001)) (.close 0 0 (digits 3 100)) rfl rfl
      all)

/-- The conditions on two admissible vectors, both of first reading at least one, whose sum is
the given vector. The second vector is the difference. -/
private def splitConditions (v : Vec5) : List Expr :=
  let x := Form.variables
  let y : Form := ⟨(Expr.const v.a).sub x.a, (Expr.const v.b).sub x.b, (Expr.const v.c).sub x.c,
    (Expr.const v.d).sub x.d, (Expr.const v.e).sub x.e⟩
  List.append x.conditions (List.append y.conditions
    (.cons (((Form.constant (row .i1)).dot x).sub (.const Int.one))
      (.cons (((Form.constant (row .i1)).dot y).sub (.const Int.one)) .nil)))

private def difference (v x : Vec5) : Vec5 :=
  ⟨v.a.sub x.a, v.b.sub x.b, v.c.sub x.c, v.d.sub x.d, v.e.sub x.e⟩

private theorem difference_add (x y : Vec5) : Eq (difference (x.add y) x) y :=
  let part := fun a b : Int => (congrArg (fun t : Int => t.sub a) (Int.add_comm a b)).trans
    (Int.add_sub_cancel b a)
  Vec5.ext (part x.a y.a) (part x.b y.b) (part x.c y.c) (part x.d y.d) (part x.e y.e)

private theorem atom_split (i : Atom) (x y : Vec5) (hx : Admissible x) (hy : Admissible y)
    (sum : Eq (atom i) (x.add y)) : Or (Eq x .zero) (Eq y .zero) :=
  let order := fun v : Vec5 => ((row .i1).dot v).sub Int.one
  have rest : Eq (difference (atom i) x) y :=
    (congrArg (fun v => difference v x) sum).trans (difference_add x y)
  let refuteSplit := fun (i : Atom) (c : Certificate)
      (ok : Eq (c.check (.const (.negSucc 0)) (splitConditions (atom i))) Bool.true)
      (hy : Admissible (difference (atom i) x)) (ox : Int.NonNeg (order x))
      (oy : Int.NonNeg (order (difference (atom i) x))) =>
    have all : AllNonneg x.values (splitConditions (atom i)) :=
      match hx, hy with
      | ⟨h0, h1, h2, h3, h4, h5, h6⟩, ⟨k0, k1, k2, k3, k4, k5, k6⟩ =>
        ⟨h0, h1, h2, h3, h4, h5, h6, k0, k1, k2, k3, k4, k5, k6, ox, oy, True.intro⟩
    refute x.values _ c ok all
  let X := Form.variables
  have clash : ∀ i : Atom, Admissible (difference (atom i) x) → Int.NonNeg (order x) →
      Int.NonNeg (order (difference (atom i) x)) → False := Atom.rec
    (refuteSplit .e1 (.close 0 0 (digits 16 1100000000000000)) rfl)
    (refuteSplit .e3 (.split (X.b.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000030001203)) (.close 0 0 (digits 16 1300012000000003))) rfl)
    (refuteSplit .e3b (.split (X.c.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000003001203)) (.close 0 0 (digits 16 1030012000000003))) rfl)
    (refuteSplit .e4 (.split (X.d.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000000030514)) (.close 0 0 (digits 16 1000305100000004))) rfl)
    (refuteSplit .e5 (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000000301005)) (.close 0 0 (digits 16 1000340000000035))) rfl)
    (refuteSplit .t (.split (X.a.sub (.const Int.one)) (.close 0 0 (digits 17 10000021033000003))
      (.close 0 0 (digits 16 1330000000002103))) rfl)
    (refuteSplit .u (.split (X.d.sub (.const Int.one)) (.close 0 0 (digits 17 10000000000030514))
      (.close 0 0 (digits 16 1000305100000004))) rfl)
    (refuteSplit .ub (.split (X.d.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000000030514)) (.close 0 0 (digits 16 1000305100000004))) rfl)
    (refuteSplit .v (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17 10000000000301005))
      (.close 0 0 (digits 16 1000340000000035))) rfl)
    (refuteSplit .vb (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000000301005)) (.close 0 0 (digits 16 1000340000000035))) rfl)
    (refuteSplit .w (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17 10000000000301005))
      (.close 0 0 (digits 16 1003010000000005))) rfl)
    (refuteSplit .wb (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17
      10000000000301005)) (.close 0 0 (digits 16 1003010000000005))) rfl)
    (refuteSplit .z (.split (X.e.sub (.const Int.one)) (.close 0 0 (digits 17 10000000000301005))
      (.close 0 0 (digits 16 1003010000000005))) rfl)
  (sign_cases (order x)).elim
    (fun ox => (sign_cases (order y)).elim
      (fun oy => False.elim (clash i (Eq.subst (motive := Admissible) rest.symm hy) ox
        (Eq.subst (motive := fun v => Int.NonNeg (order v)) rest.symm oy)))
      (fun oy => Or.inr (eq_zero_of_order_nonpos y hy oy)))
    (fun ox => Or.inl (eq_zero_of_order_nonpos x hx ox))

private theorem atom_order_ne_zero (i : Atom) : Not (Eq ((row .i1).dot (atom i)) Int.zero) :=
  let law := fun i : Atom => Not (Eq ((row .i1).dot (atom i)) Int.zero)
  Atom.rec (motive := law)
    (Int.ofNat_succ_ne_zero 0) (Int.ofNat_succ_ne_zero 2) (Int.ofNat_succ_ne_zero 2)
      (Int.ofNat_succ_ne_zero 3) (Int.ofNat_succ_ne_zero 4) (Int.ofNat_succ_ne_zero 2)
      (Int.ofNat_succ_ne_zero 3) (Int.ofNat_succ_ne_zero 3) (Int.ofNat_succ_ne_zero 4)
      (Int.ofNat_succ_ne_zero 4) (Int.ofNat_succ_ne_zero 4) (Int.ofNat_succ_ne_zero 4)
      (Int.ofNat_succ_ne_zero 4) i

/-- Each of the thirteen vectors is indecomposable. -/
theorem atom_indecomposable (i : Atom) : Indecomposable (atom i) :=
  And.intro (atom_admissible i) (And.intro
    (fun h => atom_order_ne_zero i (congrArg (fun v => (row .i1).dot v) h)) (atom_split i))

private theorem weightedSum_cases (n : Atom → Nat) (l : List Atom) :
    Or (Eq (weightedSum (fun i => .ofNat (n i)) l) .zero)
      (Exists (fun i => Exists (fun w => And (Admissible w)
        (Eq (weightedSum (fun i => .ofNat (n i)) l) ((atom i).add w))))) :=
  List.rec (motive := fun l => Or (Eq (weightedSum (fun i => .ofNat (n i)) l) .zero)
      (Exists (fun i => Exists (fun w => And (Admissible w)
        (Eq (weightedSum (fun i => .ofNat (n i)) l) ((atom i).add w))))))
    (Or.inl rfl)
    (fun i l ih =>
      let rest := weightedSum (fun i => .ofNat (n i)) l
      let law := fun k : Nat => Or (Eq (((atom i).scale (.ofNat k)).add rest) .zero)
        (Exists (fun i' => Exists (fun w => And (Admissible w)
          (Eq (((atom i).scale (.ofNat k)).add rest) ((atom i').add w)))))
      Nat.rec (motive := law)
        (Eq.subst (motive := fun v => Or (Eq v .zero) (Exists (fun i' => Exists (fun w =>
            And (Admissible w) (Eq v ((atom i').add w)))))) (scale_zero_add (atom i) rest).symm ih)
        (fun k _ => Or.inr ⟨i, ((atom i).scale (.ofNat k)).add rest,
          admissible_add (scale_admissible k (atom_admissible i)) (weightedSum_admissible n l),
          scale_succ_add k (atom i) rest⟩) (n i)) l

/-- The indecomposable vectors are exactly the thirteen listed ones. -/
theorem indecomposable_iff_atom (v : Vec5) :
    Iff (Indecomposable v) (Exists (fun i : Atom => Eq v (atom i))) :=
  Iff.intro
    (fun ⟨admissible, nonzero, split⟩ =>
      have same := combination_multiplicity v admissible
      (weightedSum_cases (multiplicity v) atoms).elim
        (fun h => False.elim (nonzero (same.symm.trans h)))
        (fun ⟨i, w, hw, h⟩ =>
          have sum := same.symm.trans h
          (split (atom i) w (atom_admissible i) hw sum).elim
            (fun z => False.elim ((atom_indecomposable i).right.left z))
            (fun z => ⟨i, sum.trans ((congrArg (atom i).add z).trans (add_zero (atom i)))⟩)))
    (fun ⟨i, h⟩ => Eq.subst (motive := Indecomposable) h.symm (atom_indecomposable i))

/-- The sum of a list of vectors. -/
def sumList : List Vec5 → Vec5 := List.rec .zero (fun v _ rest => v.add rest)

/-- Any set of admissible vectors whose finite sums give all admissible vectors contains the
thirteen vectors, so they form the unique minimal generating set. -/
theorem atom_mem_generating_set (S : Vec5 → Prop) (inside : ∀ v, S v → Admissible v)
    (generates : ∀ v, Admissible v →
      Exists (fun l : List Vec5 => And (∀ x, List.Mem x l → S x) (Eq v (sumList l))))
    (i : Atom) : S (atom i) :=
  let law := fun l : List Vec5 => (∀ x, List.Mem x l → S x) → Eq (atom i) (sumList l) → S (atom i)
  have sums_admissible : ∀ l : List Vec5, (∀ x, List.Mem x l → S x) → Admissible (sumList l) :=
    List.rec (motive := fun l => (∀ x, List.Mem x l → S x) → Admissible (sumList l))
      (fun _ => admissible_zero)
      (fun v l ih all => admissible_add (inside v (all v (.head l)))
        (ih (fun x m => all x (.tail v m))))
  have core : ∀ l, law l := List.rec
    (fun _ h => False.elim ((atom_indecomposable i).right.left h))
    (fun v l ih all h =>
      have tail := fun x m => all x (.tail v m)
      ((atom_indecomposable i).right.right v (sumList l) (inside v (all v (.head l)))
        (sums_admissible l tail) h).elim
        (fun z => ih tail (h.trans ((congrArg (fun t : Vec5 => t.add (sumList l)) z).trans
          (zero_add (sumList l)))))
        (fun z => Eq.subst (motive := S) ((h.trans ((congrArg v.add z).trans (add_zero v))).symm)
          (all v (.head l))))
  match generates (atom i) (atom_admissible i) with
  | ⟨l, all, h⟩ => core l all h

end Omega.SevenInequalities
