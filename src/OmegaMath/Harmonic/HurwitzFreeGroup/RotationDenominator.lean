/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Geometry.Cayley3D.Denominator
public import OmegaMath.Harmonic.HurwitzFreeGroup.SplitRing

/-!
Omega original.

The rotation of a word in the six norm-five quaternions modulo five. Five to the
word length times the rotation matrix is an integer matrix of rank at most one
modulo five, with an explicit scalar that vanishes exactly when a letter is
followed by its inverse. The rotation of a reduced word therefore has exact
denominator five to the word length.
-/

noncomputable section

@[expose] public section

namespace Omega.Hurwitz.FreeGroup

open Geometry.Cayley3D (adjointMatrixNum adjointMatrix adjointMatrixNum_mul adjointMatrix_den
  rotation_clears_of_dvd normSq_dvd_of_rotation_clears)
open Quaternion.Polynomial (Expr Values)

/-- Three residues modulo five. -/
structure Vector5 where
  x : Residue
  y : Residue
  z : Residue

namespace Vector5

def dot (a b : Vector5) : Residue := (a.x.mul b.x).add ((a.y.mul b.y).add (a.z.mul b.z))

theorem ext {a b : Vector5} (hx : Eq a.x b.x) (hy : Eq a.y b.y) (hz : Eq a.z b.z) : Eq a b :=
  (congrArg (fun x => Vector5.mk x a.y a.z) hx).trans (Eq.map₂ (Vector5.mk b.x) hy hz)

end Vector5

/-- A three by three matrix of residues modulo five, stored by rows. -/
structure Rotation5 where
  row1 : Vector5
  row2 : Vector5
  row3 : Vector5

namespace Rotation5

def zero : Rotation5 :=
  ⟨⟨.zero, .zero, .zero⟩, ⟨.zero, .zero, .zero⟩, ⟨.zero, .zero, .zero⟩⟩

/-- The product of a row with a matrix. -/
def rowMul (v : Vector5) (b : Rotation5) : Vector5 :=
  ⟨v.dot ⟨b.row1.x, b.row2.x, b.row3.x⟩, v.dot ⟨b.row1.y, b.row2.y, b.row3.y⟩,
    v.dot ⟨b.row1.z, b.row2.z, b.row3.z⟩⟩

def mul (a b : Rotation5) : Rotation5 := ⟨rowMul a.row1 b, rowMul a.row2 b, rowMul a.row3 b⟩

/-- One row of the scalar multiple of a column times a row. -/
def outerRow (c a : Residue) (v : Vector5) : Vector5 :=
  ⟨(c.mul a).mul v.x, (c.mul a).mul v.y, (c.mul a).mul v.z⟩

/-- The scalar multiple of a column times a row. -/
def outer (c : Residue) (u v : Vector5) : Rotation5 :=
  ⟨outerRow c u.x v, outerRow c u.y v, outerRow c u.z v⟩

theorem ext {a b : Rotation5} (h1 : Eq a.row1 b.row1) (h2 : Eq a.row2 b.row2)
    (h3 : Eq a.row3 b.row3) : Eq a b :=
  (congrArg (fun r => Rotation5.mk r a.row2 a.row3) h1).trans (Eq.map₂ (Rotation5.mk b.row1) h2 h3)

/-- Coordinatewise reduction of an integer vector. -/
def reduceRow (v : Vec3) : Vector5 :=
  ⟨Residue.ofInt v.x, Residue.ofInt v.y, Residue.ofInt v.z⟩

/-- Entrywise reduction of an integer matrix. -/
def reduce (a : Mat3) : Rotation5 :=
  ⟨reduceRow a.row1, reduceRow a.row2, reduceRow a.row3⟩

theorem reduce_mul (a b : Mat3) : Eq (reduce (a.mul b)) ((reduce a).mul (reduce b)) :=
  let entry := fun u v : Vec3 =>
    ((Residue.ofInt_add (u.x.mul v.x) ((u.y.mul v.y).add (u.z.mul v.z))).trans
      (Eq.map₂ Residue.add (Residue.ofInt_mul u.x v.x)
        ((Residue.ofInt_add (u.y.mul v.y) (u.z.mul v.z)).trans
          (Eq.map₂ Residue.add (Residue.ofInt_mul u.y v.y) (Residue.ofInt_mul u.z v.z)))))
  let t := b.transpose
  let row := fun u : Vec3 =>
    (Vector5.ext (entry u t.row1) (entry u t.row2) (entry u t.row3) :
      Eq (reduceRow ⟨u.dot3 t.row1, u.dot3 t.row2, u.dot3 t.row3⟩)
        (rowMul (reduceRow u) (reduce b)))
  ext (row a.row1) (row a.row2) (row a.row3)

private theorem outer_term (a b c x p : Residue) :
    Eq (((Residue.one.mul a).mul x).mul ((c.mul p).mul b)) ((((x.mul p).mul c).mul a).mul b) :=
  have inner : Eq (x.mul (c.mul p)) ((x.mul p).mul c) :=
    (congrArg x.mul (Residue.mul_comm c p)).trans (Residue.mul_assoc x p c).symm
  (congrArg (fun t : Residue => (t.mul x).mul ((c.mul p).mul b)) (Residue.one_mul a)).trans
    ((Residue.mul_assoc (a.mul x) (c.mul p) b).symm.trans
      (congrArg (fun t : Residue => t.mul b) ((Residue.mul_assoc a x (c.mul p)).trans
        ((congrArg a.mul inner).trans (Residue.mul_comm a ((x.mul p).mul c))))))

private theorem outer_entry (a b c : Residue) (v u : Vector5) :
    Eq (((((Residue.one.mul a).mul v.x).mul ((c.mul u.x).mul b))).add
        ((((Residue.one.mul a).mul v.y).mul ((c.mul u.y).mul b)).add
          (((Residue.one.mul a).mul v.z).mul ((c.mul u.z).mul b))))
      ((((v.dot u).mul c).mul a).mul b) :=
  let f := fun t : Residue => ((t.mul c).mul a).mul b
  let additive := fun s t : Residue =>
    ((congrArg (fun r : Residue => (r.mul a).mul b) (Residue.add_mul s t c)).trans
      ((congrArg (fun r : Residue => r.mul b) (Residue.add_mul (s.mul c) (t.mul c) a)).trans
        (Residue.add_mul ((s.mul c).mul a) ((t.mul c).mul a) b)) :
      Eq (f (s.add t)) ((f s).add (f t)))
  let x := v.x.mul u.x
  let y := v.y.mul u.y
  let z := v.z.mul u.z
  (Eq.map₂ Residue.add (outer_term a b c v.x u.x)
    (Eq.map₂ Residue.add (outer_term a b c v.y u.y) (outer_term a b c v.z u.z))).trans
    ((additive x (y.add z)).trans (congrArg (f x).add (additive y z))).symm

theorem outer_mul (c : Residue) (u v s t : Vector5) :
    Eq ((outer .one u v).mul (outer c s t)) (outer ((v.dot s).mul c) u t) :=
  let row := fun a : Residue =>
    (Vector5.ext (outer_entry a t.x c v s) (outer_entry a t.y c v s) (outer_entry a t.z c v s) :
      Eq (rowMul (outerRow .one a v) (outer c s t)) (outerRow ((v.dot s).mul c) a t))
  ext (row u.x) (row u.y) (row u.z)

end Rotation5

/-- The column factor of five times the rotation of a letter modulo five. -/
def rotationColumn : Generator → Vector5 :=
  Generator.rec ⟨.zero, .one, .two⟩ ⟨.zero, .one, .three⟩ ⟨.one, .zero, .three⟩
    ⟨.one, .zero, .two⟩ ⟨.one, .two, .zero⟩ ⟨.one, .three, .zero⟩

/-- The row factor of five times the rotation of a letter modulo five. -/
def rotationRow : Generator → Vector5 :=
  Generator.rec ⟨.zero, .two, .one⟩ ⟨.zero, .two, .four⟩ ⟨.two, .zero, .four⟩
    ⟨.two, .zero, .one⟩ ⟨.two, .one, .zero⟩ ⟨.two, .four, .zero⟩

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
/-- Five times the rotation matrix of each letter is a column times a row modulo five. -/
theorem generator_rotation_rank_one (g : Generator) :
    Eq (Rotation5.reduce (adjointMatrixNum (generatorQuat g)))
      (Rotation5.outer .one (rotationColumn g) (rotationRow g)) :=
  Generator.rec rfl rfl rfl rfl rfl rfl g

/-- The scalar at the junction of two consecutive letters. -/
def junction (g h : Generator) : Residue := (rotationRow g).dot (rotationColumn h)

/-- Among the 36 junction scalars exactly those of the six inverse pairs vanish. -/
theorem junction_isZero (g h : Generator) : Eq (junction g h).isZero (g.isOpposite h) :=
  let P := fun (a b : Generator) => Eq (junction a b).isZero (a.isOpposite b)
  (Generator.rec (motive := fun a => ∀ b, P a b)
    (Generator.rec (motive := P .iPos) rfl rfl rfl rfl rfl rfl)
    (Generator.rec (motive := P .iNeg) rfl rfl rfl rfl rfl rfl)
    (Generator.rec (motive := P .jPos) rfl rfl rfl rfl rfl rfl)
    (Generator.rec (motive := P .jNeg) rfl rfl rfl rfl rfl rfl)
    (Generator.rec (motive := P .kPos) rfl rfl rfl rfl rfl rfl)
    (Generator.rec (motive := P .kNeg) rfl rfl rfl rfl rfl rfl) g) h

/-- The product of the junction scalars of a word with a given first letter. -/
def junctionProduct (g : Generator) (w : Word) : Residue :=
  Word.rec (motive := fun _ => Generator → Residue) (fun _ => .one)
    (fun h _ rest g => (junction g h).mul (rest h)) w g

/-- The last letter of a word with a given first letter. -/
def lastLetter (g : Generator) (w : Word) : Generator :=
  Word.rec (motive := fun _ => Generator → Generator) (fun g => g) (fun h _ rest _ => rest h) w g

/-- For every nonempty word, five to the word length times the rotation matrix is, modulo
five, the product of the junction scalars times the column of the first letter times the
row of the last letter. -/
theorem word_rotation_rank_one (g : Generator) (w : Word) :
    Eq (Rotation5.reduce (adjointMatrixNum (evalQuat (.cons g w))))
      (Rotation5.outer (junctionProduct g w) (rotationColumn g) (rotationRow (lastLetter g w))) :=
  Word.rec (motive := fun w => ∀ g,
      Eq (Rotation5.reduce (adjointMatrixNum (evalQuat (.cons g w))))
        (Rotation5.outer (junctionProduct g w) (rotationColumn g) (rotationRow (lastLetter g w))))
    (fun g => (congrArg (fun q => Rotation5.reduce (adjointMatrixNum q))
      ((Quaternion.mul_scalar Int.one (generatorQuat g)).trans
        (Quaternion.scale_one (generatorQuat g)))).trans (generator_rotation_rank_one g))
    (fun h tail ih g =>
      let a := generatorQuat g
      let q := evalQuat (.cons h tail)
      (congrArg Rotation5.reduce (adjointMatrixNum_mul a q)).trans
        ((Rotation5.reduce_mul (adjointMatrixNum a) (adjointMatrixNum q)).trans
          ((Eq.map₂ Rotation5.mul (generator_rotation_rank_one g) (ih h)).trans
            (Rotation5.outer_mul (junctionProduct h tail) (rotationColumn g) (rotationRow g)
              (rotationColumn h) (rotationRow (lastLetter h tail)))))) w g

private theorem zero_or_ne (r : Residue) : Or (Eq r .zero) (Not (Eq r .zero)) :=
  let ne := fun (r : Residue) (nonzero : Eq r.isZero .false) (h : Eq r .zero) =>
    Residue.false_ne_true (nonzero.symm.trans (congrArg Residue.isZero h))
  Residue.rec (motive := fun r => Or (Eq r .zero) (Not (Eq r .zero)))
    (Or.inl rfl) (Or.inr (ne .one rfl)) (Or.inr (ne .two rfl)) (Or.inr (ne .three rfl))
    (Or.inr (ne .four rfl)) r

private theorem junction_ne_zero_iff (g h : Generator) :
    Iff (Not (Eq (junction g h) .zero)) (Eq (g.isOpposite h) .false) :=
  Iff.intro
    (fun ne => (junction_isZero g h).symm.trans
      (bool_false_of_not_true (junction g h).isZero (fun e => ne (Residue.zero_of_isZero e))))
    (fun e zero => Residue.false_ne_true
      ((e.symm.trans (junction_isZero g h).symm).trans (congrArg Residue.isZero zero)))

/-- The product of the junction scalars is nonzero exactly when the word is reduced. -/
theorem junctionProduct_ne_zero_iff (g : Generator) (w : Word) :
    Iff (Not (Eq (junctionProduct g w) .zero)) (IsReduced (.cons g w)) :=
  Word.rec (motive := fun w => ∀ g,
      Iff (Not (Eq (junctionProduct g w) .zero)) (IsReduced (.cons g w)))
    (fun _ => Iff.intro (fun _ => And.intro True.intro True.intro)
      (fun _ h => Residue.false_ne_true (congrArg Residue.isZero h)))
    (fun h tail ih g =>
      let j := junction g h
      let r := junctionProduct h tail
      Iff.intro
        (fun ne => And.intro
          ((junction_ne_zero_iff g h).mp (fun e =>
            ne ((congrArg (fun a : Residue => a.mul r) e).trans (Residue.zero_mul r))))
          ((ih h).mp (fun e => ne (congrArg j.mul e))))
        (fun reduced => Residue.mul_ne_zero ((junction_ne_zero_iff g h).mpr reduced.left)
          ((ih h).mpr reduced.right))) w g

private theorem column_unit (g : Generator) :
    Or (Eq (rotationColumn g).x .one) (Eq (rotationColumn g).y .one) :=
  Generator.rec (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) g

private theorem row_unit (g : Generator) :
    Or (Eq (rotationRow g).x .two) (Eq (rotationRow g).y .two) :=
  Generator.rec (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) g

private theorem outer_zero_scalar (c : Residue) (g h : Generator)
    (zero : Eq (Rotation5.outer c (rotationColumn g) (rotationRow h)) Rotation5.zero) :
    Eq c .zero :=
  let recover := fun (a b : Residue) (ha : Eq a .one) (hb : Eq b .two)
      (e : Eq ((c.mul a).mul b) .zero) =>
    (zero_or_ne c).elim (fun h => h) (fun ne => False.elim (Residue.mul_ne_zero
      (Residue.mul_ne_zero ne (fun z => Residue.false_ne_true
        (congrArg Residue.isZero (ha.symm.trans z))))
      (fun z => Residue.false_ne_true (congrArg Residue.isZero (hb.symm.trans z))) e))
  (column_unit g).elim
    (fun ha => (row_unit h).elim
      (fun hb => recover _ _ ha hb (congrArg (fun a => a.row1.x) zero))
      (fun hb => recover _ _ ha hb (congrArg (fun a => a.row1.y) zero)))
    (fun ha => (row_unit h).elim
      (fun hb => recover _ _ ha hb (congrArg (fun a => a.row2.x) zero))
      (fun hb => recover _ _ ha hb (congrArg (fun a => a.row2.y) zero)))

private theorem outer_zero (u v : Vector5) : Eq (Rotation5.outer .zero u v) Rotation5.zero :=
  let entry := fun a b : Residue =>
    (congrArg (fun t : Residue => t.mul b) (Residue.zero_mul a)).trans (Residue.zero_mul b)
  let row := fun a : Residue =>
    (Vector5.ext (entry a v.x) (entry a v.y) (entry a v.z) :
      Eq (Rotation5.outerRow .zero a v) ⟨.zero, .zero, .zero⟩)
  Rotation5.ext (row u.x) (row u.y) (row u.z)

private theorem reduced_or_zero (w : Word) :
    Or (IsReduced w) (Eq (Rotation5.reduce (adjointMatrixNum (evalQuat w))) Rotation5.zero) :=
  Word.rec (motive := fun w =>
      Or (IsReduced w) (Eq (Rotation5.reduce (adjointMatrixNum (evalQuat w))) Rotation5.zero))
    (Or.inl True.intro)
    (fun g tail _ => (zero_or_ne (junctionProduct g tail)).elim
      (fun h => Or.inr ((word_rotation_rank_one g tail).trans
        ((congrArg (fun c => Rotation5.outer c (rotationColumn g)
          (rotationRow (lastLetter g tail))) h).trans (outer_zero _ _))))
      (fun h => Or.inl ((junctionProduct_ne_zero_iff g tail).mp h))) w

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem empty_rotation_ne_zero :
    Not (Eq (Rotation5.reduce (adjointMatrixNum (evalQuat .nil))) Rotation5.zero) :=
  fun h => Residue.false_ne_true (congrArg (fun a : Rotation5 => a.row1.x.isZero) h)

/-- A word is reduced exactly when five to the word length times its rotation matrix has
an entry that is not a multiple of five. -/
theorem reduced_iff_rotation_ne_zero (w : Word) :
    Iff (IsReduced w)
      (Not (Eq (Rotation5.reduce (adjointMatrixNum (evalQuat w))) Rotation5.zero)) :=
  Iff.intro
    (Word.rec (motive := fun w => IsReduced w →
        Not (Eq (Rotation5.reduce (adjointMatrixNum (evalQuat w))) Rotation5.zero))
      (fun _ => empty_rotation_ne_zero)
      (fun g tail _ hr zero => (junctionProduct_ne_zero_iff g tail).mpr hr
        (outer_zero_scalar (junctionProduct g tail) g (lastLetter g tail)
          ((word_rotation_rank_one g tail).symm.trans zero))) w)
    (fun ne => (reduced_or_zero w).elim (fun h => h) (fun h => False.elim (ne h)))

private theorem five_of_residue_zero {a : Int} (h : Eq (Residue.ofInt a) .zero) :
    Exists fun k : Int => Eq a ((Int.ofNat five).mul k) :=
  (sub_eq_five_mul_of_ofInt_eq (a := a) (b := Int.zero) h).elim fun k e =>
    Exists.intro k ((Int.sub_zero a).symm.trans e)

private theorem powFive_ne_zero (n : Nat) : Not (Eq (powFive n) Nat.zero) :=
  Nat.rec (motive := fun n => Not (Eq (powFive n) Nat.zero)) (Nat.succ_ne_zero Nat.zero)
    (fun _ ih h => (Nat.mul_eq_zero.mp h).elim (Nat.succ_ne_zero _) ih) n

private theorem word_nonzero (w : Word) : (evalQuat w).Nonzero :=
  Quaternion.nonzero_of_normSq_ne_zero
    (fun h => powFive_ne_zero w.length ((reduced_word_normSq w).symm.trans h))

/-- The rotation matrix of a word is written over the denominator five to the word length. -/
theorem word_rotation_den (w : Word) :
    Eq (adjointMatrix (evalQuat w)).den (powFive w.length) :=
  (adjointMatrix_den (evalQuat w) (word_nonzero w)).trans (reduced_word_normSq w)

/-- A power of five that divides a product divides the first factor when the second factor
is not a multiple of five. -/
theorem powFive_dvd_of_dvd_mul (n m : Nat)
    (hm : Not (Eq (Residue.ofInt (Int.ofNat m)) .zero)) :
    ∀ a : Nat, Arithmetic.Dvd (powFive n) (a.mul m) → Arithmetic.Dvd (powFive n) a :=
  Nat.rec (motive := fun n => ∀ a : Nat,
      Arithmetic.Dvd (powFive n) (a.mul m) → Arithmetic.Dvd (powFive n) a)
    (fun a _ => Exists.intro a (Nat.one_mul a).symm)
    (fun n ih a h => h.elim fun k e =>
      let P := powFive n
      have product : Eq (a.mul m) (five.mul (P.mul k)) := e.trans (Nat.mul_assoc five P k)
      have residue : Eq ((Residue.ofInt (Int.ofNat a)).mul (Residue.ofInt (Int.ofNat m))) .zero :=
        (Residue.ofInt_mul (Int.ofNat a) (Int.ofNat m)).symm.trans
          ((congrArg (fun t => Residue.ofInt (Int.ofNat t)) product).trans
            (residue_five_mul (Int.ofNat (P.mul k))))
      have zero : Eq (Residue.ofInt (Int.ofNat a)) .zero :=
        (zero_or_ne (Residue.ofInt (Int.ofNat a))).elim (fun h => h)
          (fun ne => False.elim (Residue.mul_ne_zero ne hm residue))
      (five_of_residue_zero zero).elim fun l hl =>
        let b := l.natAbs
        have ab : Eq a (five.mul b) :=
          (congrArg Int.natAbs hl).trans (Int.natAbs_mul (Int.ofNat five) l)
        have rest : Eq (b.mul m) (P.mul k) :=
          Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (Int.ofNat_succ_ne_zero _)
            (congrArg Int.ofNat ((Nat.mul_assoc five b m).symm.trans
              ((congrArg (fun t : Nat => t.mul m) ab.symm).trans product))))
        (ih b (Exists.intro k rest)).elim fun j hj =>
          Exists.intro j (ab.trans ((congrArg five.mul hj).trans (Nat.mul_assoc five P j).symm)))
    n

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem dot_axes (q : Quaternion) :
    let o := Int.zero
    let p := Int.one
    And (Eq (q.dot ⟨p, o, o, o⟩) q.w) (And (Eq (q.dot ⟨o, p, o, o⟩) q.x)
      (And (Eq (q.dot ⟨o, o, p, o⟩) q.y) (Eq (q.dot ⟨o, o, o, p⟩) q.z))) :=
  let v := Values.cons q.w (.cons q.x (.cons q.y (.cons q.z .nil)))
  let Q := Quaternion.Polynomial.Coordinates.variables Nat.zero
  And.intro ((Q.dot ⟨.one, .zero, .zero, .zero⟩).sound Q.w v rfl)
    (And.intro ((Q.dot ⟨.zero, .one, .zero, .zero⟩).sound Q.x v rfl)
      (And.intro ((Q.dot ⟨.zero, .zero, .one, .zero⟩).sound Q.y v rfl)
        ((Q.dot ⟨.zero, .zero, .zero, .one⟩).sound Q.z v rfl)))

private theorem exists_unit_pairing (q : Quaternion) (h : Not (AllDivisibleByFive q)) :
    Exists fun u : Quaternion => Not (Eq (Residue.ofInt (q.dot u)) .zero) :=
  have axes := dot_axes q
  let witness := fun (u : Quaternion) {a : Int} (e : Eq (q.dot u) a)
      (ne : Not (Eq (Residue.ofInt a) .zero)) =>
    (Exists.intro u (fun z => ne ((congrArg Residue.ofInt e).symm.trans z)) :
      Exists fun u : Quaternion => Not (Eq (Residue.ofInt (q.dot u)) .zero))
  (zero_or_ne (Residue.ofInt q.w)).elim
    (fun hw => (zero_or_ne (Residue.ofInt q.x)).elim
      (fun hx => (zero_or_ne (Residue.ofInt q.y)).elim
        (fun hy => (zero_or_ne (Residue.ofInt q.z)).elim
          (fun hz => False.elim (h ((five_of_residue_zero hw).elim fun a ha =>
            (five_of_residue_zero hx).elim fun b hb => (five_of_residue_zero hy).elim fun c hc =>
              (five_of_residue_zero hz).elim fun d hd =>
                Exists.intro a (Exists.intro b (Exists.intro c (Exists.intro d
                  (And.intro ha (And.intro hb (And.intro hc hd)))))))))
          (witness _ axes.right.right.right))
        (witness _ axes.right.right.left))
      (witness _ axes.right.left))
    (witness _ axes.left)

/-- The natural numbers that clear every entry of the rotation matrix of a reduced word are
exactly the multiples of five to the word length. -/
theorem reduced_word_rotation_clears_iff (w : Word) (hr : IsReduced w) (d : Nat) :
    Iff ((adjointMatrix (evalQuat w)).Clears d) (Arithmetic.Dvd (powFive w.length) d) :=
  let q := evalQuat w
  let P := powFive w.length
  have norm : Eq q.normSq P := reduced_word_normSq w
  Iff.intro
    (fun clears => (exists_unit_pairing q (reduced_word_not_div_five w hr)).elim fun u ne =>
      let t := q.dot u
      let s := t.natAbs.mul t.natAbs
      let four := Geometry.Cayley3D.four
      have h : Arithmetic.Dvd P (d.mul (four.mul s)) :=
        Eq.subst (motive := fun n => Arithmetic.Dvd n (d.mul (four.mul s))) norm
          (Eq.subst (motive := Arithmetic.Dvd q.normSq)
            ((congrArg (fun n : Nat => n.mul s) (Nat.mul_comm four d)).trans
              (Nat.mul_assoc d four s))
            (normSq_dvd_of_rotation_clears q (word_nonzero w) d clears u))
      have square : Eq (Residue.ofInt (Int.ofNat s)) ((Residue.ofInt t).mul (Residue.ofInt t)) :=
        (congrArg Residue.ofInt Int.natAbs_mul_self).trans (Residue.ofInt_mul t t)
      have unit : Not (Eq (Residue.ofInt (Int.ofNat (four.mul s))) .zero) := fun z =>
        Residue.mul_ne_zero (a := .four)
          (fun e => Residue.false_ne_true (congrArg Residue.isZero e))
          (Residue.mul_ne_zero ne ne)
          ((congrArg (Residue.mul .four) square).symm.trans
            ((Residue.ofInt_mul (Int.ofNat four) (Int.ofNat s)).symm.trans z))
      powFive_dvd_of_dvd_mul w.length (four.mul s) unit d h)
    (fun h => rotation_clears_of_dvd q (word_nonzero w) d
      (Eq.subst (motive := fun n => Arithmetic.Dvd n d) norm.symm h))

private theorem scaled_of_reduce_zero (a : Mat3)
    (h : Eq (Rotation5.reduce a) Rotation5.zero) :
    Exists fun m : Mat3 => Eq a (Mat3.scale (Int.ofNat five) m) :=
  let row := fun (v : Vec3) (h : Eq (Rotation5.reduceRow v) ⟨.zero, .zero, .zero⟩) =>
    ((five_of_residue_zero (congrArg Vector5.x h)).elim fun x hx =>
      (five_of_residue_zero (congrArg Vector5.y h)).elim fun y hy =>
        (five_of_residue_zero (congrArg Vector5.z h)).elim fun z hz =>
          Exists.intro ⟨x, y, z⟩ (Vec3.ext hx hy hz) :
      Exists fun r : Vec3 => Eq v (Vec3.scale (Int.ofNat five) r))
  (row a.row1 (congrArg Rotation5.row1 h)).elim fun r1 h1 =>
    (row a.row2 (congrArg Rotation5.row2 h)).elim fun r2 h2 =>
      (row a.row3 (congrArg Rotation5.row3 h)).elim fun r3 h3 =>
        Exists.intro ⟨r1, r2, r3⟩ (Mat3.ext h1 h2 h3)

/-- A word is reduced exactly when five to the word length is the exact denominator of its
rotation. After a cancellation a smaller power of five already clears the matrix. -/
theorem reduced_iff_exact_denominator (w : Word) :
    Iff (IsReduced w) (∀ d : Nat, (adjointMatrix (evalQuat w)).Clears d →
      Arithmetic.Dvd (powFive w.length) d) :=
  let claim := fun w : Word => (∀ d : Nat, (adjointMatrix (evalQuat w)).Clears d →
    Arithmetic.Dvd (powFive w.length) d) → IsReduced w
  Iff.intro (fun hr d => (reduced_word_rotation_clears_iff w hr d).mp)
    (Word.rec (motive := claim) (fun _ => True.intro)
      (fun g tail _ exact => (reduced_or_zero (.cons g tail)).elim (fun h => h)
        (fun zero => (scaled_of_reduce_zero _ zero).elim fun m hm =>
          let q := evalQuat (.cons g tail)
          let P := powFive tail.length
          have den : Eq (adjointMatrix q).den (P.mul five) :=
            (word_rotation_den (.cons g tail)).trans (Nat.mul_comm five P)
          have clears : (adjointMatrix q).Clears P := Exists.intro m
            ((congrArg (Mat3.scale (Int.ofNat P)) hm).trans
              ((Mat3.scale_mul m (Int.ofNat P) (Int.ofNat five)).trans
                (congrArg (fun n => Mat3.scale (Int.ofNat n) m) den.symm)))
          (exact P clears).elim fun k e =>
            have unit : Eq Nat.one (five.mul k) :=
              Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left
                (fun z => powFive_ne_zero tail.length (Int.ofNat_inj.mp z))
                (congrArg Int.ofNat ((Nat.mul_one P).trans (e.trans
                  ((congrArg (fun n : Nat => n.mul k) (Nat.mul_comm five P)).trans
                    (Nat.mul_assoc P five k))))))
            False.elim (Nat.succ_ne_zero _ (Nat.succ.inj
              (Arithmetic.dvd_one (Exists.intro k unit)))))) w)

end Omega.Hurwitz.FreeGroup
