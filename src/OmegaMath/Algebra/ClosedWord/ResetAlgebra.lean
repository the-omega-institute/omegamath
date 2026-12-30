/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.TetrahedralFrame
public import OmegaMath.Combinatorics.TernaryTensorBridge

/-!
Omega original.

Integral structure constants for the monoid algebra of affine maps on four points.
The change of basis splits off the cyclic group algebra from the triangular
block with a three-dimensional translation column. The inverse matrices are
scaled by four for Fourier inversion and by three for the cyclic splitting.
All identities are on basis entries, so they also apply after scalar extension.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.ResetAlgebra

open TetrahedralFrame

/-- Sum over the four field elements. -/
def sum4 (f : F4 → Int) := ((f .zero).add (f .one)).add ((f .two).add (f .three))

/-- Kronecker delta. -/
def kr (a b : F4) : Int := Bool.rec Int.zero Int.one (F4.beq a b)

/-- Pullback of a symplectic character, including for slope zero. -/
def pull (a u : F4) := a.inv.mul u

/-- Matrix column indices compose contravariantly. -/
theorem matrixUnits : ∀ a c u, Eq (pull (F4.mul a c) u) (pull c (pull a u)) :=
  F4.eq_of_all₃ rfl

/-- Pullback respects affine composition. -/
theorem composition (f g : AxisMap) (u : F4) :
    Eq (pull (f.comp g).mult u) (pull g.mult (pull f.mult u)) :=
  matrixUnits f.mult g.mult u

private theorem table3 {f g : F4 → F4 → F4 → Int}
    (h : Eq (F4.all fun a => (F4.all fun b => (F4.all fun c =>
      (Nat.beq (((f a b c).sub (g a b c)).natAbs) 0)))) .true) :
    ∀ a b c, Eq (f a b c) (g a b c) :=
  fun a b c => Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true
    ((F4.all_eq_true_iff _).mp
      ((F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp h a) b) c)))

private theorem table4 {f g : F4 → F4 → F4 → F4 → Int}
    (h : Eq (F4.all fun a => (F4.all fun b => (F4.all fun c =>
      (F4.all fun d =>
        (Nat.beq (((f a b c d).sub (g a b c d)).natAbs) 0))))) .true) :
    ∀ a b c d, Eq (f a b c d) (g a b c d) :=
  fun a b c d => Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true
    ((F4.all_eq_true_iff _).mp
      ((F4.all_eq_true_iff _).mp
        ((F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff _).mp h a) b) c) d)))

/-- The transpose action on characters is inverse scaling. -/
theorem character : ∀ a x u, Eq (chi (F4.mul a x) u) (chi x (pull a u)) :=
  table3 rfl

/-- Addition translates to multiplication of signs. -/
theorem translate (x y u : F4) : Eq (chi (x.add y) u) ((chi y u).mul (chi x u)) :=
  (congrArg (fun z => chi z u) (F4.add_comm x y)).trans
    ((congrArg CycleDuality.sign (sympAxis_add_left y x u)).trans (CycleDuality.signAdd _ _))

/-- The sign in row u of the composite. -/
theorem representation (f g : AxisMap) (u : F4) :
    Eq (chi (f.comp g).shift u) ((chi f.shift u).mul (chi g.shift (pull f.mult u))) :=
  (translate (f.mult.mul g.shift) f.shift u).trans
    (congrArg (chi f.shift u).mul (character _ _ _))

/-- The constant row is fixed. -/
theorem rowZero (f : AxisMap) :
    And (Eq (pull f.mult .zero) .zero) (Eq (chi f.shift .zero) Int.one) :=
  ⟨F4.mul_zero _, congrArg CycleDuality.sign (sympAxis_zero_right _)⟩

/-- Fourier row orthogonality. -/
theorem inverseRows (u v : F4) :
    Eq (sum4 (fun b => (chi b u).mul (chi b v))) ((Int.ofNat 4).mul (kr u v)) :=
  F4.rec (F4.rec rfl rfl rfl rfl v) (F4.rec rfl rfl rfl rfl v)
    (F4.rec rfl rfl rfl rfl v) (F4.rec rfl rfl rfl rfl v) u

/-- Fourier column orthogonality. -/
theorem inverseColumns (x y : F4) :
    Eq (sum4 (fun u => (chi x u).mul (chi y u))) ((Int.ofNat 4).mul (kr x y)) :=
  F4.rec (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y)
    (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y) x

/-- In a product of two Fourier vectors only matching indices survive.
For second shift x and result z the first shift must be ax + z. -/
theorem convolution : ∀ a u v z,
    Eq (sum4 (fun x => (chi ((F4.mul a x).add z) u).mul (chi x v)))
      (((Int.ofNat 4).mul (kr (pull a u) v)).mul (chi z u)) :=
  table4 rfl

/-- In a nonconstant row the column determines the slope. -/
theorem recoverSlope (u a : F4) (h : Not (Eq u .zero)) : Eq (pull (pull a u) u) a :=
  F4.rec (motive := fun i => Not (Eq i .zero) → Eq (pull (pull a i) i) a)
    (fun n => False.elim (n rfl)) (fun _ => F4.rec rfl rfl rfl rfl a)
    (fun _ => F4.rec rfl rfl rfl rfl a) (fun _ => F4.rec rfl rfl rfl rfl a) u h

/-- Remove the common scalar idempotent from a cyclic basis element. -/
def groupPart (a x : F4) := (kr a x).sub (kr .zero x)

/-- Triangular block with a single entry in each row. -/
def block (f : AxisMap) (u v : F4) := (chi f.shift u).mul (kr (pull f.mult u) v)

/-- Pack the three cyclic coordinates into the unused slots in row zero. -/
def image (f : AxisMap) (u v : F4) : Int :=
  Bool.rec (block f u v) (Bool.rec (kr f.mult v) Int.one (F4.beq v .zero)) (F4.beq u .zero)

/-- Four times the inverse matrix on an elementary coordinate. -/
def preimage (u v : F4) (f : AxisMap) : Int :=
  Bool.rec (block f u v)
    (Bool.rec (groupPart v f.mult) (kr f.mult .zero) (F4.beq v .zero)) (F4.beq u .zero)

set_option maxHeartbeats 4000000 in
-- Evaluate the 256 entries of the composite matrix.
/-- Recovery of the affine basis, scaled by four. -/
theorem leftInverse : ∀ a b c d,
    Eq (sum4 (fun u => sum4 (fun v => (image ⟨a, b⟩ u v).mul (preimage u v ⟨c, d⟩))))
      (((Int.ofNat 4).mul (kr a c)).mul (kr b d)) :=
  table4 rfl

set_option maxHeartbeats 4000000 in
-- Evaluate the 256 entries in the opposite order.
/-- Recovery of the independent block coordinates, scaled by four. -/
theorem rightInverse : ∀ u v w x,
    Eq (sum4 (fun a => sum4 (fun b => (preimage u v ⟨a, b⟩).mul (image ⟨a, b⟩ w x))))
      (((Int.ofNat 4).mul (kr u w)).mul (kr v x)) :=
  table4 rfl

/-- The nonzero slope coordinates multiply by cyclic convolution. -/
theorem slopeProduct (a b c d v : F4) (h : Not (Eq v .zero)) :
    Eq (image ((AxisMap.mk a b).comp ⟨c, d⟩) .zero v)
      (sum4 (fun i => Bool.rec
        ((image ⟨a, b⟩ .zero i).mul (image ⟨c, d⟩ .zero (i.inv.mul v)))
        Int.zero (F4.beq i .zero))) :=
  let conv := fun a c v => sum4 (fun i => Bool.rec
    ((image ⟨a, b⟩ .zero i).mul (image ⟨c, d⟩ .zero (i.inv.mul v)))
    Int.zero (F4.beq i .zero))
  have cyclic : ∀ a c v, Eq (image ((AxisMap.mk a b).comp ⟨c, d⟩) .zero v)
      (Bool.rec (conv a c v) Int.one (F4.beq v .zero)) := table3 rfl
  have e : Eq (F4.beq v .zero) .false :=
    (Bool.eq_false_or_eq_true (F4.beq v .zero)).elim
      (fun t => False.elim (h ((F4.beq_eq_true_iff _ _).mp t))) (fun t => t)
  (cyclic a c v).trans
    (congrArg (Bool.rec (motive := fun _ => Int) (conv a c v) Int.one) e)

private theorem selectRow (a : Int) (p : F4) (f : F4 → Int) :
    Eq (sum4 (fun i => (a.mul (kr p i)).mul (f i))) (a.mul (f p)) :=
  have off (i : F4) : Eq ((a.mul Int.zero).mul (f i)) Int.zero :=
    (congrArg (fun t => Int.mul t (f i)) (Int.mul_zero a)).trans (Int.zero_mul _)
  have onRow (i : F4) : Eq ((a.mul Int.one).mul (f i)) (a.mul (f i)) :=
    congrArg (fun t => Int.mul t (f i)) (Int.mul_one a)
  have left {x y z : Int} (e : Eq x z) (k : Eq y Int.zero) : Eq (x.add y) z :=
    (Eq.map₂ Int.add e k).trans (Int.add_zero _)
  have right {x y z : Int} (e : Eq x Int.zero) (k : Eq y z) : Eq (x.add y) z :=
    (Eq.map₂ Int.add e k).trans (Int.zero_add _)
  F4.rec
    (left (left (onRow .zero) (off .one)) (left (off .two) (off .three)))
    (left (right (off .zero) (onRow .one)) (left (off .two) (off .three)))
    (right (left (off .zero) (off .one)) (left (onRow .two) (off .three)))
    (right (left (off .zero) (off .one)) (right (off .two) (onRow .three))) p

/-- Ordinary matrix multiplication in the triangular factor, also for resets. -/
theorem blockProduct (f g : AxisMap) (u v : F4) :
    Eq (block (f.comp g) u v) (sum4 (fun i => (block f u i).mul (block g i v))) :=
  (Eq.map₂ Int.mul (representation f g u)
    (congrArg (fun t => kr t v) (composition f g u))).trans
    ((Int.mul_assoc _ _ _).trans
      (selectRow (chi f.shift u) (pull f.mult u) (fun i => block g i v)).symm)

/-- Removing and restoring the common idempotent. -/
theorem splitRow (a x : F4) : Eq ((groupPart a x).add (kr .zero x)) (kr a x) :=
  Int.sub_add_cancel _ _

/-- Products after subtracting the common idempotent. -/
theorem groupProduct : ∀ a c x,
    Eq ((((kr (F4.mul a c) x).sub (kr (a.mul .zero) x)).sub (kr (F4.zero.mul c) x)).add
      (kr (F4.zero.mul .zero) x)) (groupPart (a.mul c) x) :=
  table3 rfl

/-- The cyclic difference annihilates every affine index on both sides. -/
theorem orthogonal (a c v : F4) (h : Or (Eq c .zero) (Not (Eq v .zero))) :
    And (And (Eq (kr (pull a .zero) v) (kr (pull .zero .zero) v))
      (Eq (pull a .zero) v → Eq (a.mul c) (F4.zero.mul c)))
      (Eq (pull c v) .zero → Eq (c.mul a) (c.mul .zero)) :=
  have nil (e : Eq v .zero) : Eq c .zero := h.elim (fun t => t) (fun n => False.elim (n e))
  have z : Eq (pull a .zero) .zero := F4.mul_zero _
  ⟨⟨congrArg (fun t => kr t v) z, fun e =>
    Eq.subst (motive := fun t => Eq (a.mul t) (F4.zero.mul t))
      (nil (e.symm.trans z)).symm (F4.mul_zero a)⟩,
    fun e =>
      have k : Eq c .zero := ((F4.mul_eq_zero_iff c.inv v).mp e).elim
        (fun t => (F4.rec (motive := fun x => Eq x.inv .zero → Eq x .zero)
          (fun _ => rfl) (fun p => False.elim (F4.zero_ne_one p.symm))
          (fun p => False.elim (Bool.false_ne_true (congrArg F4.high p).symm))
          (fun p => False.elim (Bool.false_ne_true (congrArg F4.high p).symm)) c t)) nil
      Eq.subst (motive := fun t => Eq (F4.mul t a) (t.mul .zero)) k.symm rfl⟩

/-- Constant map to b. -/
def reset (b : F4) : AxisMap := ⟨.zero, b⟩

/-- The reset span is a two-sided ideal. -/
theorem resetProducts (b : F4) (f : AxisMap) :
    And (Eq ((reset b).comp f) (reset b)) (Eq (f.comp (reset b)) (reset (f.act b))) :=
  ⟨rfl, AxisMap.ext (F4.mul_zero _) rfl⟩

/-- Every coefficient in the product of two reset differences vanishes. -/
theorem squareZero (a b c d x : F4) :
    Eq (((kr ((reset a).comp (reset c)).shift x).sub (kr ((reset a).comp (reset d)).shift x)).sub
      ((kr ((reset b).comp (reset c)).shift x).sub (kr ((reset b).comp (reset d)).shift x)))
      Int.zero :=
  Eq.map₂ Int.sub (Int.sub_self (kr a x)) (Int.sub_self (kr b x))

/-- The three nonconstant reset vectors form the augmentation column. -/
theorem column (u : F4) (h : Not (Eq u .zero)) :
    And (Eq (sum4 (fun x => chi x u)) Int.zero)
      (And (Eq (pull .zero u) .zero) (Eq (kr (pull .zero u) u) Int.zero)) :=
  F4.rec (motive := fun i => Not (Eq i .zero) →
    And (Eq (sum4 (fun x => chi x i)) Int.zero)
      (And (Eq (pull .zero i) .zero) (Eq (kr (pull .zero i) i) Int.zero)))
    (fun n => False.elim (n rfl)) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl, rfl⟩) u h

/-- A scalar and an Eisenstein integer. -/
abbrev Triple := Prod Int TernaryTensorBridge.Eisenstein

/-- Evaluate a cyclic basis element at 1 and ω. Zero slope has no cyclic part. -/
def crt (a : F4) : Triple :=
  F4.rec (motive := fun _ => Triple) ⟨Int.zero, Int.zero, Int.zero⟩
    ⟨Int.one, Int.one, Int.zero⟩ ⟨Int.one, Int.zero, Int.one⟩
    ⟨Int.one, .negSucc 0, .negSucc 0⟩ a

/-- The rational cyclic splitting respects multiplication. -/
theorem crtProduct (a b : F4) :
    Eq (crt (a.mul b)) ⟨(crt a).fst.mul (crt b).fst,
      TernaryTensorBridge.times (crt a).snd (crt b).snd⟩ :=
  F4.rec (F4.rec rfl rfl rfl rfl b) (F4.rec rfl rfl rfl rfl b)
    (F4.rec rfl rfl rfl rfl b) (F4.rec rfl rfl rfl rfl b) a

/-- Three times the Chinese remainder inverse. -/
def back (p : Triple) : Triple :=
  ⟨(p.fst.add (Int.two.mul p.snd.fst)).sub p.snd.snd,
    (p.fst.sub p.snd.fst).add (Int.two.mul p.snd.snd), (p.fst.sub p.snd.fst).sub p.snd.snd⟩

/-- Chinese remainder map in the basis of powers of a generator. -/
def forward (p : Triple) : Triple :=
  ⟨(p.fst.add p.snd.fst).add p.snd.snd, p.fst.sub p.snd.snd, p.snd.fst.sub p.snd.snd⟩

/-- Both orders recover three times each elementary vector. -/
theorem crtInverse (i : Axis) :
    let v := Axis.rec (motive := fun _ => Triple) ⟨Int.one, Int.zero, Int.zero⟩
      ⟨Int.zero, Int.one, Int.zero⟩ ⟨Int.zero, Int.zero, Int.one⟩ i
    let a := Axis.rec (motive := fun _ => F4) .one .two .three i
    let t := (Int.ofNat 3).mul
    let w : Triple := ⟨t v.fst, t v.snd.fst, t v.snd.snd⟩
    And (Eq (forward v) (crt a)) (And (Eq (back (forward v)) w) (Eq (forward (back v)) w)) :=
  Axis.rec ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ i

/-- The difference of the conjugate roots squares to minus three. -/
theorem rootDiscriminant :
    let d : TernaryTensorBridge.Eisenstein := ⟨.negSucc 0, .negSucc 1⟩
    Eq (TernaryTensorBridge.times d d) ⟨.negSucc 2, Int.zero⟩ := rfl

/-- Disjoint sets of radical columns in a tensor product. -/
def disjoint (x y : Point) : Prop := ∀ i, Eq ((x.get i).mul (y.get i)) .zero

open FiniteCount

private theorem pick (x : Point) :
    Or (Eq x .zero) (Exists fun i => Not (Eq (x.get i) .zero)) :=
  match F4.decEq x.first .zero with
  | .isFalse h => .inr ⟨.first, h⟩
  | .isTrue u =>
    match F4.decEq x.second .zero with
    | .isFalse h => .inr ⟨.second, h⟩
    | .isTrue v =>
      match F4.decEq x.third .zero with
      | .isFalse h => .inr ⟨.third, h⟩
      | .isTrue w => .inl (Point.ext (Axis.rec u v w))

private theorem apart {x y : Point} {i j : Axis} (h : disjoint x y)
    (p : Not (Eq (x.get i) .zero)) (q : Not (Eq (y.get j) .zero)) : Not (Eq i j) :=
  fun e => ((F4.mul_eq_zero_iff _ _).mp (h i)).elim p
    (fun t => q ((congrArg y.get e.symm).trans t))

/-- Four factors with nonoverlapping column supports cannot all contain a column. -/
theorem noFourth (a b c d : Point)
    (ab : disjoint a b) (ac : disjoint a c) (ad : disjoint a d)
    (bc : disjoint b c) (bd : disjoint b d) (cd : disjoint c d) :
    Or (Eq a .zero) (Or (Eq b .zero) (Or (Eq c .zero) (Eq d .zero))) :=
  (pick a).elim Or.inl fun ha =>
  (pick b).elim (fun e => .inr (.inl e)) fun hb =>
  (pick c).elim (fun e => .inr (.inr (.inl e))) fun hc =>
  (pick d).elim (fun e => .inr (.inr (.inr e))) fun hd =>
    let ⟨_i, p⟩ := ha
    let ⟨_j, q⟩ := hb
    let ⟨_k, r⟩ := hc
    let ⟨_l, s⟩ := hd
    have single (u : Axis) : HasCount Eq (fun t => Eq t u) 1 :=
      hasCount_one u rfl (fun _ h => h)
    have pair {u v : Axis} (h : Not (Eq u v)) :=
      (single u).union (single v) (fun _ _ x y e => h (x.symm.trans (e.trans y)))
    have four := (pair (apart ab p q)).union (pair (apart cd r s)) (fun _ _ h t e =>
      h.elim (fun x => t.elim (fun y => apart ac p r (x.symm.trans (e.trans y)))
        (fun y => apart ad p s (x.symm.trans (e.trans y))))
        (fun x => t.elim (fun y => apart bc q r (x.symm.trans (e.trans y)))
          (fun y => apart bd q s (x.symm.trans (e.trans y)))))
    False.elim (Nat.lt_irrefl 3 (four.le_of_imp eqEquivalence
      (Axis.hasNumbering.hasCard eqEquivalence) (fun _ _ => True.intro)))

/-- Three column factors survive on distinct axes, with coefficient one at
the tensor of the three chosen reset targets. -/
theorem threeColumns :
    let x := Point.mk .one .zero .zero
    let y := Point.mk .zero .one .zero
    let z := Point.mk .zero .zero .one
    let t := (kr .one .one).sub (kr .zero .one)
    And (disjoint x y) (And (disjoint x z) (And (disjoint y z)
      (And (Eq ((x.add y).add z) .one) (Eq ((t.mul t).mul t) Int.one)))) :=
  ⟨Axis.rec rfl rfl rfl, Axis.rec rfl rfl rfl, Axis.rec rfl rfl rfl, rfl, rfl⟩

/-- In a nonzero elementary product each affine column index is the
next row index. The scalar row cannot return to a nonconstant row.
Cyclic factors stay in their own block, represented here by zero at both ends. -/
def Step (x y : Point) : Prop := ∀ i, Eq (x.get i) .zero → Eq (y.get i) .zero

/-- A translation column occurs when the index drops to zero. -/
def columnMask (x y : Point) : Point :=
  Point.map₂ (fun a b => Bool.rec .zero a (F4.beq b .zero)) x y

private theorem separated {a b c d : Point} (h : Step b c) :
    disjoint (columnMask a b) (columnMask c d) :=
  let entry := fun x y : F4 => Bool.rec (motive := fun _ => F4) .zero x (F4.beq y .zero)
  have aux (x y z t : F4) (e : Eq y .zero → Eq z .zero) :
      Eq ((entry x y).mul (entry z t)) .zero :=
    (Bool.eq_false_or_eq_true (F4.beq y .zero)).elim
      (fun p =>
        have q : Eq (entry z t) .zero :=
          (congrArg (fun u => entry u t) (e ((F4.beq_eq_true_iff _ _).mp p))).trans
            (F4.rec rfl rfl rfl rfl t)
        (congrArg (entry x y).mul q).trans (F4.mul_zero _))
      (fun p => congrArg (fun u => F4.mul (Bool.rec .zero x u) (entry z t)) p)
  Axis.rec (aux _ _ _ _ (h .first)) (aux _ _ _ _ (h .second)) (aux _ _ _ _ (h .third))

/-- In any surviving chain of four elementary tensors, at least one
factor lies outside the column ideal. This is the fourth-power vanishing
test after expanding in the Fourier and cyclic bases. -/
theorem radicalFourth (a b c d e : Point) (bc : Step b c) (cd : Step c d) :
    Or (Eq (columnMask a b) .zero) (Or (Eq (columnMask b c) .zero)
      (Or (Eq (columnMask c d) .zero) (Eq (columnMask d e) .zero))) :=
  noFourth _ _ _ _ (separated (fun _ h => h)) (separated bc)
    (separated (fun i h => cd i (bc i h))) (separated (fun _ h => h))
    (separated cd) (separated (fun _ h => h))

/-- A chain from the all-one row to the scalar column drops exactly
one index per step. Its product is the corresponding nonzero matrix unit. -/
theorem radicalThird :
    let b := Point.mk .zero .one .one
    let c := Point.mk .zero .zero .one
    And (Step .one b) (And (Step b c) (And (Step c .zero)
      (And (Eq (columnMask .one b) ⟨.one, .zero, .zero⟩)
        (And (Eq (columnMask b c) ⟨.zero, .one, .zero⟩)
          (Eq (columnMask c .zero) ⟨.zero, .zero, .one⟩))))) :=
  ⟨Axis.rec (fun _ => rfl) (fun e => e) (fun e => e),
    Axis.rec (fun _ => rfl) (fun _ => rfl) (fun e => e),
    Axis.rec (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), rfl, rfl, rfl⟩

/-- Dimensions by the number of column factors, and the reversible submonoid size. -/
theorem layers :
    And (Eq (Nat.pow 13 3) 2197) (And (Eq (Nat.mul 9 (Nat.pow 13 2)) 1521)
    (And (Eq ((Nat.mul 3 (Nat.pow 3 2)).mul 13) 351) (And (Eq (Nat.pow 3 3) 27)
    (And (Eq ((Nat.add 1521 351).add 27) 1899) (And (Eq (Nat.add 2197 1899) 4096)
      (And (Eq ((((Nat.add 64 (Nat.mul 48 9)).add (Nat.mul 12 81)).add 729)) 2197)
        (Eq (Nat.pow 12 3) 1728))))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Strict comparison after clearing the rational exponents. -/
theorem jump : And (Eq (Nat.pow 3 9) 19683) (And (Eq (Nat.pow 12 4) 20736)
    (Nat.lt (Nat.pow 3 9) (Nat.pow 12 4))) :=
  ⟨rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

end Omega.ClosedWord.ResetAlgebra
