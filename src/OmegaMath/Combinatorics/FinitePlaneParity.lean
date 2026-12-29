/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Symplectic
public import OmegaMath.Combinatorics.NotAllEqual

/-!
Omega original.

Two finite parity obstructions. The Pauli square has an odd number of negative
contexts. On the affine plane of order three every colouring has at least two
constant lines. Counting their weighted incidences gives a sharp capacity bound.
-/

noncomputable section

@[expose] public section

namespace Omega.FinitePlaneParity

open ClosedWord NotAllEqual

/-- Product of the Z and X exponents in one position. -/
def cross (x y : F4) := (F2.ofBool x.high).mul (F2.ofBool y.low)

/-- Parity of three bits. -/
def total (a b c : F2) := (a.add b).add c

private theorem totalAdd (a b c d e f : F2) :
    Eq (total (a.add d) (b.add e) (c.add f)) ((total a b c).add (total d e f)) :=
  have swap := F2.ringLaws.add_add_add_comm
  (congrArg (fun t => F2.add t (c.add f)) (swap a d b e)).trans (swap _ _ _ _)

/-- Sign incurred by moving the Z exponents past the X exponents. -/
def cocycle (x y : Point) : F2 :=
  total (cross x.first y.first) (cross x.second y.second) (cross x.third y.third)

/-- The symplectic form is the commutation sign of the Weyl section. -/
theorem phaseIdentity (x y : Point) :
    Eq (sympPoint x y) ((cocycle x y).add (cocycle y x)) :=
  have axis (a b : F4) : Eq (sympAxis a b) ((cross a b).add (cross b a)) :=
    congrArg (cross a b).add (F2.mul_comm _ _)
  (Eq.map₂ F2.add (Eq.map₂ F2.add (axis x.first y.first) (axis x.second y.second))
    (axis x.third y.third)).trans (totalAdd _ _ _ _ _ _)

/-- Exponent of i modulo four and binary Weyl label. -/
abbrev Pauli := Prod Nat Point

/-- Two active axes, with Y represented by iXZ. -/
def op (x y : F4) : Pauli :=
  let k := fun u => F2.rec (motive := fun _ => Nat) 0 1 (cross u u)
  ⟨Nat.add (k x) (k y), x, y, .zero⟩

/-- Multiply using the sign from the ordered Weyl section. -/
def times (a b : Pauli) : Pauli :=
  let sign := F2.rec (motive := fun _ => Nat) 0 2 (cocycle a.snd b.snd)
  ⟨Nat.mod ((a.fst.add b.fst).add sign) 4, a.snd.add b.snd⟩

/-- Three pairwise commuting operators with product i^s times the identity. -/
def context (a b c : Pauli) (s : Nat) : Prop :=
  And (Eq (sympPoint a.snd b.snd) .zero) (And (Eq (sympPoint a.snd c.snd) .zero)
    (And (Eq (sympPoint b.snd c.snd) .zero) (Eq (times (times a b) c) ⟨s, .zero⟩)))

/-- The three rows and the first two columns have positive product.
The last column has negative product. -/
theorem square :
    let a := op .one .zero
    let b := op .zero .one
    let c := op .one .one
    let d := op .zero .three
    let e := op .three .zero
    let f := op .three .three
    let g := op .one .three
    let h := op .three .one
    let i := op .two .two
    And (context a b c 0) (And (context d e f 0) (And (context g h i 0)
      (And (context a d g 0) (And (context b e h 0) (context c f i 2))))) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Adding the nine signs by rows or by columns gives the same parity. -/
theorem parity (a b c d e f g h i : F2) :
    Eq (total (total a b c) (total d e f) (total g h i))
      (total (total a d g) (total b e h) (total c f i)) :=
  (congrArg (fun x => F2.add x (total g h i)) (totalAdd a b c d e f).symm).trans
    (totalAdd _ _ _ g h i).symm

/-- No assignment of one sign per entry has all six prescribed parities. -/
theorem contradiction (a b c d e f g h i : F2)
    (r : Eq (total a b c) .zero) (s : Eq (total d e f) .zero) (t : Eq (total g h i) .zero)
    (u : Eq (total a d g) .zero) (v : Eq (total b e h) .zero) (w : Eq (total c f i) .one) :
    False :=
  F2.zero_ne_one ((Eq.map₂ F2.add (Eq.map₂ F2.add r s) t).symm.trans
    ((parity a b c d e f g h i).trans (Eq.map₂ F2.add (Eq.map₂ F2.add u v) w)))

/-- Three ordered rows of the affine plane over the field of order three. -/
abbrev Board := Prod Triple (Prod Triple Triple)

/-- The vertical parallel class. -/
def columns (x : Board) : Board :=
  ⟨⟨x.fst.fst, x.snd.fst.fst, x.snd.snd.fst⟩,
    ⟨x.fst.snd.fst, x.snd.fst.snd.fst, x.snd.snd.snd.fst⟩,
    ⟨x.fst.snd.snd, x.snd.fst.snd.snd, x.snd.snd.snd.snd⟩⟩

/-- Cyclically permute a row. -/
def shift (x : Triple) : Triple := ⟨x.snd.fst, x.snd.snd, x.fst⟩

/-- Lines with column increasing by one per row. -/
def plus (x : Board) : Board := columns ⟨x.fst, shift x.snd.fst, shift (shift x.snd.snd)⟩

/-- Lines with column decreasing by one per row. -/
def minus (x : Board) : Board := columns ⟨x.fst, shift (shift x.snd.fst), shift x.snd.snd⟩

/-- Number of nonconstant lines in a parallel class. -/
def score (x : Board) := ((weight x.fst).add (weight x.snd.fst)).add (weight x.snd.snd)

/-- Number of nonconstant lines in the plane. -/
def mixed (x : Board) :=
  (((score x).add (score (columns x))).add (score (plus x))).add (score (minus x))

private def every (f : F2 → Bool) := Bool.and (f .zero) (f .one)

private theorem specialize {f : F2 → Bool} (h : Eq (every f) .true) (a : F2) : Eq (f a) .true :=
  let k := Bool.and_eq_true_iff.mp h
  F2.rec k.left k.right a

private def everyRow (f : Triple → Bool) :=
  every fun a => every fun b => every fun c => f ⟨a, b, c⟩

private theorem row {f : Triple → Bool} (h : Eq (everyRow f) .true) (x : Triple) :
    Eq (f x) .true :=
  specialize (specialize (specialize h x.fst) x.snd.fst) x.snd.snd

/-- The contribution of a constant line. -/
def miss (a : Triple) := Nat.sub 1 (weight a)

/-- Number of constant lines in a parallel class. -/
def misses (x : Board) := ((miss x.fst).add (miss x.snd.fst)).add (miss x.snd.snd)

/-- Total number of constant lines. -/
def losses (x : Board) :=
  (((misses x).add (misses (columns x))).add (misses (plus x))).add (misses (minus x))

set_option maxHeartbeats 2000000 in
-- Both inequalities are reduced on all 512 colourings.
/-- Check both counts on all nine independent bits. -/
theorem lineBounds (x : Board) : And (Nat.le (mixed x) 10) (Nat.le 2 (losses x)) :=
  let test := fun y => Bool.and (Nat.ble (mixed y) 10) (Nat.ble 2 (losses y))
  have h : Eq (everyRow fun a => everyRow fun b => everyRow fun c => test ⟨a, b, c⟩) .true := rfl
  have k := Bool.and_eq_true_iff.mp (row (row (row h x.fst) x.snd.fst) x.snd.snd)
  ⟨Nat.le_of_ble_eq_true k.left, Nat.le_of_ble_eq_true k.right⟩

/-- Sum a function over one bit. -/
def sumBit (f : F2 → Nat) := Nat.add (f .zero) (f .one)

/-- Sum a function over one row. -/
def sumRow (f : Triple → Nat) :=
  sumBit fun a => sumBit fun b => sumBit fun c => f ⟨a, b, c⟩

/-- Sum over the 512 colourings, in row order. -/
def census (f : Board → Nat) :=
  sumRow fun a => sumRow fun b => sumRow fun c => f ⟨a, b, c⟩

/-- Number of ones in a row. -/
def pop (x : Triple) :=
  let bit := F2.rec (motive := fun _ => Nat) 0 1
  Nat.add (Nat.add (bit x.fst) (bit x.snd.fst)) (bit x.snd.snd)

/-- Unit mass on each board with four or five ones. -/
def witness (x : Board) : Nat :=
  let n := ((pop x.fst).add (pop x.snd.fst)).add (pop x.snd.snd)
  Bool.rec (motive := fun _ => Nat) 0 1 (Bool.or (Nat.beq n 4) (Nat.beq n 5))

/-- Total weight of a statistic. -/
def weighted (w f : Board → Nat) := census fun x => Nat.mul (w x) (f x)

/-- Indicator that the ordered words agree. -/
def hit (a b : Triple) : Nat :=
  Bool.rec (motive := fun _ => Nat) 0 1 (Bool.and (F2.beq a.fst b.fst)
    (Bool.and (F2.beq a.snd.fst b.snd.fst) (F2.beq a.snd.snd b.snd.snd)))

/-- Exact weight of every ordered word on a single line. -/
def Histogram (w : Board → Nat) (line : Board → Triple) (u v : Nat) : Prop :=
  ∀ a : Triple, Eq (weighted w (fun x => hit (line x) a))
    (F2.rec (motive := fun _ => Nat) u v (nae a))

/-- The three ordered lines of the class have the specified word frequencies. -/
def ClassHistogram (w : Board → Nat) (g : Board → Board) (u v : Nat) : Prop :=
  And (Histogram w (fun x => (g x).fst) u v)
    (And (Histogram w (fun x => (g x).snd.fst) u v)
      (Histogram w (fun x => (g x).snd.snd) u v))

private theorem table {w : Board → Nat} {line : Board → Triple} {u v : Nat}
    (h : Eq (everyRow fun a => Nat.beq (weighted w (fun x => hit (line x) a))
      (F2.rec (motive := fun _ => Nat) u v (nae a))) .true) : Histogram w line u v :=
  fun a => Nat.eq_of_beq_eq_true (row h a)

set_option maxHeartbeats 5000000 in
-- One reduction checks eight words on each of the twelve ordered lines.
/-- Each of the twelve lines sees each constant word 21 times and each mixed word 35 times. -/
theorem balancedHistogram :
    And (Eq (census witness) 252)
      (And (ClassHistogram witness (fun x => x) 21 35)
        (And (ClassHistogram witness columns 21 35)
          (And (ClassHistogram witness plus 21 35) (ClassHistogram witness minus 21 35)))) :=
  ⟨rfl, ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩,
    ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩⟩

/-- Unit mass on colourings that make all nine retained lines nonconstant. -/
def retained (g h k : Board → Board) (x : Board) : Nat :=
  let n := ((score (g x)).add (score (h x))).add (score (k x))
  Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq n 9)

/-- The remaining nine lines have uniform mixed-word frequencies. -/
def Deletion (g h k : Board → Board) : Prop :=
  let w := retained g h k
  And (Eq (census w) 42) (And (ClassHistogram w g 0 7)
    (And (ClassHistogram w h 0 7) (ClassHistogram w k 0 7)))

set_option maxHeartbeats 15000000 in
-- Each of the four deletions checks eight words on nine lines over 512 colourings.
/-- Delete any one of the four parallel classes. Each mixed word occurs seven times
on each retained line among the 42 assignments. -/
theorem deletionHistogram :
    let rows := fun x : Board => x
    And (Deletion columns plus minus) (And (Deletion rows plus minus)
      (And (Deletion rows columns minus) (Deletion rows columns plus))) :=
  ⟨⟨rfl, ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩,
      ⟨table rfl, table rfl, table rfl⟩⟩,
    ⟨rfl, ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩,
      ⟨table rfl, table rfl, table rfl⟩⟩,
    ⟨rfl, ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩,
      ⟨table rfl, table rfl, table rfl⟩⟩,
    ⟨rfl, ⟨table rfl, table rfl, table rfl⟩, ⟨table rfl, table rfl, table rfl⟩,
      ⟨table rfl, table rfl, table rfl⟩⟩⟩

/-- A relation closed under addition passes through the whole census. -/
theorem liftSum (R : Nat → Nat → Nat → Prop)
    (step : ∀ {a b c d e f}, R a b c → R d e f → R (Nat.add a d) (Nat.add b e) (Nat.add c f))
    (u v w : Board → Nat) (h : ∀ x, R (u x) (v x) (w x)) :
    R (census u) (census v) (census w) :=
  have line (p q r : Triple → Nat) (t : ∀ x, R (p x) (q x) (r x)) :
      R (sumRow p) (sumRow q) (sumRow r) :=
    have pair (a b : F2) := step (t ⟨a, b, .zero⟩) (t ⟨a, b, .one⟩)
    have half (a : F2) := step (pair a .zero) (pair a .one)
    step (half .zero) (half .one)
  have last (a b : Triple) := line (fun c => u ⟨a, b, c⟩) (fun c => v ⟨a, b, c⟩)
    (fun c => w ⟨a, b, c⟩) (fun c => h ⟨a, b, c⟩)
  have mid (a : Triple) := line (fun b => sumRow fun c => u ⟨a, b, c⟩)
    (fun b => sumRow fun c => v ⟨a, b, c⟩) (fun b => sumRow fun c => w ⟨a, b, c⟩) (last a)
  line (fun a => sumRow fun b => sumRow fun c => u ⟨a, b, c⟩)
    (fun a => sumRow fun b => sumRow fun c => v ⟨a, b, c⟩)
    (fun a => sumRow fun b => sumRow fun c => w ⟨a, b, c⟩) mid

/-- Weighted incidence counts are additive. -/
theorem weightedAdd (w f g : Board → Nat) :
    Eq (weighted w (fun x => (f x).add (g x))) ((weighted w f).add (weighted w g)) :=
  liftSum (fun a b c => Eq a (b.add c))
    (fun h k => (Eq.map₂ Nat.add h k).trans (Nat.add_add_add_comm _ _ _ _))
    (fun x => (w x).mul ((f x).add (g x))) (fun x => (w x).mul (f x))
    (fun x => (w x).mul (g x)) (fun _ => Nat.mul_add _ _ _)

/-- Every unit of mass incurs at least two losses. -/
theorem dualLower (w : Board → Nat) : Nat.le (Nat.mul 2 (census w)) (weighted w losses) :=
  liftSum (fun a b _ => Nat.le (Nat.mul 2 a) b)
    (fun h k => Nat.le_trans (Nat.le_of_eq (Nat.mul_add _ _ _)) (Nat.add_le_add h k))
    w (fun x => (w x).mul (losses x)) w
    (fun x => Nat.le_trans (Nat.le_of_eq (Nat.mul_comm 2 _))
      (Nat.mul_le_mul_left _ (lineBounds x).right))

/-- The two constant words together have capacity t/4 on each line. -/
def cap (w : Board → Nat) (t : Nat) (g : Board → Board) : Prop :=
  And (Nat.le (Nat.mul 4 (weighted w (fun x => miss (g x).fst))) t)
    (And (Nat.le (Nat.mul 4 (weighted w (fun x => miss (g x).snd.fst))) t)
      (Nat.le (Nat.mul 4 (weighted w (fun x => miss (g x).snd.snd))) t))

private theorem combine {w f g : Board → Nat} {a b : Nat}
    (h : Nat.le (Nat.mul 4 (weighted w f)) a) (k : Nat.le (Nat.mul 4 (weighted w g)) b) :
    Nat.le (Nat.mul 4 (weighted w (fun x => (f x).add (g x)))) (a.add b) :=
  Nat.le_trans (Nat.le_of_eq ((congrArg (Nat.mul 4) (weightedAdd w f g)).trans
    (Nat.mul_add _ _ _))) (Nat.add_le_add h k)

private theorem triple (t : Nat) : Eq ((t.add t).add t) (Nat.mul 3 t) :=
  (congrArg (fun n => Nat.add n t) (Nat.two_mul t).symm).trans (Nat.succ_mul 2 t).symm

private theorem capSum {w : Board → Nat} {t : Nat} {g : Board → Board} (h : cap w t g) :
    Nat.le (Nat.mul 4 (weighted w (fun x => misses (g x)))) (Nat.mul 3 t) :=
  Nat.le_trans (combine (combine h.left h.right.left) h.right.right) (Nat.le_of_eq (triple t))

/-- Summing the twelve line caps bounds the total nonnegative integer weight. -/
theorem lpBridge (w : Board → Nat) (t : Nat) (r : cap w t (fun x => x))
    (s : cap w t columns) (u : cap w t plus) (v : cap w t minus) :
    Nat.le (Nat.mul 6 (census w)) (Nat.mul 9 t) :=
  let a := Nat.mul 3 t
  have four : Eq (((a.add a).add a).add a) (Nat.mul 4 a) :=
    (congrArg (fun n => Nat.add n a) (triple a)).trans (Nat.succ_mul 3 a).symm
  have upper : Nat.le (weighted w losses) a := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (combine (combine (combine (capSum r) (capSum s)) (capSum u)) (capSum v))
      (Nat.le_of_eq four)) (Nat.succ_le_succ (Nat.zero_le _))
  Nat.le_trans (Nat.le_of_eq (Nat.mul_assoc 3 2 (census w))) (Nat.le_trans
    (Nat.mul_le_mul_left 3 (Nat.le_trans (dualLower w) upper))
    (Nat.le_of_eq (Nat.mul_assoc 3 3 t).symm))

/-- The two constant-word bins account for every loss on the line. -/
theorem constantSum (w : Board → Nat) (line : Board → Triple) :
    let bin := fun b => weighted w (fun x => hit (line x) ⟨b, b, b⟩)
    Eq (weighted w (fun x => miss (line x))) ((bin .zero).add (bin .one)) :=
  let split := fun a => Eq (miss a)
    ((hit a ⟨.zero, .zero, .zero⟩).add (hit a ⟨.one, .one, .one⟩))
  have partition (x : Triple) : split x :=
    F2.rec (motive := fun a => ∀ b c, split ⟨a, b, c⟩)
      (F2.rec (F2.rec rfl rfl) (F2.rec rfl rfl))
      (F2.rec (F2.rec rfl rfl) (F2.rec rfl rfl)) x.fst x.snd.fst x.snd.snd
  liftSum (fun a b c => Eq a (b.add c))
    (fun h k => (Eq.map₂ Nat.add h k).trans (Nat.add_add_add_comm _ _ _ _))
    (fun x => (w x).mul (miss (line x)))
    (fun x => (w x).mul (hit (line x) ⟨.zero, .zero, .zero⟩))
    (fun x => (w x).mul (hit (line x) ⟨.one, .one, .one⟩))
    (fun x => (congrArg (w x).mul (partition (line x))).trans (Nat.mul_add _ _ _))

/-- A capacity t/8 on each constant word implies the aggregated line cap. -/
theorem constantCap (w : Board → Nat) (t : Nat) (line : Board → Triple)
    (h : ∀ b, Nat.le (Nat.mul 8 (weighted w (fun x => hit (line x) ⟨b, b, b⟩))) t) :
    Nat.le (Nat.mul 4 (weighted w (fun x => miss (line x)))) t :=
  Nat.le_of_mul_le_mul_left (c := 2)
    (Nat.le_trans (Nat.le_of_eq ((Nat.mul_assoc 2 4 _).symm.trans
      ((congrArg (Nat.mul 8) (constantSum w line)).trans (Nat.mul_add _ _ _))))
      (Nat.le_trans (Nat.add_le_add (h .zero) (h .one)) (Nat.le_of_eq (Nat.two_mul t).symm)))
    (Nat.succ_le_succ (Nat.zero_le _))

private theorem classCap {g : Board → Board} (h : ClassHistogram witness g 21 35) :
    cap witness 168 g :=
  have line {f : Board → Triple} (a : Histogram witness f 21 35) :
      Nat.le (Nat.mul 4 (weighted witness (fun x => miss (f x)))) 168 :=
    Nat.le_of_eq (congrArg (Nat.mul 4) ((constantSum witness f).trans
      (Eq.map₂ Nat.add (a ⟨.zero, .zero, .zero⟩) (a ⟨.one, .one, .one⟩))))
  ⟨line h.left, line h.right.left, line h.right.right⟩

/-- The balanced histogram supplies every line cap at t = 168. -/
theorem witnessCaps :
    And (Eq (census witness) 252)
      (And (cap witness 168 (fun x => x)) (And (cap witness 168 columns)
        (And (cap witness 168 plus) (cap witness 168 minus)))) :=
  let ⟨n, a, b, c, d⟩ := balancedHistogram
  ⟨n, classCap a, classCap b, classCap c, classCap d⟩

/-- The witness attains equality in the weighted bound. -/
theorem lpEquality : Eq (Nat.mul 6 (census witness)) (Nat.mul 9 168) :=
  congrArg (Nat.mul 6) witnessCaps.left

end Omega.FinitePlaneParity
