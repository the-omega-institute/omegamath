/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Int.DivMod.Basic
import OmegaInit.Data.Int.DivMod.Bootstrap
import OmegaInit.Data.Int.DivMod.Lemmas
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Combinatorics.TernaryTensorBridge

/-!
Omega original.

Reduction of rank decompositions at two. Odd denominators are tracked
through every product and finite sum. In a sector of a tensor power of W,
the exterior shuffle sign disappears after reduction, even though the
unsigned and alternating integer tensors disagree.
-/

noncomputable section

@[expose] public section

namespace Omega.TernaryReduction

open CycleDuality

/-- Decode the representative of a residue modulo two. -/
def residue (x : Int) := F2.ofBool (Nat.beq x.natAbs 1)

/-- Reduction of an integer to the two-element field. -/
def reduce (x : Int) := residue (x.emod Int.two)

/-- The reduction agrees with the ordinary Euclidean remainder. -/
theorem representative (x : Int) :
    Eq (TernaryTensorBridge.bit (reduce x)) (x.emod Int.two) :=
  have test (a : Int) (e : Or (Eq a Int.zero) (Eq a Int.one)) :
      Eq (TernaryTensorBridge.bit (residue a)) a :=
    e.elim (fun h => Eq.subst (motive := fun t => Eq (TernaryTensorBridge.bit (residue t)) t)
      h.symm rfl) (fun h => Eq.subst (motive := fun t =>
        Eq (TernaryTensorBridge.bit (residue t)) t) h.symm rfl)
  test _ (Int.emod_two_eq x)

private theorem binary (op : Int → Int → Int) (f : F2 → F2 → F2)
    (modOp : ∀ x y, Eq ((op x y).emod Int.two)
      ((op (x.emod Int.two) (y.emod Int.two)).emod Int.two))
    (small : ∀ i j, Eq (reduce (op (TernaryTensorBridge.bit i) (TernaryTensorBridge.bit j)))
      (f i j)) (x y : Int) : Eq (reduce (op x y)) (f (reduce x) (reduce y)) :=
  (congrArg residue (modOp x y)).trans
    ((congrArg reduce (Eq.map₂ op (representative x).symm (representative y).symm)).trans
      (small _ _))

/-- Addition descends to binary addition. -/
theorem reduceAdd (x y : Int) : Eq (reduce (x.add y)) ((reduce x).add (reduce y)) :=
  binary Int.add F2.add (fun a b => Int.add_emod a b Int.two)
    (fun i j => F2.rec (F2.rec rfl rfl j) (F2.rec rfl rfl j) i) x y

/-- Multiplication descends to binary multiplication. -/
theorem reduceMul (x y : Int) : Eq (reduce (x.mul y)) ((reduce x).mul (reduce y)) :=
  binary Int.mul F2.mul (fun a b => Int.mul_emod a b Int.two)
    (fun i j => F2.rec (F2.rec rfl rfl j) (F2.rec rfl rfl j) i) x y

/-- The denominator of a finite ratio, embedded in the integers. -/
def den (q : FiniteRatio) := IntRatio.denominator q.denPred

/-- Odd denominators are precisely the units after reduction. -/
def Odd (q : FiniteRatio) : Prop := Eq ((den q).emod Int.two) Int.one

/-- Value after reduction, since every odd denominator becomes one. -/
def red (q : FiniteRatio) := reduce q.num

private theorem oddOne {q : FiniteRatio} (h : Odd q) : Eq (reduce (den q)) .one :=
  congrArg residue h

/-- Equivalent odd-denominator representatives give the same residue. -/
theorem redEquivalent {p q : FiniteRatio} (hp : Odd p) (hq : Odd q)
    (e : p.Equivalent q) : Eq (red p) (red q) :=
  have cross {x y : FiniteRatio} (h : Odd y) :
      Eq (reduce (x.num.mul (den y))) (red x) :=
    (reduceMul _ _).trans ((congrArg (red x).mul (oddOne h)).trans (F2.mul_one _))
  (cross (x := p) hq).symm.trans ((congrArg reduce e).trans (cross (x := q) hp))

private theorem oddProduct {p q : FiniteRatio} (hp : Odd p) (hq : Odd q) :
    Eq ((IntRatio.denominator (IntRatio.mulDenPred p.denPred q.denPred)).emod Int.two)
      Int.one :=
  (congrArg (fun a => Int.emod a Int.two)
    (IntRatio.denominator_mul p.denPred q.denPred)).trans
    ((Int.mul_emod (den p) (den q) Int.two).trans
      (congrArg (fun a => Int.emod a Int.two) (Eq.map₂ Int.mul hp hq)))

/-- Closure and reduction of a product. -/
theorem redMul {p q : FiniteRatio} (hp : Odd p) (hq : Odd q) :
    And (Odd (p.mul q)) (Eq (red (p.mul q)) ((red p).mul (red q))) :=
  ⟨oddProduct hp hq, reduceMul _ _⟩

/-- Closure and reduction of a sum. -/
theorem redAdd {p q : FiniteRatio} (hp : Odd p) (hq : Odd q) :
    And (Odd (p.add q)) (Eq (red (p.add q)) ((red p).add (red q))) :=
  have factor (x y : FiniteRatio) (h : Odd y) :
      Eq (reduce (x.num.mul (den y))) (red x) :=
    (reduceMul _ _).trans ((congrArg (red x).mul (oddOne h)).trans (F2.mul_one _))
  ⟨oddProduct hp hq, (reduceAdd _ _).trans
    (Eq.map₂ F2.add (factor p q hq) (factor q p hp))⟩

/-- Reduction commutes with a sum of exactly R terms. -/
theorem redSum (R : Nat) (f : Nat → FiniteRatio) (h : ∀ i, Nat.lt i R → Odd (f i)) :
    let s := sumRange FiniteRatio.zero FiniteRatio.add f R
    And (Odd s) (Eq (red s) (sumRange F2.zero F2.add (fun i => red (f i)) R)) :=
  let total := sumRange FiniteRatio.zero FiniteRatio.add f
  Nat.rec (motive := fun n => (∀ i, Nat.lt i n → Odd (f i)) →
    And (Odd (total n)) (Eq (red (total n)) (sumRange F2.zero F2.add (fun i => red (f i)) n)))
    (fun _ => ⟨rfl, rfl⟩)
    (fun n ih e =>
      let l := ih (fun i k => e i (Nat.lt_succ_of_lt k))
      let t := redAdd l.left (e n (Nat.lt_succ_self _))
      ⟨t.left, t.right.trans (congrArg (fun a => F2.add a (red (f n))) l.right)⟩) R h

variable {X Y Z : Type}

/-- Rank at most R over the two-element field, in coordinates. -/
def RankAtMost (R : Nat) (T : X → Y → Z → F2) : Prop :=
  Exists fun a : Nat → X → F2 => Exists fun b : Nat → Y → F2 =>
    Exists fun c : Nat → Z → F2 => ∀ x y z,
      Eq (T x y z) (sumRange F2.zero F2.add
        (fun i => ((a i x).mul (b i y)).mul (c i z)) R)

/-- Any length-R decomposition with odd-denominator factors reduces
entrywise to a length-R decomposition. No allocation of extra terms is needed. -/
theorem rankReduction (R : Nat) (T : X → Y → Z → Int)
    (a : Nat → X → FiniteRatio) (b : Nat → Y → FiniteRatio) (c : Nat → Z → FiniteRatio)
    (ha : ∀ i, Nat.lt i R → ∀ x, Odd (a i x))
    (hb : ∀ i, Nat.lt i R → ∀ y, Odd (b i y))
    (hc : ∀ i, Nat.lt i R → ∀ z, Odd (c i z))
    (h : ∀ x y z, (FiniteRatio.ofInt (T x y z)).Equivalent
      (sumRange FiniteRatio.zero FiniteRatio.add
        (fun i => ((a i x).mul (b i y)).mul (c i z)) R)) :
    RankAtMost R (fun x y z => reduce (T x y z)) :=
  ⟨fun i x => red (a i x), fun i y => red (b i y), fun i z => red (c i z),
    fun x y z =>
    let f := fun i => ((a i x).mul (b i y)).mul (c i z)
    let g := fun i => ((red (a i x)).mul (red (b i y))).mul (red (c i z))
    have term (i : Nat) (e : Nat.lt i R) : And (Odd (f i)) (Eq (red (f i)) (g i)) :=
      let u := redMul (ha i e x) (hb i e y)
      let v := redMul u.left (hc i e z)
      ⟨v.left, v.right.trans (congrArg (fun t => F2.mul t (red (c i z))) u.right)⟩
    let s := redSum R f (fun i e => (term i e).left)
    have congr : ∀ n, Nat.le n R →
        Eq (sumRange F2.zero F2.add (fun i => red (f i)) n) (sumRange F2.zero F2.add g n) :=
      Nat.rec (fun _ => rfl) (fun i ih e =>
        Eq.map₂ F2.add (ih (Nat.le_trans (Nat.le_succ i) e)) (term i e).right)
    (redEquivalent (p := FiniteRatio.ofInt (T x y z)) rfl s.left (h x y z)).trans
      (s.right.trans (congr R (Nat.le_refl _)))⟩

/-- Integer factors need no denominator hypotheses. -/
theorem rankReductionInt (R : Nat) (T : X → Y → Z → Int)
    (a : Nat → X → Int) (b : Nat → Y → Int) (c : Nat → Z → Int)
    (h : ∀ x y z, Eq (T x y z) (sumRange Int.zero Int.add
      (fun i => ((a i x).mul (b i y)).mul (c i z)) R)) :
    RankAtMost R (fun x y z => reduce (T x y z)) :=
  ⟨fun i x => reduce (a i x), fun i y => reduce (b i y), fun i z => reduce (c i z),
    fun x y z =>
    let f := fun i => ((a i x).mul (b i y)).mul (c i z)
    let g := fun i => ((reduce (a i x)).mul (reduce (b i y))).mul (reduce (c i z))
    have term (i) : Eq (reduce (f i)) (g i) :=
      (reduceMul _ _).trans (congrArg (fun t => F2.mul t (reduce (c i z))) (reduceMul _ _))
    have total : ∀ n, Eq (reduce (sumRange Int.zero Int.add f n))
        (sumRange F2.zero F2.add g n) :=
      Nat.rec rfl (fun i ih => (reduceAdd _ _).trans (Eq.map₂ F2.add ih (term i)))
    (congrArg reduce (h x y z)).trans (total R)⟩

/-- The sign of a shuffle reduces to one, for any number of inversions. -/
theorem signReduction (k : Nat) : Eq (reduce (power Int.one.neg k)) F2.one :=
  Nat.rec (motive := fun i => Eq (reduce (power Int.one.neg i)) F2.one) rfl
    (fun i ih => (reduceMul Int.one.neg (power Int.one.neg i)).trans ih) k

variable {s n : Nat}

/-- Fold over the ordered sites of a binary word. -/
def fold {A : Type} (base : A) (op : A → A → A) (n : Nat) : (Fin n → A) → A :=
  Nat.rec (motive := fun k => (Fin k → A) → A) (fun _ => base)
    (fun k recFold f => op (f (hd k)) (recFold (tail f))) n

/-- Size of a subset represented by its incidence word. -/
def size (x : Spin n) := fold 0 Nat.add n fun i => F2.rec 0 1 (x i)

/-- Integer indicator of a natural number equality. -/
def indicator (a b : Nat) : Int := Bool.rec Int.zero Int.one (Nat.beq a b)

/-- One excitation shared by s sites. -/
def w (x : Spin s) := indicator (size x) 1

/-- A tuple of three entries. -/
def triple {A : Type} (x y z : A) : Fin 3 → A := cons x (cons y (cons z Fin.elim0))

/-- The exchanged basis convention of the punctured parity tensor. -/
theorem wThree (a b c : F2) :
    Eq (w (triple a b c)) (TernaryTensorBridge.puncture
      (NotAllEqual.flipBit a) (NotAllEqual.flipBit b) (NotAllEqual.flipBit c)) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- In the punctured basis, columns 11 and 01 of the first flattening
form the identity matrix. Its determinant stays one under base change. -/
theorem puncturedFirstCutMinor :
    let t := TernaryTensorBridge.puncture
    And (Eq (t .zero .one .one) Int.one)
      (And (Eq (t .zero .zero .one) Int.zero)
        (And (Eq (t .one .one .one) Int.zero)
          (And (Eq (t .one .zero .one) Int.one)
            (Eq (TernaryTensorBridge.minor t .one .one .zero .one) Int.one)))) :=
  ⟨rfl, rfl, rfl, rfl, TernaryTensorBridge.cutMinors.right.left⟩

/-- Even after any change of scalars preserving zero and one, the first
flattening cannot be an outer product over a nontrivial commutative ring. -/
theorem puncturedFirstCutNotSimple {A : Type} (r : CommRingOps A Eq) (law : r.Laws)
    (ne : Not (Eq r.one r.zero)) (cast : Int → A)
    (zero : Eq (cast Int.zero) r.zero) (one : Eq (cast Int.one) r.one)
    (u : F2 → A) (v : F2 → F2 → A) :
    Not (∀ i j k, Eq (r.mul (u i) (v j k)) (cast (TernaryTensorBridge.puncture i j k))) :=
  fun h =>
    let e := puncturedFirstCutMinor
    have diag := (h .zero .one .one).trans ((congrArg cast e.left).trans one)
    have off := (h .one .one .one).trans ((congrArg cast e.right.right.left).trans zero)
    have last := (h .one .zero .one).trans
      ((congrArg cast e.right.right.right.left).trans one)
    have vanish : Eq (u .one) r.zero :=
      (law.mul_one _).symm.trans ((congrArg (r.mul (u .one)) diag.symm).trans
        ((law.mul_assoc _ _ _).symm.trans
          ((congrArg (fun t => r.mul t (v .one .one)) (law.mul_comm _ _)).trans
            ((law.mul_assoc _ _ _).trans
              ((congrArg (r.mul (u .zero)) off).trans (law.mul_zero _))))))
    ne (last.symm.trans ((congrArg (fun t => r.mul t (v .zero .one)) vanish).trans
      (law.zero_mul _)))

/-- The tensor power evaluated on s subsets of the n columns. -/
def wPower (x : Fin s → Spin n) : Int :=
  fold Int.one Int.mul n fun j => w (fun i => x i j)

/-- Mask for the multi-degree k. -/
def degrees (k : Fin s → Nat) (x : Fin s → Spin n) : Int :=
  fold Int.one Int.mul s fun i => indicator (size (x i)) (k i)

/-- Unsigned coefficient of an ordered partition of the columns. -/
def sector (k : Fin s → Nat) (x : Fin s → Spin n) := (degrees k x).mul (wPower x)

/-- Count crossings between occupied columns of successively ordered rows. -/
def inversions (x : Fin s → Spin n) : Nat :=
  fold 0 Nat.add s fun i => fold 0 Nat.add s fun j =>
    fold 0 Nat.add n fun p => fold 0 Nat.add n fun q =>
      Bool.rec 0 (Bool.rec 0 (F2.rec 0 1 ((x i p).mul (x j q)))
        (Nat.ble q.val.succ p.val)) (Nat.ble i.val.succ j.val)

/-- Top exterior product in the increasing basis. Its coefficient is zero
unless the rows partition the columns with the specified sizes. -/
def determinantSector (k : Fin s → Nat) (x : Fin s → Spin n) :=
  (power Int.one.neg (inversions x)).mul (sector k x)

/-- All multi-degree sectors coincide with the exterior coefficients at two. -/
theorem sectorReduction (k : Fin s → Nat) (x : Fin s → Spin n) :
    Eq (reduce (sector k x)) (reduce (determinantSector k x)) :=
  ((reduceMul _ (sector k x)).trans
    (congrArg (fun t => F2.mul t (reduce (sector k x))) (signReduction (inversions x)))).symm

/-- Three arbitrary degrees and any tensor power. -/
theorem wThreeReduction (a b c : Nat) (x y z : Spin n) :
    Eq (reduce (sector (triple a b c) (triple x y z)))
      (reduce (determinantSector (triple a b c) (triple x y z))) :=
  sectorReduction _ _

/-- The one-element subset indexed by a site. -/
def singleton (i : Fin n) : Spin n := fun p => F2.ofBool (Nat.beq i.val p.val)

/-- Three distinct sites contribute one to the permanent. -/
def Perm3 (i j k : Fin 3) : Int :=
  Bool.rec (Bool.rec (Bool.rec Int.one Int.zero (Nat.beq k.val i.val))
    Int.zero (Nat.beq j.val k.val)) Int.zero (Nat.beq i.val j.val)

/-- Levi-Civita symbol with positive orientation (0,1,2). -/
def Det3 (i j k : Fin 3) : Int :=
  (Bool.rec (motive := fun _ => Int) Int.one.neg Int.one (Nat.beq (Nat.mod i.val.succ 3)
    j.val)).mul (Perm3 i j k)

private theorem three {p : Fin 3 → Prop} (a : p (hd 2)) (b : p (hd 1).succ)
    (c : p (hd 0).succ.succ) : ∀ i, p i :=
  allFin a (allFin b (allFin c (fun i => Fin.elim0 i)))

/-- All 27 entries of the degree (1,1,1) tensors, including repeated sites. -/
theorem singletonSector : ∀ i j k : Fin 3,
    let x := triple (singleton i) (singleton j) (singleton k)
    And (Eq (sector (triple 1 1 1) x) (Perm3 i j k))
      (Eq (determinantSector (triple 1 1 1) x) (Det3 i j k)) :=
  three
    (three
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
    (three
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
    (three
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
      (three ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))

/-- The two arrays agree entry by entry in the binary field. -/
theorem permDet (i j k : Fin 3) : Eq (reduce (Perm3 i j k)) (reduce (Det3 i j k)) :=
  let e := singletonSector i j k
  (congrArg reduce e.left.symm).trans
    ((wThreeReduction 1 1 1 (singleton i) (singleton j) (singleton k)).trans
      (congrArg reduce e.right))

/-- Transposition of the last two sites changes the integer sign. -/
theorem distinct :
    let i := hd 2
    let j := (hd 0).succ.succ
    let k := (hd 1).succ
    And (Eq (Det3 i j k) Int.one.neg)
      (And (Eq (Perm3 i j k) Int.one) (Not (Eq (Det3 i j k) (Perm3 i j k)))) :=
  ⟨rfl, rfl, fun h => Nat.succ_ne_zero 0 (congrArg Int.toNat h.symm)⟩

/-- The one-dimensional target of the exterior product does not imply
tensor rank one. Two permutation entries force a nonzero repeated-index entry. -/
theorem notRankOne : Not (RankAtMost 1 (fun i j k => reduce (Det3 i j k))) :=
  fun h => h.elim fun a ha => ha.elim fun b hb => hb.elim fun c e =>
    let i := hd 2
    let j := (hd 1).succ
    let k := (hd 0).succ.succ
    have factors (x y : F2) : Eq (x.mul y) .one → And (Eq x .one) (Eq y .one) :=
      F2.rec (motive := fun t => Eq (t.mul y) .one → And (Eq t .one) (Eq y .one))
        (fun f => False.elim (F2.zero_ne_one f)) (fun f => ⟨rfl, f⟩) x
    have left : Eq (((a 0 i).mul (b 0 j)).mul (c 0 k)) .one := (e i j k).symm
    have right : Eq (((a 0 i).mul (b 0 k)).mul (c 0 j)) .one := (e i k j).symm
    have diag : Eq F2.zero (((a 0 i).mul (b 0 j)).mul (c 0 j)) := e i j j
    F2.zero_ne_one (diag.trans
      (Eq.map₂ F2.mul (factors _ _ left).left (factors _ _ right).right))

/-- A symmetric simple tensor on the three coordinates. -/
def pure (v : Fin 3 → Int) (i j k : Fin 3) := ((v i).mul (v j)).mul (v k)

/-- Four simple tensors give four times the permanent. Dividing one
factor in each term by four gives a rational rank bound. -/
theorem permFour : ∀ i j k : Fin 3,
    let t := fun a b c => pure (triple a b c) i j k
    let p := Int.one
    let m := p.neg
    Eq ((Int.ofNat 4).mul (Perm3 i j k))
      ((((t p p p).add (t p m m)).add (t m p m)).add (t m m p)) :=
  three
    (three (three rfl rfl rfl) (three rfl rfl rfl) (three rfl rfl rfl))
    (three (three rfl rfl rfl) (three rfl rfl rfl) (three rfl rfl rfl))
    (three (three rfl rfl rfl) (three rfl rfl rfl) (three rfl rfl rfl))

/-- Integer cube. -/
def cube (x : Int) := (x.mul x).mul x

open Polynomial (Expr e0 e1 e2)

/-- Cubic polarization with the complete factor 24. -/
theorem polarization (x y z : Int) :
    Eq ((((Int.ofNat 24).mul x).mul y).mul z)
      ((((cube ((x.add y).add z)).add (cube ((x.sub y).sub z))).add
        (cube ((x.neg.add y).sub z))).add (cube ((x.neg.sub y).add z))) :=
  let vars := Polynomial.Variables.cons x (.cons y (.cons z (.nil intRing)))
  let four := Expr.two.mul Expr.two
  let c := fun a : Expr => a.square.mul a
  Polynomial.prove intRing intRingLaws vars
    ((((four.mul (four.add Expr.two)).mul e0).mul e1).mul e2)
    ((((c ((e0.add e1).add e2)).add (c ((e0.sub e1).sub e2))).add
      (c ((e0.neg.add e1).sub e2))).add (c ((e0.neg.sub e1).add e2))) rfl

/-- The even denominator cannot be treated as a unit at two. -/
theorem polarizationFactor :
    And (Eq 24 ((Nat.pow 2 3).mul 3)) (Eq (reduce (Int.ofNat 24)) .zero) := ⟨rfl, rfl⟩

end Omega.TernaryReduction
