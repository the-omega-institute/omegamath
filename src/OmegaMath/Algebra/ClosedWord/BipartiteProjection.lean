/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Nat.Lemmas
public import OmegaMath.Algebra.ClosedWord.Symplectic
public import OmegaMath.Combinatorics.CycleDuality

/-!
Omega original.

Bipartite controlled phases on binary registers. Row elimination counts
the masks whose partner tag vanishes. Two successive flip masks give
independent coordinates, so the kernel count is squared. All equalities
of vectors are pointwise. The final Gram calculation uses integer rows
in an orbit basis with signs absorbed into the coefficients.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.BipartiteProjection

open CycleDuality

variable {m n : Nat}

/-- Binary coupling matrix between registers. -/
abbrev Matrix (m n : Nat) := Fin m → Spin n

/-- Partner tag Mᵀu. -/
def tag (M : Matrix m n) (u : Spin m) (j : Fin n) : F2 := dot m u (fun i => M i j)

/-- A mask in the kernel of the transpose. -/
def Silent (M : Matrix m n) (u : Spin m) := ∀ j, Eq (tag M u j) .zero

/-- Tags add under binary mask addition. -/
theorem tagAdd (M : Matrix m n) (u v : Spin m) (j : Fin n) :
    Eq (tag M (join u v) j) ((tag M u j).add (tag M v j)) := dot_join u v _

private theorem dotPoint {u v : Spin n} (e : ∀ i, Eq (u i) (v i)) (b : Spin n) :
    Eq (dot n u b) (dot n v b) :=
  Nat.rec (motive := fun n => ∀ u v b : Spin n, (∀ i, Eq (u i) (v i)) →
    Eq (dot n u b) (dot n v b)) (fun _ _ _ _ => rfl)
    (fun n ih u v b h => Eq.map₂ F2.add
      (congrArg (fun a : F2 => a.mul (b (hd n))) (h (hd n)))
      (ih (tail u) (tail v) (tail b) (fun i => h i.succ))) n u v b e

/-- Computational basis phase exponent of the CZ network. -/
def phase (M : Matrix m n) (a : Spin m) (b : Spin n) := dot n (tag M a) b

/-- Conjugating a flip adds the partner Z mask Mᵀu. -/
theorem transport (M : Matrix m n) (a u : Spin m) (b : Spin n) :
    Eq ((phase M (join a u) b).add (phase M a b)) (dot n (tag M u) b) :=
  have p := (dotPoint (u := tag M (join a u)) (v := join (tag M a) (tag M u))
    (tagAdd M a u) b).trans (dot_join _ _ b)
  let t := phase M a b
  (congrArg (fun z : F2 => z.add t) (p.trans (F2.add_comm _ _))).trans
    ((F2.add_assoc _ t t).trans ((congrArg (phase M u b).add (F2.add_self t)).trans
      (F2.add_zero _)))

/-- Forward and reverse turns in binary Pauli coordinates. -/
def turn (r : Bool) (x z : F2) : Prod F2 F2 :=
  Bool.rec (motive := fun _ => Prod F2 F2) ⟨x.add z, x⟩ ⟨z, x.add z⟩ r

/-- Next flip mask bit. -/
def next (r : Bool) (x z : F2) := (turn r x z).fst

/-- Recover a phase bit from successive flip bits. -/
def decode (r : Bool) (x y : F2) := Bool.rec (motive := fun _ => F2) (x.add y) y r

/-- The two mask coordinates can be chosen independently. -/
theorem coordinates (r : Bool) (x z : F2) :
    And (Eq (decode r x (next r x z)) z) (Eq (next r x (decode r x z)) z) :=
  have e : Eq (x.add (x.add z)) z :=
    (F2.add_assoc x x z).symm.trans (congrArg (fun t : F2 => t.add z) (F2.add_self x))
  Bool.rec ⟨e, e⟩ ⟨rfl, rfl⟩ r

/-- The third flip bit is the sum of the first two. -/
theorem advance (r : Bool) (x z : F2) :
    Eq (next r (next r x z) (turn r x z).snd) (x.add (next r x z)) :=
  Bool.rec (F2.add_comm (x.add z) x) rfl r

/-- The flip exponent pairs with the Z direction. -/
theorem xExponent (x : F4) : Eq (sympAxis x .two) (F2.ofBool x.low) :=
  F4.rec rfl rfl rfl rfl x

/-- Successive flip masks. -/
def masks (r : Fin m → Bool) (x z : Spin m) : Prod (Spin m) (Spin m) :=
  ⟨x, fun i => next (r i) (x i) (z i)⟩

/-- Pauli coordinates from successive flip masks. -/
def unpack (r : Fin m → Bool) (u v : Spin m) : Prod (Spin m) (Spin m) :=
  ⟨u, fun i => decode (r i) (u i) (v i)⟩

/-- Both coordinate round trips, pointwise. -/
theorem maskInverse (r : Fin m → Bool) (x z : Spin m) (i : Fin m) :
    And (Eq ((unpack r x (masks r x z).snd).snd i) (z i))
      (Eq ((masks r x (unpack r x z).snd).snd i) (z i)) := coordinates _ _ _

/-- The third tag is the sum of the two independent tags. -/
theorem thirdTag (M : Matrix m n) (r : Fin m → Bool) (x z : Spin m) (j : Fin n) :
    Eq (tag M (fun i => next (r i) (next (r i) (x i) (z i)) (turn (r i) (x i) (z i)).snd) j)
      ((tag M x j).add (tag M (masks r x z).snd j)) :=
  (dotPoint (v := join x (masks r x z).snd)
    (u := fun i => next (r i) (next (r i) (x i) (z i)) (turn (r i) (x i) (z i)).snd)
    (fun i => advance (r i) (x i) (z i)) (fun i => M i j)).trans (tagAdd _ _ _ _)

/-- A one-step overlap on the partner register. -/
def SameOrbit (s : Fin n → Bool) (a b : Spin n) :=
  ∀ j, Eq (turn (s j) .zero (a j)) ⟨.zero, b j⟩

/-- A nontrivial pure Z tag leaves the Z axis after one step. -/
theorem overlap (s : Fin n → Bool) (M : Matrix m n) (u v : Spin m) :
    Iff (SameOrbit s (tag M u) (tag M v)) (And (Silent M u) (Silent M v)) :=
  have zero (r : Bool) : Eq (turn r .zero .zero) ⟨.zero, .zero⟩ := Bool.rec rfl rfl r
  have test (r : Bool) (a b : F2) (h : Eq (turn r .zero a) ⟨.zero, b⟩) :
      And (Eq a .zero) (Eq b .zero) :=
    have e : Eq (next r .zero a) a := Bool.rec rfl rfl r
    have p := e.symm.trans (congrArg Prod.fst h)
    ⟨p, congrArg Prod.snd (h.symm.trans ((congrArg (turn r .zero) p).trans (zero r)))⟩
  ⟨fun h => ⟨fun j => (test _ _ _ (h j)).left, fun j => (test _ _ _ (h j)).right⟩,
    fun h j => (congrArg (turn (s j) .zero) (h.left j)).trans
      ((zero _).trans (congrArg (Prod.mk F2.zero) (h.right j).symm))⟩

/-- All three cyclic overlaps have one truth value. -/
theorem orbitTest (s : Fin n → Bool) (M : Matrix m n) (u v : Spin m) :
    let p := And (Silent M u) (Silent M v)
    And (Iff (SameOrbit s (tag M u) (tag M v)) p)
      (And (Iff (SameOrbit s (tag M v) (tag M (join u v))) p)
        (Iff (SameOrbit s (tag M (join u v)) (tag M u)) p)) :=
  have both (a : Silent M u) (b : Silent M v) : Silent M (join u v) :=
    fun j => (tagAdd M u v j).trans (Eq.map₂ F2.add (a j) (b j))
  ⟨overlap _ _ _ _, (overlap _ _ _ _).trans
    ⟨fun h => ⟨fun j => (F2.add_zero _).symm.trans
      ((congrArg (tag M u j).add (h.left j).symm).trans
        ((tagAdd M u v j).symm.trans (h.right j))), h.left⟩,
      fun h => ⟨h.right, both h.left h.right⟩⟩,
    (overlap _ _ _ _).trans
      ⟨fun h => ⟨h.right, fun j => (congrArg (fun t : F2 => t.add (tag M v j))
        (h.right j).symm).trans ((tagAdd M u v j).symm.trans (h.left j))⟩,
        fun h => ⟨both h.left h.right, h.left⟩⟩⟩

/-- Sum over the binary cube, including the unique empty mask. -/
def total (m : Nat) : (Spin m → Nat) → Nat :=
  Nat.rec (motive := fun j => (Spin j → Nat) → Nat) (fun f => f Fin.elim0)
    (fun _ s f => (s (fun u => f (cons .zero u))).add (s (fun u => f (cons .one u)))) m

/-- Kernel indicator. -/
def kernelBit (M : Matrix m n) (u : Spin m) : Nat := Bool.rec 0 1 (even n (tag M u))

/-- Number of masks with vanishing tag. -/
def kernelSize (M : Matrix m n) := total m (kernelBit M)

/-- Number of pairs of silent masks. -/
def untouched (M : Matrix m n) :=
  total m fun u => total m fun v => (kernelBit M u).mul (kernelBit M v)

private theorem totalCongr (a b : Spin m → Nat) (h : ∀ i, Eq (a i) (b i)) :
    Eq (total m a) (total m b) :=
  Nat.rec (motive := fun m => ∀ a b : Spin m → Nat, (∀ i, Eq (a i) (b i)) →
    Eq (total m a) (total m b)) (fun _ _ h => h _)
    (fun _ ih a b h =>
      have step (t : F2) := ih (fun x => a (cons t x)) (fun x => b (cons t x))
        (fun x => h (cons t x))
      Eq.map₂ Nat.add (step .zero) (step .one)) m a b h

private theorem totalMul (a : Spin m → Nat) (c : Nat) :
    Eq (total m (fun i => c.mul (a i))) (c.mul (total m a)) :=
  Nat.rec (motive := fun m => ∀ a : Spin m → Nat,
    Eq (total m (fun i => c.mul (a i))) (c.mul (total m a))) (fun _ => rfl)
    (fun _ ih a => (Eq.map₂ Nat.add (ih (fun x => a (cons .zero x)))
      (ih (fun x => a (cons .one x)))).trans (Nat.mul_add _ _ _).symm) m a

/-- Independent masks square the kernel size. -/
theorem kernelSquare (M : Matrix m n) :
    Eq (untouched M) ((kernelSize M).mul (kernelSize M)) :=
  (totalCongr _ (fun u => (kernelSize M).mul (kernelBit M u)) (fun u =>
    (totalMul (kernelBit M) (kernelBit M u)).trans (Nat.mul_comm _ _))).trans (totalMul _ _)

/-- Translation invariance without function extensionality. -/
theorem translate (u : Spin m) (a b : Spin m → Nat)
    (h : ∀ x y : Spin m, (∀ i, Eq (y i) ((u i).add (x i))) → Eq (a x) (b y)) :
    Eq (total m a) (total m b) :=
  Nat.rec (motive := fun m => ∀ (u : Spin m) (a b : Spin m → Nat),
      (∀ x y : Spin m, (∀ i, Eq (y i) ((u i).add (x i))) → Eq (a x) (b y)) →
        Eq (total m a) (total m b))
    (fun _ _ _ h => h _ _ (fun i => Fin.elim0 i))
    (fun m ih u a b h =>
      let part := fun t => total m (fun y => b (cons t y))
      have step (t : F2) := ih (tail u) (fun x => a (cons t x))
        (fun y => b (cons ((u (hd m)).add t) y))
        (fun _ _ e => h _ _ (allFin rfl e))
      have perm (t : F2) : Eq ((part (t.add .zero)).add (part (t.add .one))) (total _ b) :=
        F2.rec rfl (Nat.add_comm _ _) t
      (Eq.map₂ Nat.add (step .zero) (step .one)).trans (perm _)) m u a b h

/-- A nonzero sum exhibits a mask with nonzero weight. -/
theorem findMask (a : Spin m → Nat) (h : Not (Eq (total m a) 0)) :
    Exists fun x => Not (Eq (a x) 0) :=
  Nat.rec (motive := fun m => ∀ a : Spin m → Nat, Not (Eq (total m a) 0) →
    Exists fun x => Not (Eq (a x) 0)) (fun _ h => ⟨Fin.elim0, h⟩)
    (fun m ih a h =>
      have step (t : F2) (p : Not (Eq (total m (fun x => a (cons t x))) 0)) :
          Exists fun x => Not (Eq (a x) 0) :=
        let ⟨x, e⟩ := ih _ p
        ⟨cons t x, e⟩
      (Nat.eq_zero_or_pos (total m (fun x => a (cons .zero x)))).elim
        (fun k => step .one (fun e => h (Eq.map₂ Nat.add k e)))
        (fun k => step .zero (Nat.ne_of_gt k))) m a h

/-- Number of expressions of the first row as a sum of later rows. -/
def dependencies (M : Matrix m.succ n) := total m (fun x => kernelBit M (cons .one x))

/-- The first row belongs to the span of the tail. -/
def InSpan (M : Matrix m.succ n) :=
  Exists fun u : Spin m => ∀ j, Eq (M (hd m) j) (tag (tail M) u j)

/-- Extract the coefficients of a dependence. -/
theorem dependent (M : Matrix m.succ n) (h : Not (Eq (dependencies M) 0)) : InSpan M :=
  let ⟨u, p⟩ := findMask (m := m) (fun x => kernelBit M (cons .one x)) h
  have e : Silent M (cons .one u) :=
    (allEven _).mp ((Bool.eq_false_or_eq_true (even n (tag M (cons .one u)))).elim
      (fun t => t) (fun t => False.elim (p (congrArg (Bool.rec (motive := fun _ => Nat) 0 1) t))))
  have cancel (a b : F2) (q : Eq (a.add b) .zero) : Eq a b :=
    (F2.add_zero a).symm.trans ((congrArg a.add (F2.add_self b).symm).trans
      ((F2.add_assoc _ _ _).symm.trans (congrArg (fun t : F2 => t.add b) q)))
  ⟨u, fun j => cancel _ _ (e j)⟩

/-- A nonempty fibre is a translate of the kernel. -/
theorem dependencyCount (M : Matrix m.succ n) (h : InSpan M) :
    Eq (dependencies M) (kernelSize (tail M)) :=
  let ⟨u, p⟩ := h
  translate u (fun x => kernelBit M (cons .one x)) (kernelBit (tail M)) (fun x y e =>
    have same (j : Fin n) : Eq (tag M (cons .one x) j) (tag (tail M) y j) :=
      (congrArg (fun t : F2 => t.add (tag (tail M) x j)) (p j)).trans
        ((tagAdd (tail M) u x j).symm.trans
          (dotPoint (u := join u x) (v := y) (fun i => (e i).symm) _))
    have iff : Iff (Silent M (cons .one x)) (Silent (tail M) y) :=
      ⟨fun k j => (same j).symm.trans (k j), fun k j => (same j).trans (k j)⟩
    congrArg (Bool.rec (motive := fun _ => Nat) 0 1)
      (Bool.eq_iff_iff.mpr ((allEven _).trans (iff.trans (allEven _).symm))))

/-- A new pivot increases rank exactly when there are no dependencies. -/
def pivot (r k : Nat) : Nat := Nat.casesOn k r.succ (fun _ => r)

/-- Greedy row rank, scanning from the last row to the first. -/
def rowRank (M : Matrix m n) : Nat :=
  Nat.rec (motive := fun k => Matrix k n → Nat) (fun _ => 0)
    (fun _ f A => pivot (f (tail A)) (dependencies A)) m M

/-- Rank-nullity in counting form for every binary matrix. -/
theorem kernelCount (M : Matrix m n) :
    And (Nat.le (rowRank M) m) (Eq (kernelSize M) (Nat.pow 2 (m.sub (rowRank M)))) :=
  Nat.rec (motive := fun m => ∀ M : Matrix m n,
    And (Nat.le (rowRank M) m) (Eq (kernelSize M) (Nat.pow 2 (m.sub (rowRank M)))))
    (fun M => ⟨Nat.le.refl, congrArg (Bool.rec (motive := fun _ => Nat) 0 1)
      ((allEven (tag M Fin.elim0)).mpr (fun _ => rfl))⟩)
    (fun m ih M =>
      let r := rowRank (tail M)
      let k := kernelSize (tail M)
      let ⟨le, c⟩ := ih (tail M)
      Nat.casesOn (motive := fun j => Eq (dependencies M) j →
        And (Nat.le (pivot r j) m.succ)
          (Eq (k.add j) (Nat.pow 2 (m.succ.sub (pivot r j))))) (dependencies M)
        (fun _ => ⟨Nat.succ_le_succ le,
          c.trans (congrArg (Nat.pow 2) (Nat.succ_sub_succ m r).symm)⟩)
        (fun j e =>
          have d := dependencyCount M (dependent M (fun h => Nat.succ_ne_zero j (e.symm.trans h)))
          ⟨Nat.le.step le, (Eq.map₂ Nat.add c (e.symm.trans (d.trans c))).trans
            ((Nat.mul_two _).symm.trans ((Nat.pow_succ 2 _).symm.trans
              (congrArg (Nat.pow 2) (Nat.succ_sub le).symm)))⟩) rfl) m M

/-- The branch test for a redundant row is precisely span membership. -/
theorem spanTest (M : Matrix m.succ n) : Iff (Not (Eq (dependencies M) 0)) (InSpan M) :=
  ⟨dependent M, fun h e => Nat.ne_of_gt (Nat.two_pow_pos _)
    (((dependencyCount M h).trans (kernelCount (tail M)).right).symm.trans e)⟩

/-- Number of untouched labels as a function of greedy rank. -/
theorem untouchedCount (M : Matrix m n) :
    Eq (untouched M) (Nat.pow 4 (m.sub (rowRank M))) :=
  let h := (kernelCount M).right
  (kernelSquare M).trans ((Eq.map₂ Nat.mul h h).trans (Nat.mul_pow 2 2 _).symm)

/-- Two moving coordinates for each separated triple of labels. -/
def fixedRank (M : Matrix m n) := Nat.div (Nat.mul 2 ((Nat.pow 4 m).sub (untouched M))) 3

/-- The count expressed in terms of row rank. -/
theorem fixedByRank (M : Matrix m n) :
    Eq (fixedRank M) (Nat.div (Nat.mul 2 ((Nat.pow 4 m).sub (Nat.pow 4 (m.sub (rowRank M))))) 3) :=
  congrArg (fun k => Nat.div (Nat.mul 2 ((Nat.pow 4 m).sub k)) 3) (untouchedCount M)

/-- Three signed coefficients on a cyclic orbit. -/
abbrev Row := Prod Int (Prod Int Int)

/-- Orbit sum. -/
def sum (v : Row) := (v.fst.add v.snd.fst).add v.snd.snd

/-- Squared integer magnitude. -/
def sq (a : Int) := a.natAbs.mul a.natAbs

/-- Squared row norm. -/
def norm (v : Row) := ((sq v.fst).add (sq v.snd.fst)).add (sq v.snd.snd)

/-- Three times the projection onto constants. -/
def mean3 (v : Row) : Row := ⟨sum v, sum v, sum v⟩

/-- Three times the complementary projection. -/
def residual3 (v : Row) : Row :=
  let f := fun a => ((Int.ofNat 3).mul a).sub (sum v)
  ⟨f v.fst, f v.snd.fst, f v.snd.snd⟩

private theorem scaleSq (k : Nat) (a : Int) :
    Eq (sq ((Int.ofNat k).mul a)) ((k.mul k).mul (sq a)) :=
  let h := Int.natAbs_mul (Int.ofNat k) a
  (Eq.map₂ Nat.mul h h).trans (Nat.mul_mul_mul_comm _ _ _ _)

private theorem collect (k a b c : Nat) :
    Eq (((k.mul a).add (k.mul b)).add (k.mul c)) (k.mul ((a.add b).add c)) :=
  (congrArg (fun t : Nat => t.add (k.mul c)) (Nat.mul_add k a b).symm).trans
    (Nat.mul_add _ _ _).symm

/-- A separated column has just one input coefficient. -/
def column (a : Int) : Row := ⟨a, Int.zero, Int.zero⟩

/-- Gram entries and orthogonality of a separated column. -/
theorem rowGram (a : Int) :
    And (Eq (norm (mean3 (column a))) (Nat.mul 3 (sq a)))
      (And (Eq (norm (residual3 (column a))) (Nat.mul 6 (sq a)))
        (∀ t : Int, Eq (t.mul (sum (residual3 (column a)))) Int.zero)) :=
  have h : Eq (sum (column a)) a := (Int.add_zero _).trans (Int.add_zero a)
  have z : Eq (Int.zero.sub (sum (column a))) a.neg :=
    (congrArg Int.zero.sub h).trans (Int.zero_sub _)
  have p : Eq (((Int.ofNat 3).mul a).sub (sum (column a))) (Int.two.mul a) :=
    (Eq.map₂ Int.sub ((Int.add_mul Int.two Int.one a).trans
      (congrArg (Int.two.mul a).add (Int.one_mul a))) h).trans (Int.add_sub_cancel _ _)
  have e : Eq (sq a.neg) (sq a) := Eq.map₂ Nat.mul (Int.natAbs_neg a) (Int.natAbs_neg a)
  have n := (congrArg sq z).trans e
  have twice : Eq (Int.two.mul a) (a.add a) :=
    (Int.add_mul Int.one Int.one a).trans (Eq.map₂ Int.add (Int.one_mul a) (Int.one_mul a))
  have w : Eq ((Int.two.mul a).add a.neg) a :=
    (congrArg (fun t : Int => t.add a.neg) twice).trans (Int.add_sub_cancel _ _)
  ⟨(congrArg (fun t => norm ⟨t, t, t⟩) h).trans
      ((congrArg (fun t : Nat => t.add (sq a)) (Nat.two_mul _).symm).trans
        (Nat.succ_mul 2 _).symm),
    (Eq.map₂ Nat.add (Eq.map₂ Nat.add ((congrArg sq p).trans (scaleSq 2 a)) n) n).trans
      ((congrArg (fun t : Nat => t.add (sq a)) (Nat.succ_mul 4 _).symm).trans
        (Nat.succ_mul 5 _).symm),
    fun t => (congrArg t.mul ((Eq.map₂ Int.add ((Eq.map₂ Int.add p z).trans w) z).trans
      (Int.sub_self a))).trans (Int.mul_zero _)⟩

/-- Norm on three mutually separated orbits. -/
def spread (g : Row → Row) (v : Row) :=
  ((norm (g (column v.fst))).add (norm (g (column v.snd.fst)))).add (norm (g (column v.snd.snd)))

/-- The two squared norms split in ratio one to two. -/
theorem separated (v : Row) :
    And (Eq (spread mean3 v) (Nat.mul 3 (norm v)))
      (Eq (spread residual3 v) (Nat.mul 6 (norm v))) :=
  ⟨(Eq.map₂ Nat.add (Eq.map₂ Nat.add (rowGram _).left (rowGram _).left)
      (rowGram _).left).trans (collect _ _ _ _),
    (Eq.map₂ Nat.add (Eq.map₂ Nat.add (rowGram _).right.left (rowGram _).right.left)
      (rowGram _).right.left).trans (collect _ _ _ _)⟩

/-- A zero-sum row on a single orbit remains wholly in the complement. -/
theorem unchanged (v : Row) (z : Eq (sum v) Int.zero) :
    And (Eq (norm (mean3 v)) 0) (Eq (norm (residual3 v)) (Nat.mul 9 (norm v))) :=
  have tr (a : Int) : Eq (sq (((Int.ofNat 3).mul a).sub (sum v))) (Nat.mul 9 (sq a)) :=
    (congrArg sq ((congrArg ((Int.ofNat 3).mul a).sub z).trans (Int.sub_zero _))).trans
      (scaleSq 3 a)
  ⟨congrArg (fun t => norm ⟨t, t, t⟩) z,
    (Eq.map₂ Nat.add (Eq.map₂ Nat.add (tr _) (tr _)) (tr _)).trans (collect _ _ _ _)⟩

/-- The two masks decide the orbit geometry and hence the projection norms.
The projections have been multiplied by three, scaling squared norms by nine. -/
theorem projection (s : Fin n → Bool) (M : Matrix m n) (u v : Spin m)
    (a : Row) (z : Eq (sum a) Int.zero) :
    Or (And (Silent M u) (And (Silent M v) (And (SameOrbit s (tag M u) (tag M v))
      (And (Eq (norm (mean3 a)) 0) (Eq (norm (residual3 a)) (Nat.mul 9 (norm a)))))))
      (And (Not (SameOrbit s (tag M u) (tag M v)))
        (And (Not (SameOrbit s (tag M v) (tag M (join u v))))
          (And (Not (SameOrbit s (tag M (join u v)) (tag M u)))
            (And (Eq (spread mean3 a) (Nat.mul 3 (norm a)))
              (Eq (spread residual3 a) (Nat.mul 6 (norm a))))))) :=
  have test (x : Spin m) : Or (Silent M x) (Not (Silent M x)) :=
    (Bool.eq_false_or_eq_true (even n (tag M x))).elim
      (fun h => .inl ((allEven _).mp h))
      (fun h => .inr (fun p => Bool.false_ne_true (h.symm.trans ((allEven _).mpr p))))
  let t := orbitTest s M u v
  have off (p : Not (And (Silent M u) (Silent M v))) :=
    And.intro (fun w => p (t.left.mp w)) (And.intro (fun w => p (t.right.left.mp w))
      (And.intro (fun w => p (t.right.right.mp w)) (separated a)))
  (test u).elim (fun x => (test v).elim
    (fun y => .inl ⟨x, y, t.left.mpr ⟨x, y⟩, unchanged a z⟩)
    (fun y => .inr (off (fun h => y h.right)))) (fun x => .inr (off (fun h => x h.left)))

end Omega.ClosedWord.BipartiteProjection
