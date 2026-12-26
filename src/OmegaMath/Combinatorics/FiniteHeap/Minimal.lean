/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.FiniteHeap.RankFive
public import OmegaMath.Combinatorics.FiniteHeap.SixPoints
public import OmegaMath.Combinatorics.FiniteHeap.SymmetricThree

/-!
Omega original.

Every finite heap with the comparison laws has kernel rank at least five and at least six points.
Both bounds are attained together only by the six permutations of three letters with the kernel that
counts common values, up to a bijection preserving the operation and the kernel.
Positive semidefiniteness is not assumed.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap.Comparison

open KernelRank (Row)

private theorem ratio_eqv_of_eq {a b : FiniteRatio} (h : Eq a b) : a.Equivalent b :=
  Eq.subst (motive := fun t => a.Equivalent t) h (FiniteRatio.equivalent_refl a)

private theorem term_le_sum (f : Nat → FiniteRatio)
    (h : ∀ i, FiniteRatio.Le FiniteRatio.zero (f i)) (n : Nat) :
    And (FiniteRatio.Le FiniteRatio.zero (FactorRank.sum rationalRing f n))
      (∀ i, Nat.lt i n → (f i).Le (FactorRank.sum rationalRing f n)) :=
  let law := rationalRingLaws
  Nat.rec (motive := fun n => And
      (FiniteRatio.Le FiniteRatio.zero (FactorRank.sum rationalRing f n))
      (∀ i, Nat.lt i n → (f i).Le (FactorRank.sum rationalRing f n)))
    (And.intro (FiniteRatio.le_refl FiniteRatio.zero)
      (fun i hi => False.elim (Nat.not_succ_le_zero i hi)))
    (fun n ih =>
      let s := FactorRank.sum rationalRing f n
      have grow : s.Le (s.add (f n)) := FiniteRatio.le_trans
        (FiniteRatio.ge_of_equivalent (law.add_zero s)) (FiniteRatio.add_le_add_left (h n) s)
      have last : (f n).Le (s.add (f n)) := FiniteRatio.le_trans
        (FiniteRatio.ge_of_equivalent (law.zero_add (f n)))
        (FiniteRatio.add_le_add_right ih.left (f n))
      And.intro (FiniteRatio.le_trans ih.left grow) (fun i hi =>
        Arithmetic.natEq_cases i n (fun _ => (f i).Le (s.add (f n)))
          (fun e => Eq.subst (motive := fun j => (f j).Le (s.add (f n))) e.symm last)
          (fun hne => FiniteRatio.le_trans (ih.right i
            (Arithmetic.lt_of_le_of_ne (Nat.le_of_succ_le_succ hi) hne)) grow))) n

private theorem two_ne_zero : Not (rationalRing.eqv rationalRing.two rationalRing.zero) :=
  fun e => Int.ofNat_succ_ne_zero _ (FiniteRatio.equivalent_zero_iff_num_eq_zero.mp e)

private theorem one_add_ne_zero {x : FiniteRatio} (h : FiniteRatio.Le FiniteRatio.zero x) :
    Not ((FiniteRatio.one.add x).Equivalent FiniteRatio.zero) :=
  fun e => FiniteRatio.ne_zero_of_pos (FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
    (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent
      (rationalRingLaws.add_zero FiniteRatio.one))
      (FiniteRatio.add_le_add_left h FiniteRatio.one))) e

variable {X : Type} {op : X → X → X → X} {K : X → X → FiniteRatio}

/-- At any base point the kernel is invariant under the translations of the group. -/
theorem invariantKernel (C : SignedComparisonLaws op K) (o : X) :
    InvariantKernel rationalRing ((Heap.mk op : Heap X Eq).groupAt o).mul K where
  symm := C.symm
  left g x y := C.left x y g o
  right g x y := C.right x y o g

/-- Points with the same reading as a point with itself are equal. -/
theorem separates (C : SignedComparisonLaws op K) (x y : X)
    (h : (K x y).Equivalent (K x x)) : Eq x y :=
  (C.one_iff x y).mp (FiniteRatio.equivalent_trans h ((C.one_iff x x).mpr rfl))

/-- The kernel of a finite heap with the comparison laws factors through `m` rational
coordinates only when `5 ≤ m`. Positive semidefiniteness is not assumed. -/
theorem five_le (C : ComparisonLaws op K) {n : Nat} (E : Enumeration X n) (m : Nat)
    (h : KernelRank.FactorsThrough (fun x y => (K x y).toRatio) m) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ m :=
  C.noncommutative.elim (fun a t => t.elim (fun o t => t.elim (fun b hab =>
    h.elim (fun f t => t.elim (fun g factor =>
      five_le_rank rationalRingLaws KernelRank.rational_domain two_ne_zero (C.heap.groupAt_laws o)
        (invariantKernel C.toSignedComparisonLaws o)
        (separates C.toSignedComparisonLaws) E
        (fun e => FiniteRatio.ne_zero_of_pos
          (FiniteRatio.lt_of_lt_of_le FiniteRatio.zero_lt_one
            (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent
              ((C.one_iff (E.point (E.index o)) o).mpr (E.point_index o)))
              ((term_le_sum (fun i => K (E.point i) o) (fun i => C.nonneg (E.point i) o) n).right
                (E.index o) (E.index_lt o)))) e)
        a b hab m f g factor)))))

/-- A finite heap with the signed comparison laws has at least six points. -/
theorem six_le (C : SignedComparisonLaws op K) {n : Nat} (E : Enumeration X n) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ.succ n :=
  C.noncommutative.elim (fun _ t => t.elim (fun o t => t.elim (fun _ hab =>
    GroupLaws.six_le (C.heap.groupAt_laws o) E hab)))

/-- The map from the six permutations determined by two elements. -/
def word (G : GroupOps X Eq) (s t : X) (g : Perm) : X :=
  Perm.rec (motive := fun _ => X) G.one s t (G.mul s t) (G.mul t s) (G.mul (G.mul s t) s) g

/-- Two involutions with the braid relation define a homomorphism from the six permutations. -/
theorem word_mul {G : GroupOps X Eq} (h : G.Laws) {s t : X}
    (b : GroupLaws.BraidPair G s t) (g k : Perm) :
    Eq (word G s t (g.mul k)) (G.mul (word G s t g) (word G s t k)) :=
  let F := word G s t
  have undo_s : ∀ x, Eq (G.mul s (G.mul s x)) x := fun x => (h.mul_assoc s s x).symm.trans
    ((congrArg (fun z => G.mul z x) b.left).trans (h.one_mul x))
  have undo_t : ∀ x, Eq (G.mul t (G.mul t x)) x := fun x => (h.mul_assoc t t x).symm.trans
    ((congrArg (fun z => G.mul z x) b.right.left).trans (h.one_mul x))
  have braid := b.right.right.left.trans (h.mul_assoc t s t)
  have left_s : ∀ k, Eq (F (Perm.s.mul k)) (G.mul s (F k)) := Perm.all
    (h.mul_one s).symm b.left.symm rfl (undo_s t).symm (h.mul_assoc s t s)
    ((undo_s (G.mul t s)).symm.trans (congrArg (G.mul s) (h.mul_assoc s t s).symm))
  have left_t : ∀ k, Eq (F (Perm.t.mul k)) (G.mul t (F k)) := Perm.all
    (h.mul_one t).symm rfl b.right.left.symm braid (undo_t s).symm
    ((undo_t (G.mul s t)).symm.trans (congrArg (G.mul t) braid.symm))
  have product : ∀ a c, (∀ k, Eq (F (a.mul k)) (G.mul (F a) (F k))) →
      (∀ k, Eq (F (c.mul k)) (G.mul (F c) (F k))) → Eq (F (a.mul c)) (G.mul (F a) (F c)) →
        ∀ k, Eq (F ((a.mul c).mul k)) (G.mul (F (a.mul c)) (F k)) := fun a c ha hc e k =>
    (congrArg F (Perm.group.mul_assoc a c k)).trans ((ha (c.mul k)).trans
      ((congrArg (G.mul (F a)) (hc k)).trans ((h.mul_assoc (F a) (F c) (F k)).symm.trans
        (congrArg (fun z => G.mul z (F k)) e.symm))))
  have st := product .s .t left_s left_t rfl
  Perm.all (P := fun g => ∀ k, Eq (F (g.mul k)) (G.mul (F g) (F k)))
    (fun k => (congrArg F (Perm.group.one_mul k)).trans (h.one_mul (F k)).symm)
    left_s left_t st (product .t .s left_t left_s rfl) (product .st .s st left_s rfl) g k

/-- A class function on the six permutations, from its values on transpositions and on
three-cycles. -/
def classValue (u v : FiniteRatio) (g : Perm) : FiniteRatio :=
  Perm.rec (motive := fun _ => FiniteRatio) FiniteRatio.one u u v v u g

private theorem nonneg_add {a b : FiniteRatio} (ha : FiniteRatio.Le FiniteRatio.zero a)
    (hb : FiniteRatio.Le FiniteRatio.zero b) : FiniteRatio.Le FiniteRatio.zero (a.add b) :=
  FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent
    (rationalRingLaws.add_zero FiniteRatio.zero)) (FiniteRatio.add_le_add ha hb)

open Polynomial in
/-- A linear relation between the rows of the class kernel forces `1 + 2v = 3u`. -/
private theorem singular (u v : FiniteRatio) (hu : FiniteRatio.Le FiniteRatio.zero u)
    (hv : FiniteRatio.Le FiniteRatio.zero v) (hne : Not (v.Equivalent FiniteRatio.one))
    (c : Nat → FiniteRatio)
    (nontrivial : Exists (fun i : Nat => And (Nat.lt i Nat.zero.succ.succ.succ.succ.succ.succ)
      (Not ((c i).Equivalent FiniteRatio.zero))))
    (relation : ∀ h : Perm, (FactorRank.sum rationalRing (fun i =>
      (c i).mul (classValue u v ((Perm.decode i).inv.mul h)))
        Nat.zero.succ.succ.succ.succ.succ.succ).Equivalent FiniteRatio.zero) :
    (FiniteRatio.one.add (v.add v)).Equivalent (u.add (u.add u)) :=
  let r := rationalRing
  let law := rationalRingLaws
  let d := KernelRank.rational_domain
  let n1 := Nat.zero.succ
  let n2 := n1.succ
  let n3 := n2.succ
  let n4 := n3.succ
  let n5 := n4.succ
  let vars := Variables.cons (c Nat.zero) (.cons (c n1) (.cons (c n2) (.cons (c n3)
    (.cons (c n4) (.cons (c n5) (.cons u (.cons v (.nil r))))))))
  let zero := FiniteRatio.zero
  let r0 := ((((((Expr.zero.add (e0.mul Expr.one)).add (e1.mul e6)).add (e2.mul e6)).add (e3.mul
      e7)).add (e4.mul e7)).add (e5.mul e6))
  let r1 := ((((((Expr.zero.add (e0.mul e6)).add (e1.mul Expr.one)).add (e2.mul e7)).add (e3.mul
      e6)).add (e4.mul e6)).add (e5.mul e7))
  let r2 := ((((((Expr.zero.add (e0.mul e6)).add (e1.mul e7)).add (e2.mul Expr.one)).add (e3.mul
      e6)).add (e4.mul e6)).add (e5.mul e7))
  let r3 := ((((((Expr.zero.add (e0.mul e7)).add (e1.mul e6)).add (e2.mul e6)).add (e3.mul
      Expr.one)).add (e4.mul e7)).add (e5.mul e6))
  let r4 := ((((((Expr.zero.add (e0.mul e7)).add (e1.mul e6)).add (e2.mul e6)).add (e3.mul
      e7)).add (e4.mul Expr.one)).add (e5.mul e6))
  let r5 := ((((((Expr.zero.add (e0.mul e6)).add (e1.mul e7)).add (e2.mul e7)).add (e3.mul
      e6)).add (e4.mul e6)).add (e5.mul Expr.one))
  let A := Expr.one.add (e7.add e7)
  let B := e6.add (e6.add e6)
  let even := (e0.add e3).add e4
  let odd := (e1.add e2).add e5
  let low := (r0.add r3).add r4
  let high := (r1.add r2).add r5
  let value := fun x : Expr => eval r vars x
  have z0 : r.eqv (value r0) zero := relation .id
  have z1 : r.eqv (value r1) zero := relation .s
  have z2 : r.eqv (value r2) zero := relation .t
  have z3 : r.eqv (value r3) zero := relation .st
  have z4 : r.eqv (value r4) zero := relation .ts
  have z5 : r.eqv (value r5) zero := relation .sts
  have add_zero : ∀ {x y : FiniteRatio}, r.eqv x zero → r.eqv y zero →
      r.eqv (r.add x y) zero := fun hx hy =>
    law.trans (law.add_congr hx hy) (law.add_zero zero)
  have mul_zero : ∀ (a : FiniteRatio) {x : FiniteRatio}, r.eqv x zero → r.eqv (r.mul a x) zero :=
    fun a _ hx => law.trans (law.mul_congr (law.refl a) hx) (law.mul_zero a)
  have sub_zero : ∀ {x y : FiniteRatio}, r.eqv x zero → r.eqv y zero →
      r.eqv (r.sub x y) zero := fun hx hy =>
    law.trans (law.sub_congr hx hy) (law.add_neg zero)
  have low_zero : r.eqv (value low) zero := add_zero (add_zero z0 z3) z4
  have high_zero : r.eqv (value high) zero := add_zero (add_zero z1 z2) z5
  have even_product : r.eqv (r.mul (value ((A.sub B).mul (A.add B))) (value even)) zero :=
    law.trans (Polynomial.prove r law vars (((A.sub B).mul (A.add B)).mul even)
      ((A.mul low).sub (B.mul high)) rfl)
      (sub_zero (mul_zero (value A) low_zero) (mul_zero (value B) high_zero))
  have odd_product : r.eqv (r.mul (value ((A.sub B).mul (A.add B))) (value odd)) zero :=
    law.trans (Polynomial.prove r law vars (((A.sub B).mul (A.add B)).mul odd)
      ((A.mul high).sub (B.mul low)) rfl)
      (sub_zero (mul_zero (value A) high_zero) (mul_zero (value B) low_zero))
  have difference_zero : ∀ x y : FiniteRatio, r.eqv (r.sub x y) zero → r.eqv x y := fun x y e =>
    law.trans (Polynomial.prove r law (.cons x (.cons y (.nil r))) e0 ((e0.sub e1).add e1) rfl)
      (law.trans (law.add_congr e (law.refl y)) (law.zero_add y))
  have gap : Not (r.eqv (r.sub r.one v) zero) := fun e =>
    hne (law.symm (difference_zero r.one v e))
  have factor : r.eqv (value ((A.sub B).mul (A.add B))) zero :=
    (d.decide_zero (value ((A.sub B).mul (A.add B)))).elim (fun e => e) (fun ne =>
      have even_zero := (d.no_zero_divisors _ _ even_product).elim (fun e => False.elim (ne e))
        (fun e => e)
      have odd_zero := (d.no_zero_divisors _ _ odd_product).elim (fun e => False.elim (ne e))
        (fun e => e)
      have cancel : ∀ a : FiniteRatio, r.eqv (r.mul a (r.sub r.one v)) zero → r.eqv a zero :=
        fun a e => (d.no_zero_divisors a _ e).elim (fun e => e) (fun e => False.elim (gap e))
      have from_even : ∀ x : FiniteRatio, r.eqv x zero → r.eqv (r.sub x
          (r.add (r.mul v (value even)) (r.mul u (value odd)))) zero := fun _ hx =>
        sub_zero hx (add_zero (mul_zero v even_zero) (mul_zero u odd_zero))
      have from_odd : ∀ x : FiniteRatio, r.eqv x zero → r.eqv (r.sub x
          (r.add (r.mul v (value odd)) (r.mul u (value even)))) zero := fun _ hx =>
        sub_zero hx (add_zero (mul_zero v odd_zero) (mul_zero u even_zero))
      nontrivial.elim (fun i hi => False.elim (hi.right (KernelRank.AllBelow.get
        (P := fun i => r.eqv (c i) zero) (n := n5.succ)
        (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro True.intro
          (cancel (c Nat.zero) (law.trans (Polynomial.prove r law vars (e0.mul (Expr.one.sub e7))
            (r0.sub ((e7.mul even).add (e6.mul odd))) rfl) (from_even _ z0))))
          (cancel (c n1) (law.trans (Polynomial.prove r law vars (e1.mul (Expr.one.sub e7))
            (r1.sub ((e7.mul odd).add (e6.mul even))) rfl) (from_odd _ z1))))
          (cancel (c n2) (law.trans (Polynomial.prove r law vars (e2.mul (Expr.one.sub e7))
            (r2.sub ((e7.mul odd).add (e6.mul even))) rfl) (from_odd _ z2))))
          (cancel (c n3) (law.trans (Polynomial.prove r law vars (e3.mul (Expr.one.sub e7))
            (r3.sub ((e7.mul even).add (e6.mul odd))) rfl) (from_even _ z3))))
          (cancel (c n4) (law.trans (Polynomial.prove r law vars (e4.mul (Expr.one.sub e7))
            (r4.sub ((e7.mul even).add (e6.mul odd))) rfl) (from_even _ z4))))
          (cancel (c n5) (law.trans (Polynomial.prove r law vars (e5.mul (Expr.one.sub e7))
            (r5.sub ((e7.mul odd).add (e6.mul even))) rfl) (from_odd _ z5))))
        i hi.left))))
  have sum_ne : Not (r.eqv (value (A.add B)) zero) := fun e =>
    one_add_ne_zero (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent
        (law.add_zero FiniteRatio.zero))
      (FiniteRatio.add_le_add (nonneg_add hv hv) (nonneg_add hu (nonneg_add hu hu))))
      (law.trans (law.symm (law.add_assoc r.one (v.add v) (u.add (u.add u)))) e)
  (d.no_zero_divisors (value (A.sub B)) (value (A.add B)) factor).elim
    (difference_zero _ _) (fun e => False.elim (sum_ne e))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat in
private theorem kernel_id {u v : FiniteRatio} (hv : v.Equivalent FiniteRatio.zero)
    (hu : u.Equivalent ⟨Int.one, Nat.zero.succ.succ⟩) :
    ∀ g, (classValue u v g).Equivalent (Perm.kernel .id g) :=
  have zero : v.Equivalent ⟨Int.zero, Nat.zero.succ.succ⟩ :=
    FiniteRatio.equivalent_trans hv (FiniteRatio.equivalent_symm
      (FiniteRatio.equivalent_zero_iff_num_eq_zero.mpr rfl))
  Perm.all rfl hu hu zero zero hu

private theorem third {u v : FiniteRatio} (hv : v.Equivalent FiniteRatio.zero)
    (h : (FiniteRatio.one.add (v.add v)).Equivalent (u.add (u.add u))) :
    u.Equivalent ⟨Int.one, Nat.zero.succ.succ⟩ :=
  let law := rationalRingLaws
  let w : FiniteRatio := ⟨Int.one, Nat.zero.succ.succ⟩
  have triple : (w.add (w.add w)).Equivalent FiniteRatio.one := rfl
  have one : (u.add (u.add u)).Equivalent FiniteRatio.one :=
    law.trans (law.symm h) (law.trans (law.add_congr (law.refl FiniteRatio.one)
      (law.trans (law.add_congr hv hv) (law.add_zero FiniteRatio.zero)))
      (law.add_zero FiniteRatio.one))
  law.trans (law.symm (law.mul_one u)) (law.trans (law.mul_congr (law.refl u) (law.symm triple))
    (law.trans (Polynomial.prove rationalRing law (.cons u (.cons w (.nil rationalRing)))
      (Polynomial.e0.mul (Polynomial.e1.add (Polynomial.e1.add Polynomial.e1)))
      ((Polynomial.e0.add (Polynomial.e0.add Polynomial.e0)).mul Polynomial.e1) rfl)
      (law.trans (law.mul_congr one (law.refl w)) (law.one_mul w))))

/-- A finite heap with the comparison laws and at most six points whose kernel has rank at
most five is the group of permutations of three letters with the kernel that counts common values:
a bijection preserves the operation and the kernel. -/
theorem exists_isomorphism (C : ComparisonLaws op K) {n : Nat} (E : Enumeration X n)
    (points : Nat.le n Nat.zero.succ.succ.succ.succ.succ.succ)
    (rank : KernelRank.FactorsThrough (fun x y => (K x y).toRatio)
      Nat.zero.succ.succ.succ.succ.succ) :
    Exists (fun φ : Perm → X => And (∀ g h, Eq (φ g) (φ h) → Eq g h)
      (And (∀ x, Exists (fun g => Eq (φ g) x))
        (And (∀ g h k, Eq (φ (Perm.op g h k)) (op (φ g) (φ h) (φ k)))
          (∀ g h, (K (φ g) (φ h)).Equivalent (Perm.kernel g h))))) :=
  C.noncommutative.elim (fun _ t => t.elim (fun o t => t.elim (fun _ hab =>
  (GroupLaws.exists_braidPair (C.heap.groupAt_laws o) E points hab).elim
    (fun s t => t.elim (fun t b =>
    let law := rationalRingLaws
    let mul := fun x y => op x o y
    let G := C.heap.groupAt_laws o
    let φ := word ((Heap.mk op : Heap X Eq).groupAt o) s t
    let u := K o s
    let v := K o (mul s t)
    let k := invariantKernel C.toSignedComparisonLaws o
    have hom : ∀ g h, Eq (φ (g.mul h)) (mul (φ g) (φ h)) := word_mul G b
    have undo_s : ∀ x, Eq (mul (mul x s) s) x := fun x => (G.mul_assoc x s s).trans
      ((congrArg (mul x) b.left).trans (G.mul_one x))
    have surjective : ∀ x, Exists (fun g => Eq (φ g) x) := fun x =>
      have found : ∀ g, Eq x (φ g) → Exists (fun g => Eq (φ g) x) := fun g e =>
        Exists.intro g e.symm
      (E.mem_of_length _ (GroupLaws.six_of_square_eq G b.right.right.right b.left) points x).elim
        (found .sts) (fun m => m.elim (found .st) (fun m => m.elim (found .ts)
          (fun m => m.elim (found .s) (fun m => m.elim (found .t)
            (fun m => m.elim (found .id) False.elim)))))
    have t_value : (K o t).Equivalent u := law.symm (k.conjugate law G (x := mul s t)
      (b.right.right.left.trans (G.mul_assoc t s t)))
    have values : ∀ g, (K o (φ g)).Equivalent (classValue u v g) := Perm.all
      ((C.one_iff o o).mpr rfl) (law.refl u) t_value (law.refl v)
      (law.symm (k.conjugate law G (x := t) (G.mul_assoc t s t).symm))
      (law.trans (law.symm (k.conjugate law G (x := s) (undo_s (mul s t)).symm)) t_value)
    have pair : ∀ g h, (K (φ g) (φ h)).Equivalent (classValue u v (g.inv.mul h)) := fun g h =>
      have split : Eq (φ h) (mul (φ g) (φ (g.inv.mul h))) :=
        (congrArg φ ((Perm.group.one_mul h).symm.trans
          ((congrArg (fun z => Perm.mul z h) (Perm.group.mul_inv g).symm).trans
            (Perm.group.mul_assoc g g.inv h)))).trans (hom g (g.inv.mul h))
      law.trans (ratio_eqv_of_eq (Eq.map₂ K (G.mul_one (φ g)).symm split))
        (law.trans (k.left (φ g) o (φ (g.inv.mul h))) (values (g.inv.mul h)))
    have v_ne : Not (v.Equivalent FiniteRatio.one) := fun e =>
      b.right.right.right ((G.mul_one (mul s t)).symm.trans
        ((congrArg (mul (mul s t)) ((C.one_iff o (mul s t)).mp e)).trans
          (Eq.trans (GroupLaws.word G
            (.node (.node (.leaf s) (.leaf t)) (.node (.leaf s) (.leaf t)))
            (.node (.node (.node (.leaf s) (.leaf t)) (.leaf s)) (.leaf t)) rfl)
            ((congrArg (fun z => mul z t) b.right.right.left).trans
              ((G.mul_assoc (mul t s) t t).trans
                ((congrArg (mul (mul t s)) b.right.left).trans (G.mul_one (mul t s))))))))
    have critical : (FiniteRatio.one.add (v.add v)).Equivalent (u.add (u.add u)) :=
      rank.elim (fun f w => w.elim (fun g factor =>
        (FactorRank.exists_relation_of_factorization law KernelRank.rational_domain
          Nat.zero.succ.succ.succ.succ.succ.succ Nat.zero.succ.succ.succ.succ.succ
          (fun i => K (φ (Perm.decode i))) (fun i => f (φ (Perm.decode i))) g
          (fun i y _ => factor (φ (Perm.decode i)) y) (Nat.le_refl _)).elim (fun c hc =>
            singular u v (C.nonneg o s) (C.nonneg o (mul s t)) v_ne c hc.left (fun h =>
              law.trans (RangeRing.sum_congr rationalRing law _ _ (fun i =>
                law.mul_congr (law.refl (c i)) (law.symm (pair (Perm.decode i) h))) _)
                (hc.right (φ h))))))
    have positive : ∀ {x : FiniteRatio}, x.Equivalent FiniteRatio.zero →
        x.Equivalent (FiniteRatio.one.add (v.add v)) → False := fun hx hy =>
      one_add_ne_zero (nonneg_add (C.nonneg o (mul s t)) (C.nonneg o (mul s t)))
        (law.trans (law.symm hy) hx)
    have v_zero : v.Equivalent FiniteRatio.zero :=
      C.zero_value.elim (fun x w => w.elim (fun y e =>
        (surjective x).elim (fun g hg => (surjective y).elim (fun h hh =>
          have u_case : u.Equivalent FiniteRatio.zero → v.Equivalent FiniteRatio.zero :=
            fun hu => False.elim (positive (law.trans (law.add_congr hu (law.add_congr hu hu))
              (law.trans (law.zero_add _) (law.zero_add FiniteRatio.zero)))
                (law.symm critical))
          Perm.all (P := fun g => (classValue u v g).Equivalent FiniteRatio.zero →
              v.Equivalent FiniteRatio.zero)
            (fun e => False.elim (KernelRank.rational_domain.one_ne_zero e)) u_case u_case
            (fun e => e) (fun e => e) u_case (g.inv.mul h)
            (law.trans (law.symm (pair g h)) (law.trans
              (ratio_eqv_of_eq (Eq.map₂ K hg hh)) e))))))
    have kernel : ∀ g h, (K (φ g) (φ h)).Equivalent (Perm.kernel g h) := fun g h =>
      law.trans (pair g h) (law.trans (kernel_id v_zero (third v_zero critical) (g.inv.mul h))
        (ratio_eqv_of_eq (congrArg (fun n : Nat =>
          FiniteRatio.mk (Int.ofNat n) Nat.zero.succ.succ) (Perm.agreements_eq_fixed g h).symm)))
    have inverse : ∀ g : Perm, Eq (φ g.inv) (op o (φ g) o) := fun g =>
      G.mul_left_cancel ((hom g g.inv).symm.trans
        ((congrArg φ (Perm.group.mul_inv g)).trans (G.mul_inv (φ g)).symm))
    Exists.intro φ (And.intro
      (fun g h e => (Perm.comparison.one_iff g h).mp (law.trans (law.symm (kernel g h))
        ((C.one_iff (φ g) (φ h)).mpr e)))
      (And.intro surjective (And.intro
        (fun g h j => (hom (g.mul h.inv) j).trans
          ((congrArg (fun z => mul z (φ j)) ((hom g h.inv).trans
            (congrArg (mul (φ g)) (inverse h)))).trans
              (C.heap.tri_eq_mul_inv_mul o (φ g) (φ h) (φ j)).symm)) kernel))))))))

end Omega.FiniteHeap.Comparison

/-- The kernel of the six permutations factors through `m` rational coordinates exactly when
`5 ≤ m`: its rank is five. -/
theorem Omega.FiniteHeap.Perm.factorsThrough_iff (m : Omega.Nat) :
    Omega.Iff (Omega.KernelRank.FactorsThrough
      (fun g h => (Omega.FiniteHeap.Perm.kernel g h).toRatio) m)
      (Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ m) :=
  Omega.Iff.intro (Omega.FiniteHeap.Comparison.five_le
      Omega.FiniteHeap.Perm.comparison.toComparisonLaws Omega.FiniteHeap.Perm.enumeration m)
    Omega.FiniteHeap.Perm.factorsThrough_five.mono
