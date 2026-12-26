/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Combinatorics.FiniteHeap.Basic

/-!
Omega original.

A symmetric kernel on a noncommutative group that is invariant under both translations and
separates points has rank at least four. If the group is finite and the sum of a row of the
kernel is not zero, the rank is at least five. No positivity is needed.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteHeap

variable {X A : Type} {rel : A → A → Prop}

/-- A symmetric kernel invariant under all left and right translations of a group. -/
structure InvariantKernel (r : CommRingOps A rel) (mul : X → X → X) (K : X → X → A) : Prop where
  symm : ∀ x y, r.eqv (K x y) (K y x)
  left : ∀ g x y, r.eqv (K (mul g x) (mul g y)) (K x y)
  right : ∀ g x y, r.eqv (K (mul x g) (mul y g)) (K x y)

section

variable {r : CommRingOps A rel} (law : r.Laws)
include law

private theorem eqv_of_eq' {a b : A} (h : Eq a b) : r.eqv a b :=
  Eq.subst (motive := fun t => r.eqv a t) h (law.refl a)

private theorem sub_zero_iff {a b : A} (h : r.eqv (r.sub a b) r.zero) : r.eqv a b :=
  let vars := Polynomial.Variables.cons a (.cons b (.nil r))
  law.trans (Polynomial.prove r law vars Polynomial.e0
      ((Polynomial.e0.sub Polynomial.e1).add Polynomial.e1) rfl)
    (law.trans (law.add_congr h (law.refl b)) (law.zero_add b))

variable {G : GroupOps X Eq} (h : G.Laws)
  {K : X → X → A} (k : InvariantKernel r G.mul K)
include h k

/-- The kernel at the identity takes equal values on conjugate elements. -/
theorem InvariantKernel.conjugate {x w w' : X} (e : Eq (G.mul x w) (G.mul w' x)) :
    r.eqv (K G.one w) (K G.one w') :=
  law.trans (law.symm (k.left x G.one w))
    (law.trans (eqv_of_eq' law (Eq.map₂ K ((h.mul_one x).trans (h.one_mul x).symm) e))
      (k.right x G.one w'))

theorem InvariantKernel.diagonal (x : X) : r.eqv (K x x) (K G.one G.one) :=
  law.trans (eqv_of_eq' law (Eq.map₂ K (h.mul_one x).symm (h.mul_one x).symm))
    (k.left x G.one G.one)

end

/-- The combination of the rows of `1`, `a`, `b`, `ab - ba` and a constant row. -/
def commutatorRow (r : CommRingOps A rel) (mul : X → X → X) (one : X) (K : X → X → A) (S : A)
    (a b : X) (i : Nat) (y : X) : A :=
  Nat.rec (motive := fun _ => A) (K one y) (fun i _ =>
    Nat.rec (motive := fun _ => A) (K a y) (fun i _ =>
      Nat.rec (motive := fun _ => A) (K b y) (fun i _ =>
        Nat.rec (motive := fun _ => A) (r.sub (K (mul a b) y) (K (mul b a) y)) (fun _ _ => S)
          i) i) i) i

private def combine (r : CommRingOps A rel) (c : Nat → A) (x0 x1 x2 x3 x4 : A) : A :=
  let one := Nat.zero.succ
  r.add (r.add (r.add (r.add (r.add r.zero (r.mul (c Nat.zero) x0)) (r.mul (c one) x1))
    (r.mul (c one.succ) x2)) (r.mul (c one.succ.succ) x3)) (r.mul (c one.succ.succ.succ) x4)

section

variable {r : CommRingOps A rel} (law : r.Laws)
include law

private theorem combine_congr (c : Nat → A) {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : A}
    (h0 : r.eqv x0 y0) (h1 : r.eqv x1 y1) (h2 : r.eqv x2 y2) (h3 : r.eqv x3 y3)
    (h4 : r.eqv x4 y4) :
    r.eqv (combine r c x0 x1 x2 x3 x4) (combine r c y0 y1 y2 y3 y4) :=
  let m := fun i {x y : A} (e : r.eqv x y) => law.mul_congr (law.refl (c i)) e
  law.add_congr (law.add_congr (law.add_congr (law.add_congr (law.add_congr
    (law.refl r.zero) (m _ h0)) (m _ h1)) (m _ h2)) (m _ h3)) (m _ h4)

open Polynomial in
/-- The five rows are linearly independent when `a` and `b` do not commute. -/
theorem commutator_rows_independent (d : FactorRank.Domain r) (two : Not (r.eqv r.two r.zero))
    {G : GroupOps X Eq} (h : G.Laws)
    {K : X → X → A} (k : InvariantKernel r G.mul K)
    (separates : ∀ x y, r.eqv (K x y) (K x x) → Eq x y) (S : A)
    (hS : Not (r.eqv S r.zero)) (a b : X) (hab : Not (Eq (G.mul a b) (G.mul b a))) (c : Nat → A)
    (zero : ∀ y, r.eqv (FactorRank.sum r (fun i =>
      r.mul (c i) (commutatorRow r G.mul G.one K S a b i y))
        Nat.zero.succ.succ.succ.succ.succ) r.zero) :
    ∀ i, Nat.lt i Nat.zero.succ.succ.succ.succ.succ → r.eqv (c i) r.zero :=
  let ab := G.mul a b
  let ba := G.mul b a
  let p := K G.one G.one
  let q := K ab ba
  let u := K G.one ab
  let v := K G.one a
  let w := K G.one b
  let t := K a b
  let n1 := Nat.zero.succ
  let n2 := n1.succ
  let n3 := n2.succ
  let n4 := n3.succ
  let c0 := c Nat.zero
  let c1 := c n1
  let c2 := c n2
  let c3 := c n3
  let c4 := c n4
  let D := r.sub p q
  let row := fun y => combine r c (K G.one y) (K a y) (K b y) (r.sub (K ab y) (K ba y)) S
  have row_zero : ∀ y, r.eqv (row y) r.zero := zero
  have diag := k.diagonal law h
  have gap : Not (r.eqv D r.zero) := fun e =>
    hab (separates ab ba (law.trans (law.symm (sub_zero_iff law e)) (law.symm (diag ab))))
  have cancel : ∀ x : A, r.eqv (r.mul x D) r.zero → r.eqv x r.zero := fun x e =>
    (d.no_zero_divisors x D e).elim (fun g => g) (fun g => False.elim (gap g))
  have flip : r.eqv (K ba ab) q := k.symm ba ab
  have conj : r.eqv (K G.one ba) u := k.conjugate law h (x := a) (h.mul_assoc a b a).symm
  have right_one : ∀ g x, r.eqv (K g (G.mul x g)) (K G.one x) := fun g x =>
    law.trans (eqv_of_eq' law (congrArg (fun z => K z (G.mul x g)) (h.one_mul g).symm))
      (k.right g G.one x)
  have left_one : ∀ g x, r.eqv (K g (G.mul g x)) (K G.one x) := fun g x =>
    law.trans (eqv_of_eq' law (congrArg (fun z => K z (G.mul g x)) (h.mul_one g).symm))
      (k.left g G.one x)
  have at_ab : r.eqv (row ab) (combine r c u w v (r.sub p q) S) :=
    combine_congr law c (law.refl u) (left_one a b) (right_one b a)
      (law.sub_congr (diag ab) flip) (law.refl S)
  have at_ba : r.eqv (row ba) (combine r c u w v (r.sub q p) S) :=
    combine_congr law c conj (right_one a b) (left_one b a)
      (law.sub_congr (law.refl q) (diag ba)) (law.refl S)
  have c3_zero : r.eqv c3 r.zero :=
    let vars := Variables.cons c0 (.cons c1 (.cons c2 (.cons c3 (.cons c4 (.cons u
      (.cons v (.cons w (.cons p (.cons q (.cons S (.nil r)))))))))))
    let e8 := Expr.var n4.succ.succ.succ.succ
    let e9 := Expr.var n4.succ.succ.succ.succ.succ
    let e10 := Expr.var n4.succ.succ.succ.succ.succ.succ
    let value := fun x : Expr => ((((Expr.zero.add (e0.mul e5)).add (e1.mul e7)).add
      (e2.mul e6)).add (e3.mul x)).add (e4.mul e10)
    have product : r.eqv (r.mul r.two (r.mul c3 D)) r.zero :=
      law.trans (Polynomial.prove r law vars (Expr.two.mul (e3.mul (e8.sub e9)))
          ((value (e8.sub e9)).sub (value (e9.sub e8))) rfl)
        (law.trans (law.sub_congr
            (law.trans (law.symm at_ab) (row_zero ab)) (law.trans (law.symm at_ba) (row_zero ba)))
          (law.add_neg r.zero))
    cancel c3 ((d.no_zero_divisors r.two (r.mul c3 D) product).elim
      (fun e => False.elim (two e)) (fun e => e))
  let reduced := fun x0 x1 x2 => r.add (r.add (r.add (r.mul c0 x0) (r.mul c1 x1)) (r.mul c2 x2))
    (r.mul c4 S)
  have reduce : ∀ y x0 x1 x2, r.eqv (K G.one y) x0 → r.eqv (K a y) x1 → r.eqv (K b y) x2 →
      r.eqv (reduced x0 x1 x2) r.zero := fun y x0 x1 x2 h0 h1 h2 =>
    let z := r.sub (K ab y) (K ba y)
    let vars := Variables.cons c0 (.cons c1 (.cons c2 (.cons c4 (.cons S
      (.cons x0 (.cons x1 (.cons x2 (.nil r))))))))
    law.trans (law.trans
      (Polynomial.prove r law vars
        ((((e0.mul e5).add (e1.mul e6)).add (e2.mul e7)).add (e3.mul e4))
        (((((Expr.zero.add (e0.mul e5)).add (e1.mul e6)).add (e2.mul e7)).add .zero).add
          (e3.mul e4)) rfl)
      (law.add_congr (law.add_congr (law.add_congr (law.add_congr (law.add_congr
          (law.refl r.zero) (law.mul_congr (law.refl c0) (law.symm h0)))
          (law.mul_congr (law.refl c1) (law.symm h1)))
          (law.mul_congr (law.refl c2) (law.symm h2)))
          (law.symm (law.trans (law.mul_congr c3_zero (law.refl z)) (law.zero_mul z))))
        (law.refl (r.mul c4 S)))) (row_zero y)
  have twist : ∀ x y : X, Eq (G.mul (G.mul (G.mul x y) (G.inv x)) x) (G.mul x y) := fun x y =>
    (h.mul_assoc (G.mul x y) (G.inv x) x).trans
      ((congrArg (G.mul (G.mul x y)) (h.inv_mul x)).trans (h.mul_one (G.mul x y)))
  have twist_conj : ∀ x y : X, r.eqv (K G.one (G.mul (G.mul x y) (G.inv x)))
      (K G.one y) := fun x y =>
    law.symm (k.conjugate law h (x := x) (twist x y).symm)
  have twist_mul : ∀ x y : X, r.eqv (K y (G.mul (G.mul x y) (G.inv x)))
      (K (G.mul y x) (G.mul x y)) :=
    fun x y => law.trans (law.symm (k.right x y (G.mul (G.mul x y) (G.inv x))))
      (eqv_of_eq' law (congrArg (K (G.mul y x)) (twist x y)))
  have twist_self : ∀ x y : X, r.eqv (K x (G.mul (G.mul x y) (G.inv x))) (K x y) := fun x y =>
    law.trans (eqv_of_eq' law (Eq.map₂ K (h.mul_one x).symm (h.mul_assoc x y (G.inv x))))
      (law.trans (k.left x G.one (G.mul y (G.inv x)))
        (law.trans (law.symm (k.right x G.one (G.mul y (G.inv x))))
          (eqv_of_eq' law (Eq.map₂ K (h.one_mul x) ((h.mul_assoc y (G.inv x) x).trans
            ((congrArg (G.mul y) (h.inv_mul x)).trans (h.mul_one y)))))))
  let vars := Variables.cons c0 (.cons c1 (.cons c2 (.cons p (.cons q (.cons (r.mul c4 S)
    (.cons v (.cons t (.nil r))))))))
  have c1_zero : r.eqv c1 r.zero := cancel c1 (law.trans
    (Polynomial.prove r law vars (e1.mul (e3.sub e4))
      (((((e0.mul e6).add (e1.mul e3)).add (e2.mul e7)).add e5).sub
        ((((e0.mul e6).add (e1.mul e4)).add (e2.mul e7)).add e5)) rfl)
    (law.trans (law.sub_congr
        (reduce a v p t (law.refl v) (diag a) (k.symm b a))
        (reduce (G.mul (G.mul b a) (G.inv b)) v q t (twist_conj b a) (twist_mul b a)
          (law.trans (twist_self b a) (k.symm b a))))
      (law.add_neg r.zero)))
  let vars' := Variables.cons c0 (.cons c1 (.cons c2 (.cons p (.cons q (.cons (r.mul c4 S)
    (.cons w (.cons t (.nil r))))))))
  have c2_zero : r.eqv c2 r.zero := cancel c2 (law.trans
    (Polynomial.prove r law vars' (e2.mul (e3.sub e4))
      (((((e0.mul e6).add (e1.mul e7)).add (e2.mul e3)).add e5).sub
        ((((e0.mul e6).add (e1.mul e7)).add (e2.mul e4)).add e5)) rfl)
    (law.trans (law.sub_congr
        (reduce b w t p (law.refl w) (law.refl t) (diag b))
        (reduce (G.mul (G.mul a b) (G.inv a)) w t q (twist_conj a b) (twist_self a b)
          (law.trans (twist_mul a b) flip)))
      (law.add_neg r.zero)))
  let T := r.mul c4 S
  have two_terms : ∀ y, r.eqv (r.add (r.mul c0 (K G.one y)) T) r.zero := fun y =>
    law.trans (law.symm (law.add_congr (law.trans (law.add_congr (law.trans (law.add_congr
        (law.refl (r.mul c0 (K G.one y)))
        (law.trans (law.mul_congr c1_zero (law.refl (K a y))) (law.zero_mul (K a y))))
        (law.add_zero (r.mul c0 (K G.one y))))
        (law.trans (law.mul_congr c2_zero (law.refl (K b y))) (law.zero_mul (K b y))))
        (law.add_zero (r.mul c0 (K G.one y)))) (law.refl T)))
      (reduce y _ _ _ (law.refl _) (law.refl _) (law.refl _))
  have a_ne : Not (Eq G.one a) := fun e => hab
    (Eq.subst (motive := fun z => Eq (G.mul z b) (G.mul b z)) e
      ((h.one_mul b).trans (h.mul_one b).symm))
  have gap_a : Not (r.eqv (r.sub p v) r.zero) := fun e =>
    a_ne (separates G.one a (law.symm (sub_zero_iff law e)))
  have c0_zero : r.eqv c0 r.zero := (d.no_zero_divisors c0 (r.sub p v) (law.trans
    (Polynomial.prove r law (.cons c0 (.cons p (.cons v (.cons T (.nil r)))))
      (e0.mul (e1.sub e2)) (((e0.mul e1).add e3).sub ((e0.mul e2).add e3)) rfl)
    (law.trans (law.sub_congr (two_terms G.one) (two_terms a)) (law.add_neg r.zero)))).elim
      (fun e => e) (fun e => False.elim (gap_a e))
  have c4_zero : r.eqv c4 r.zero := (d.no_zero_divisors c4 S (law.trans (law.symm
    (law.trans (law.add_congr (law.trans (law.mul_congr c0_zero (law.refl p)) (law.zero_mul p))
      (law.refl T)) (law.zero_add T))) (two_terms G.one))).elim
        (fun e => e) (fun e => False.elim (hS e))
  KernelRank.AllBelow.get (And.intro (And.intro (And.intro (And.intro (And.intro
    True.intro c0_zero) c1_zero) c2_zero) c3_zero) c4_zero)

/-- A noncommutative invariant kernel and a nonzero constant that factor through the same `m`
coordinates satisfy `5 ≤ m`. -/
theorem five_le_of_constant (d : FactorRank.Domain r) (two : Not (r.eqv r.two r.zero))
    {G : GroupOps X Eq} (h : G.Laws)
    {K : X → X → A} (k : InvariantKernel r G.mul K)
    (separates : ∀ x y, r.eqv (K x y) (K x x) → Eq x y) (S : A)
    (hS : Not (r.eqv S r.zero)) (a b : X) (hab : Not (Eq (G.mul a b) (G.mul b a)))
    (m : Nat) (f g : X → Nat → A) (e : Nat → A)
    (factor : ∀ x y, r.eqv (K x y) (FactorRank.sum r (fun i => r.mul (f x i) (g y i)) m))
    (constant : ∀ y, r.eqv S (FactorRank.sum r (fun i => r.mul (e i) (g y i)) m)) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ m :=
  let five := Nat.zero.succ.succ.succ.succ.succ
  let ab := G.mul a b
  let ba := G.mul b a
  let rows := fun (i j : Nat) => Nat.rec (motive := fun _ => A) (f G.one j) (fun i _ =>
    Nat.rec (motive := fun _ => A) (f a j) (fun i _ =>
      Nat.rec (motive := fun _ => A) (f b j) (fun i _ =>
        Nat.rec (motive := fun _ => A) (r.sub (f ab j) (f ba j)) (fun _ _ => e j) i) i) i) i
  (Arithmetic.le_or_lt five m).elim (fun h => h) (fun small =>
    (FactorRank.exists_relation_of_factorization law d five m
      (commutatorRow r G.mul G.one K S a b) rows g
      (fun i y hi => KernelRank.AllBelow.get (n := five)
        (P := fun i => r.eqv (commutatorRow r G.mul G.one K S a b i y)
          (FactorRank.sum r (fun j => r.mul (rows i j) (g y j)) m))
        (And.intro (And.intro (And.intro (And.intro (And.intro True.intro
          (factor G.one y)) (factor a y)) (factor b y))
          (law.trans (law.sub_congr (factor ab y) (factor ba y))
            (law.symm (law.trans (RangeRing.sum_congr r law
              (fun j => r.mul (r.sub (f ab j) (f ba j)) (g y j))
              (fun j => r.sub (r.mul (f ab j) (g y j)) (r.mul (f ba j) (g y j)))
              (fun j => Polynomial.prove r law (.cons (f ab j) (.cons (f ba j)
                  (.cons (g y j) (.nil r))))
                ((Polynomial.e0.sub Polynomial.e1).mul Polynomial.e2)
                ((Polynomial.e0.mul Polynomial.e2).sub (Polynomial.e1.mul Polynomial.e2)) rfl) m)
              (RangeRing.sum_sub r law (fun j => r.mul (f ab j) (g y j))
                (fun j => r.mul (f ba j) (g y j)) m)))))
          (constant y)) i hi) small).elim (fun c hc =>
      hc.left.elim (fun i hi => False.elim (hi.right
        (commutator_rows_independent law d two h k separates S hS a b hab c hc.right i
          hi.left)))))

/-- The sum of the kernel over all points does not depend on the other argument. -/
theorem InvariantKernel.row_sum {G : GroupOps X Eq}
    (h : G.Laws) {K : X → X → A} (k : InvariantKernel r G.mul K) {n : Nat}
    (E : Enumeration X n) (y : X) :
    r.eqv (FactorRank.sum r (fun i => K (E.point i) y) n)
      (FactorRank.sum r (fun i => K (E.point i) G.one) n) :=
  have undo : ∀ u v x : X, Eq (G.mul v u) G.one → Eq (G.mul (G.mul x v) u) x := fun u v x e =>
    (h.mul_assoc x v u).trans ((congrArg (G.mul x) e).trans (h.mul_one x))
  law.trans (law.symm (sum_bijection law E (fun x => K x y) (fun x => G.mul x y)
      (fun x => G.mul x (G.inv y)) (fun x => undo y (G.inv y) x (h.inv_mul y))
      (fun x => undo (G.inv y) y x (h.mul_inv y))))
    (RangeRing.sum_congr r law _ _ (fun i =>
      law.trans (eqv_of_eq' law (congrArg (K (G.mul (E.point i) y)) (h.one_mul y).symm))
        (k.right y (E.point i) G.one)) n)

/-- An invariant separating kernel on a finite noncommutative group whose row sum is not zero
has rank at least five. -/
theorem five_le_rank (d : FactorRank.Domain r) (two : Not (r.eqv r.two r.zero))
    {G : GroupOps X Eq} (h : G.Laws)
    {K : X → X → A} (k : InvariantKernel r G.mul K)
    (separates : ∀ x y, r.eqv (K x y) (K x x) → Eq x y) {n : Nat} (E : Enumeration X n)
    (total : Not (r.eqv (FactorRank.sum r (fun i => K (E.point i) G.one) n) r.zero))
    (a b : X) (hab : Not (Eq (G.mul a b) (G.mul b a))) (m : Nat) (f g : X → Nat → A)
    (factor : ∀ x y, r.eqv (K x y) (FactorRank.sum r (fun i => r.mul (f x i) (g y i)) m)) :
    Nat.le Nat.zero.succ.succ.succ.succ.succ m :=
  five_le_of_constant law d two h k separates _ total a b hab m f g
    (fun j => FactorRank.sum r (fun i => f (E.point i) j) n) factor
    (fun y => law.trans (law.symm (k.row_sum law h E y))
      (law.trans (RangeRing.sum_congr r law _
          (fun i => FactorRank.sum r (fun j => r.mul (f (E.point i) j) (g y j)) m)
          (fun i => factor (E.point i) y) n)
        (law.trans (Matrix.CubicTrace.sum_swap r law
            (fun i j => r.mul (f (E.point i) j) (g y j)) n m)
          (RangeRing.sum_congr r law _ _ (fun j =>
            RangeRing.sum_mul_right r law (fun i => f (E.point i) j) (g y j) n) m))))

/-- An invariant separating kernel on any noncommutative group, finite or not, has rank at least
four. -/
theorem four_le_rank (d : FactorRank.Domain r) (two : Not (r.eqv r.two r.zero))
    {G : GroupOps X Eq} (h : G.Laws)
    {K : X → X → A} (k : InvariantKernel r G.mul K)
    (separates : ∀ x y, r.eqv (K x y) (K x x) → Eq x y)
    (a b : X) (hab : Not (Eq (G.mul a b) (G.mul b a))) (m : Nat) (f g : X → Nat → A)
    (factor : ∀ x y, r.eqv (K x y) (FactorRank.sum r (fun i => r.mul (f x i) (g y i)) m)) :
    Nat.le Nat.zero.succ.succ.succ.succ m :=
  let pick := fun (i : Nat) (inside outside : A) =>
    Bool.rec (motive := fun _ => A) outside inside (KernelRank.below i m)
  have inside : ∀ i x y, Nat.lt i m → r.eqv (pick i x y) x := fun i x y hi =>
    eqv_of_eq' law (congrArg (Bool.rec (motive := fun _ => A) y x)
      (KernelRank.below_of_lt i m hi))
  have outside : ∀ x y, r.eqv (pick m x y) y := fun x y =>
    eqv_of_eq' law (congrArg (Bool.rec (motive := fun _ => A) y x)
      (KernelRank.below_of_le m m (Nat.le_refl m)))
  Nat.le_of_succ_le_succ (five_le_of_constant law d two h k separates r.one d.one_ne_zero a b hab
    m.succ (fun x i => pick i (f x i) r.zero) (fun y i => pick i (g y i) r.one)
    (fun i => pick i r.zero r.one)
    (fun x y => law.symm (law.trans (law.add_congr
        (FactorRank.sum_congr_lt law _ (fun i => r.mul (f x i) (g y i)) m
          (fun i hi => law.mul_congr (inside i (f x i) r.zero hi) (inside i (g y i) r.one hi)))
        (law.trans (law.mul_congr (outside (f x m) r.zero) (law.refl (pick m (g y m) r.one)))
          (law.zero_mul (pick m (g y m) r.one))))
      (law.trans (law.add_zero _) (law.symm (factor x y)))))
    (fun y => law.symm (law.trans (law.add_congr
        (FactorRank.sum_eq_zero law _ m
          (fun i hi => law.trans (law.mul_congr (inside i r.zero r.one hi)
            (law.refl (pick i (g y i) r.one))) (law.zero_mul (pick i (g y i) r.one))))
        (law.trans (law.mul_congr (outside r.zero r.one) (outside (g y m) r.one))
          (law.one_mul r.one))) (law.zero_add r.one))))

end

end Omega.FiniteHeap
