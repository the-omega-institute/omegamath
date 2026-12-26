/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.BigOperators.RangeBilinear
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

Linear dependence over a commutative ring without zero divisors, and the resulting lower bound
on the number of coordinates through which an invertible matrix factors.
-/

noncomputable section

@[expose] public section

namespace Omega.FactorRank

open Arithmetic (natEq natEq_cases)

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The finite sum `∑ i < n, f i`. -/
abbrev sum (f : Nat → A) (n : Nat) : A := sumRange r.zero r.add f n

/-- Zero can be recognized, there are no zero divisors, and one is not zero. -/
structure Domain : Prop where
  decide_zero : ∀ a : A, Or (r.eqv a r.zero) (Not (r.eqv a r.zero))
  no_zero_divisors : ∀ a b : A, r.eqv (r.mul a b) r.zero → Or (r.eqv a r.zero) (r.eqv b r.zero)
  one_ne_zero : Not (r.eqv r.one r.zero)

/-- The sequence `c` with its value at `n` replaced by `x`. -/
def extend (c : Nat → A) (x : A) (n : Nat) : Nat → A :=
  fun i => Bool.rec (motive := fun _ => A) (c i) x (natEq i n)

theorem extend_same (c : Nat → A) (x : A) (n : Nat) : Eq (extend c x n n) x :=
  natEq_cases n n (fun b => Eq (Bool.rec (motive := fun _ => A) (c n) x b) x)
    (fun _ => rfl) (fun h => False.elim (h rfl))

theorem extend_other (c : Nat → A) (x : A) (n i : Nat) (h : Not (Eq i n)) :
    Eq (extend c x n i) (c i) :=
  natEq_cases i n (fun b => Eq (Bool.rec (motive := fun _ => A) (c i) x b) (c i))
    (fun e => False.elim (h e)) (fun _ => rfl)

/-- Enumeration of the indices different from `p`. -/
def skip (p : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) Nat.succ
    (fun _ ih j => Nat.rec (motive := fun _ => Nat) Nat.zero (fun j _ => (ih j).succ) j) p

private theorem skip_surjective (p : Nat) : ∀ m j : Nat, Nat.le j m → Nat.le p m →
    Not (Eq j p) → Exists (fun i : Nat => And (Nat.lt i m) (Eq (skip p i) j)) :=
  Nat.rec (motive := fun p => ∀ m j : Nat, Nat.le j m → Nat.le p m →
      Not (Eq j p) → Exists (fun i : Nat => And (Nat.lt i m) (Eq (skip p i) j)))
    (fun m j => Nat.rec (motive := fun j => Nat.le j m → Nat.le Nat.zero m →
        Not (Eq j Nat.zero) → Exists (fun i : Nat => And (Nat.lt i m) (Eq (skip Nat.zero i) j)))
      (fun _ _ h => False.elim (h rfl))
      (fun j _ h _ _ => Exists.intro j (And.intro h rfl)) j)
    (fun p ih m => Nat.rec (motive := fun m => ∀ j : Nat, Nat.le j m → Nat.le p.succ m →
        Not (Eq j p.succ) → Exists (fun i : Nat => And (Nat.lt i m) (Eq (skip p.succ i) j)))
      (fun _ _ h _ => False.elim (Nat.not_succ_le_zero p h))
      (fun m _ j => Nat.rec (motive := fun j => Nat.le j m.succ → Nat.le p.succ m.succ →
          Not (Eq j p.succ) →
            Exists (fun i : Nat => And (Nat.lt i m.succ) (Eq (skip p.succ i) j)))
        (fun _ _ _ => Exists.intro Nat.zero
          (And.intro (Nat.succ_le_succ (Nat.zero_le m)) rfl))
        (fun j _ hj hp h =>
          (ih m j (Nat.le_of_succ_le_succ hj) (Nat.le_of_succ_le_succ hp)
            (fun e => h (congrArg Nat.succ e))).elim (fun i hi => Exists.intro i.succ
              (And.intro (Nat.succ_le_succ hi.left) (congrArg Nat.succ hi.right)))) j) m) p

variable {r} (law : r.Laws)
include law

/-- Congruence of sums whose terms agree below the bound. -/
theorem sum_congr_lt (f g : Nat → A) (n : Nat) (h : ∀ i, Nat.lt i n → r.eqv (f i) (g i)) :
    r.eqv (sum r f n) (sum r g n) :=
  (Nat.rec (motive := fun n => (∀ i, Nat.lt i n → r.eqv (f i) (g i)) →
      r.eqv (sum r f n) (sum r g n))
    (fun _ => law.refl r.zero)
    (fun n ih h => law.add_congr (ih (fun i hi => h i (Nat.le.step hi)))
      (h n (Nat.le_refl n.succ))) n) h

/-- A sum whose terms vanish below the bound is zero. -/
theorem sum_eq_zero (f : Nat → A) (n : Nat) (h : ∀ i, Nat.lt i n → r.eqv (f i) r.zero) :
    r.eqv (sum r f n) r.zero :=
  law.trans (sum_congr_lt law f (fun _ => r.zero) n h) (RangeBilinear.sum_zero r law n)

/-- Interchange of two finite sums. -/
theorem sum_comm (F : Nat → Nat → A) (n m : Nat) :
    r.eqv (sum r (fun i => sum r (F i) m) n) (sum r (fun k => sum r (fun i => F i k) n) m) :=
  Nat.rec (motive := fun n => r.eqv (sum r (fun i => sum r (F i) m) n)
      (sum r (fun k => sum r (fun i => F i k) n) m))
    (law.symm (RangeBilinear.sum_zero r law m))
    (fun n ih => law.trans (law.add_congr ih (law.refl (sum r (F n) m)))
      (law.symm (RangeRing.sum_add r law (fun k => sum r (fun i => F i k) n) (F n) m))) n

/-- A sum with only one nonzero term equals that term. -/
theorem sum_single (f : Nat → A) (k : Nat) (n : Nat) (hk : Nat.lt k n)
    (h : ∀ i, Nat.lt i n → Not (Eq i k) → r.eqv (f i) r.zero) : r.eqv (sum r f n) (f k) :=
  (Nat.rec (motive := fun n => Nat.lt k n →
      (∀ i, Nat.lt i n → Not (Eq i k) → r.eqv (f i) r.zero) → r.eqv (sum r f n) (f k))
    (fun hk _ => False.elim (Nat.not_succ_le_zero k hk))
    (fun n ih hk h => natEq_cases n k (fun _ => r.eqv (sum r f n.succ) (f k))
      (fun e => law.trans (law.add_congr
          (sum_eq_zero law f n (fun i hi => h i (Nat.le.step hi)
            (fun g => Arithmetic.ne_of_lt hi (g.trans e.symm)))) (law.refl (f n)))
        (law.trans (law.zero_add (f n))
          (Eq.subst (motive := fun t => r.eqv (f n) (f t)) e (law.refl (f n)))))
      (fun hne => law.trans (law.add_congr
          (ih (Arithmetic.lt_of_le_of_ne (Nat.le_of_succ_le_succ hk) (fun e => hne e.symm))
            (fun i hi => h i (Nat.le.step hi)))
          (h n (Nat.le_refl n.succ) hne)) (law.add_zero (f k)))) n) hk h

private theorem sum_extend (c f : Nat → A) (x : A) (n : Nat) :
    r.eqv (sum r (fun i => r.mul (extend c x n i) (f i)) n.succ)
      (r.add (sum r (fun i => r.mul (c i) (f i)) n) (r.mul x (f n))) :=
  law.add_congr
    (sum_congr_lt law _ _ n (fun i hi => Eq.subst
      (motive := fun t => r.eqv (r.mul t (f i)) (r.mul (c i) (f i)))
      (extend_other c x n i (Arithmetic.ne_of_lt hi)).symm (law.refl (r.mul (c i) (f i)))))
    (Eq.subst (motive := fun t => r.eqv (r.mul t (f n)) (r.mul x (f n)))
      (extend_same c x n).symm (law.refl (r.mul x (f n))))

private theorem eliminate (c f g : Nat → A) (a b : A) (n : Nat) :
    r.eqv
      (r.add (sum r (fun i => r.mul (r.mul a (c i)) (f i)) n)
        (r.mul (r.neg (sum r (fun i => r.mul (c i) (g i)) n)) b))
      (sum r (fun i => r.mul (c i) (r.sub (r.mul a (f i)) (r.mul (g i) b))) n) :=
  let left := sum r (fun i => r.mul (r.mul a (c i)) (f i)) n
  let s := sum r (fun i => r.mul (c i) (g i)) n
  let vars := Polynomial.Variables.nil r
  law.symm (law.trans
    (RangeRing.sum_congr r law _
      (fun i => r.sub (r.mul (r.mul a (c i)) (f i)) (r.mul (r.mul (c i) (g i)) b))
      (fun i => Polynomial.prove r law (.cons a (.cons b (.cons (c i) (.cons (f i)
          (.cons (g i) vars)))))
        (Polynomial.e2.mul ((Polynomial.e0.mul Polynomial.e3).sub
          (Polynomial.e4.mul Polynomial.e1)))
        (((Polynomial.e0.mul Polynomial.e2).mul Polynomial.e3).sub
          ((Polynomial.e2.mul Polynomial.e4).mul Polynomial.e1)) rfl) n)
    (law.trans (RangeRing.sum_sub r law (fun i => r.mul (r.mul a (c i)) (f i))
        (fun i => r.mul (r.mul (c i) (g i)) b) n)
      (law.trans (law.sub_congr (law.refl left)
          (RangeRing.sum_mul_right r law (fun i => r.mul (c i) (g i)) b n))
        (Polynomial.prove r law (.cons left (.cons s (.cons b vars)))
          (Polynomial.e0.sub (Polynomial.e1.mul Polynomial.e2))
          (Polynomial.e0.add (Polynomial.e1.neg.mul Polynomial.e2)) rfl))))

omit law in
private theorem find_nonzero (d : Domain r) (f : Nat → A) (m : Nat) :
    Or (∀ j, Nat.lt j m → r.eqv (f j) r.zero)
      (Exists (fun p : Nat => And (Nat.lt p m) (Not (r.eqv (f p) r.zero)))) :=
  Nat.rec (motive := fun m => Or (∀ j, Nat.lt j m → r.eqv (f j) r.zero)
      (Exists (fun p : Nat => And (Nat.lt p m) (Not (r.eqv (f p) r.zero)))))
    (Or.inl (fun j h => False.elim (Nat.not_succ_le_zero j h)))
    (fun m ih => ih.elim
      (fun all => (d.decide_zero (f m)).elim
        (fun h => Or.inl (fun j hj => natEq_cases j m (fun _ => r.eqv (f j) r.zero)
          (fun e => Eq.subst (motive := fun t => r.eqv (f t) r.zero) e.symm h)
          (fun hne => all j (Arithmetic.lt_of_le_of_ne (Nat.le_of_succ_le_succ hj) hne))))
        (fun h => Or.inr (Exists.intro m (And.intro (Nat.le_refl m.succ) h))))
      (fun h => Or.inr (h.elim (fun p e =>
        Exists.intro p (And.intro (Nat.le.step e.left) e.right))))) m

/-- More than `m` vectors with `m` coordinates satisfy a nontrivial linear relation. -/
theorem exists_relation (d : Domain r) (m : Nat) : ∀ n : Nat, Nat.lt m n →
    ∀ v : Nat → Nat → A, Exists (fun c : Nat → A =>
      And (Exists (fun i : Nat => And (Nat.lt i n) (Not (r.eqv (c i) r.zero))))
        (∀ j, Nat.lt j m → r.eqv (sum r (fun i => r.mul (c i) (v i j)) n) r.zero)) :=
  Nat.rec (motive := fun m => ∀ n : Nat, Nat.lt m n →
      ∀ v : Nat → Nat → A, Exists (fun c : Nat → A =>
        And (Exists (fun i : Nat => And (Nat.lt i n) (Not (r.eqv (c i) r.zero))))
          (∀ j, Nat.lt j m → r.eqv (sum r (fun i => r.mul (c i) (v i j)) n) r.zero)))
    (fun _ hn _ => Exists.intro (fun _ => r.one) (And.intro
      (Exists.intro Nat.zero (And.intro hn d.one_ne_zero))
      (fun j hj => False.elim (Nat.not_succ_le_zero j hj))))
    (fun m ih n => Nat.rec (motive := fun n => Nat.lt m.succ n →
        ∀ v : Nat → Nat → A, Exists (fun c : Nat → A =>
          And (Exists (fun i : Nat => And (Nat.lt i n) (Not (r.eqv (c i) r.zero))))
            (∀ j, Nat.lt j m.succ →
              r.eqv (sum r (fun i => r.mul (c i) (v i j)) n) r.zero)))
      (fun h _ => False.elim (Nat.not_succ_le_zero m.succ h))
      (fun L _ hn v => (find_nonzero d (v L) m.succ).elim
        (fun all => Exists.intro (extend (fun _ => r.zero) r.one L) (And.intro
          (Exists.intro L (And.intro (Nat.le_refl L.succ)
            (Eq.subst (motive := fun t => Not (r.eqv t r.zero))
              (extend_same (fun _ => r.zero) r.one L).symm d.one_ne_zero)))
          (fun j hj => law.trans
            (sum_extend law (fun _ => r.zero) (fun i => v i j) r.one L)
            (law.trans (law.add_congr
              (sum_eq_zero law _ L (fun i _ => law.zero_mul (v i j)))
              (law.trans (law.one_mul (v L j)) (all j hj))) (law.add_zero r.zero)))))
        (fun pivot => pivot.elim (fun p hp =>
          let a := v L p
          let column := fun (i j : Nat) => r.sub (r.mul a (v i j)) (r.mul (v i p) (v L j))
          (ih L (Nat.le_of_succ_le_succ hn) (fun i j => column i (skip p j))).elim (fun c hc =>
            let s := sum r (fun i => r.mul (c i) (v i p)) L
            let e := extend (fun i => r.mul a (c i)) (r.neg s) L
            have reduce : ∀ j, r.eqv (sum r (fun i => r.mul (e i) (v i j)) L.succ)
                (sum r (fun i => r.mul (c i) (column i j)) L) := fun j =>
              law.trans (sum_extend law (fun i => r.mul a (c i)) (fun i => v i j) (r.neg s) L)
                (eliminate law c (fun i => v i j) (fun i => v i p) a (v L j) L)
            Exists.intro e (And.intro
              (hc.left.elim (fun i hi => Exists.intro i (And.intro (Nat.le.step hi.left)
                (Eq.subst (motive := fun t => Not (r.eqv t r.zero))
                  (extend_other (fun i => r.mul a (c i)) (r.neg s) L i
                    (Arithmetic.ne_of_lt hi.left)).symm
                  (fun z => (d.no_zero_divisors a (c i) z).elim hp.right hi.right)))))
              (fun j hj => law.trans (reduce j)
                (natEq_cases j p (fun _ => r.eqv (sum r (fun i =>
                    r.mul (c i) (column i j)) L) r.zero)
                  (fun h => Eq.subst (motive := fun t => r.eqv (sum r (fun i =>
                      r.mul (c i) (column i t)) L) r.zero) h.symm
                    (sum_eq_zero law _ L (fun i _ => Polynomial.prove r law
                      (.cons a (.cons (c i) (.cons (v i p) (Polynomial.Variables.nil r))))
                      (Polynomial.e1.mul ((Polynomial.e0.mul Polynomial.e2).sub
                        (Polynomial.e2.mul Polynomial.e0))) .zero rfl)))
                  (fun h => (skip_surjective p m j (Nat.le_of_succ_le_succ hj)
                      (Nat.le_of_succ_le_succ hp.left) h).elim (fun k hk =>
                    Eq.subst (motive := fun t => r.eqv (sum r (fun i =>
                      r.mul (c i) (column i t)) L) r.zero) hk.right
                        (hc.right k hk.left)))))))))) n) m

/-- More than `m` functions that factor through `m` coordinates satisfy a nontrivial linear
relation. -/
theorem exists_relation_of_factorization (d : Domain r) {Y : Type} (n m : Nat)
    (G : Nat → Y → A) (f : Nat → Nat → A) (g : Y → Nat → A)
    (factor : ∀ i y, Nat.lt i n → r.eqv (G i y) (sum r (fun k => r.mul (f i k) (g y k)) m))
    (h : Nat.lt m n) : Exists (fun c : Nat → A =>
      And (Exists (fun i : Nat => And (Nat.lt i n) (Not (r.eqv (c i) r.zero))))
        (∀ y, r.eqv (sum r (fun i => r.mul (c i) (G i y)) n) r.zero)) :=
  (exists_relation law d m n h f).elim (fun c hc => Exists.intro c (And.intro hc.left
    (fun y => law.trans (sum_congr_lt law _
          (fun i => sum r (fun k => r.mul (r.mul (c i) (f i k)) (g y k)) m) n
          (fun i hi => law.trans (law.mul_congr (law.refl (c i)) (factor i y hi))
            (law.trans (law.symm (RangeBilinear.sum_mul_left r law (c i)
                (fun k => r.mul (f i k) (g y k)) m))
              (RangeRing.sum_congr r law _ _
                (fun k => law.symm (law.mul_assoc (c i) (f i k) (g y k))) m))))
        (law.trans (sum_comm law (fun i k => r.mul (r.mul (c i) (f i k)) (g y k)) n m)
          (sum_eq_zero law _ m (fun k hk =>
            law.trans (RangeRing.sum_mul_right r law (fun i => r.mul (c i) (f i k)) (g y k) n)
              (law.trans (law.mul_congr (hc.right k hk) (law.refl (g y k)))
                (law.zero_mul (g y k)))))))))

/-- If an `n × n` matrix `G` has a right inverse up to a nonzero scalar and factors through `m`
coordinates, then `n ≤ m`. -/
theorem le_of_factorization (d : Domain r) (n m : Nat) (f g G H : Nat → Nat → A) (δ : A)
    (hδ : Not (r.eqv δ r.zero))
    (diagonal : ∀ k, Nat.lt k n → r.eqv (sum r (fun j => r.mul (G k j) (H j k)) n) δ)
    (offDiagonal : ∀ i k, Nat.lt i n → Nat.lt k n → Not (Eq i k) →
      r.eqv (sum r (fun j => r.mul (G i j) (H j k)) n) r.zero)
    (factor : ∀ i j, Nat.lt i n → Nat.lt j n →
      r.eqv (G i j) (sum r (fun k => r.mul (f i k) (g j k)) m)) : Nat.le n m :=
  (Arithmetic.le_or_lt n m).elim (fun h => h) (fun h =>
    (exists_relation law d m n h f).elim (fun c hc => hc.left.elim (fun p hp =>
      have kills : ∀ j, Nat.lt j n → r.eqv (sum r (fun i => r.mul (c i) (G i j)) n) r.zero :=
        fun j hj =>
          law.trans (sum_congr_lt law _
              (fun i => sum r (fun k => r.mul (r.mul (c i) (f i k)) (g j k)) m) n
              (fun i hi => law.trans (law.mul_congr (law.refl (c i)) (factor i j hi hj))
                (law.trans (law.symm (RangeBilinear.sum_mul_left r law (c i)
                    (fun k => r.mul (f i k) (g j k)) m))
                  (RangeRing.sum_congr r law _ _
                    (fun k => law.symm (law.mul_assoc (c i) (f i k) (g j k))) m))))
            (law.trans (sum_comm law (fun i k => r.mul (r.mul (c i) (f i k)) (g j k)) n m)
              (sum_eq_zero law _ m (fun k hk =>
                law.trans (RangeRing.sum_mul_right r law (fun i => r.mul (c i) (f i k)) (g j k) n)
                  (law.trans (law.mul_congr (hc.right k hk) (law.refl (g j k)))
                    (law.zero_mul (g j k))))))
      have total : r.eqv (r.mul (c p) δ) r.zero :=
        law.trans (law.symm (law.trans
            (sum_single law (fun i => r.mul (c i) (sum r (fun j => r.mul (G i j) (H j p)) n))
              p n hp.left (fun i hi hne => law.trans
                (law.mul_congr (law.refl (c i)) (offDiagonal i p hi hp.left hne))
                (law.mul_zero (c i))))
            (law.mul_congr (law.refl (c p)) (diagonal p hp.left))))
          (law.trans (RangeRing.sum_congr r law _
              (fun i => sum r (fun j => r.mul (r.mul (c i) (G i j)) (H j p)) n)
              (fun i => law.trans (law.symm (RangeBilinear.sum_mul_left r law (c i)
                  (fun j => r.mul (G i j) (H j p)) n))
                (RangeRing.sum_congr r law _ _
                  (fun j => law.symm (law.mul_assoc (c i) (G i j) (H j p))) n)) n)
            (law.trans (sum_comm law (fun i j => r.mul (r.mul (c i) (G i j)) (H j p)) n n)
              (sum_eq_zero law _ n (fun j hj =>
                law.trans (RangeRing.sum_mul_right r law (fun i => r.mul (c i) (G i j)) (H j p) n)
                  (law.trans (law.mul_congr (kills j hj) (law.refl (H j p)))
                    (law.zero_mul (H j p)))))))
      False.elim ((d.no_zero_divisors (c p) δ total).elim hp.right hδ))))

end Omega.FactorRank
