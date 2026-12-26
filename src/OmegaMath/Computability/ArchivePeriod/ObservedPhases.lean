/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.ShortestWalk
public import OmegaMath.Computability.FiniteOrbit
public import OmegaMath.Arithmetic.EventuallyPeriodic
public import OmegaInit.Data.Nat.Gcd
public import OmegaInit.Data.Int.Basic
import OmegaMath.Arithmetic.LinearCertificate
import OmegaMath.Arithmetic.TwoPeriods
import OmegaMath.Data.Pigeonhole
import all OmegaInit.Core
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Basic
import OmegaInit.Data.Int.Order
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The phases of two cycles, joined when both are observed at the same tick of the window
`p + q - gcd p q`. The least number of observed pairs between the two phases of a tick bounds the
gap of two periodic sequences at this tick, and the bound is attained.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.Arithmetic (PeriodicFrom)
open Omega.Arithmetic.Linear
open Omega.Geometry.BargmannGram.Polynomial (Expr)

/-! ### Phases -/

/-- The phases of the left and of the right cycle are different vertices. -/
abbrev Phase (p q : Nat) := Sum (Fin p) (Fin q)

/-- The left phase at the given tick. -/
def leftAt (p q : Nat) (hp : Nat.lt Nat.zero p) (k : Nat) : Phase p q :=
  Sum.inl ⟨k.mod p, Nat.mod_lt k hp⟩

/-- The right phase at the given tick. -/
def rightAt (p q : Nat) (hq : Nat.lt Nat.zero q) (k : Nat) : Phase p q :=
  Sum.inr ⟨k.mod q, Nat.mod_lt k hq⟩

/-- Two phases are joined when they are observed at the same tick of the window. -/
def ObservedEdge (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (x y : Phase p q) : Prop :=
  Exists (fun k => And (Nat.lt k ((p.add q).sub (Nat.gcd p q)))
    (Or (And (Eq x (leftAt p q hp k)) (Eq y (rightAt p q hq k)))
      (And (Eq y (leftAt p q hp k)) (Eq x (rightAt p q hq k)))))

/-- A walk with its number of edges. -/
inductive Walk {V : Type} (edge : V → V → Prop) (start : V) : Nat → V → Prop
  | nil : Walk edge start Nat.zero start
  | snoc {n : Nat} {x y : V} : Walk edge start n x → edge x y → Walk edge start n.succ y

section Phases
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)

/-- Phases at equal remainders agree. -/
theorem leftAt_congr {j k : Nat} (h : Eq (j.mod p) (k.mod p)) :
    Eq (leftAt p q hp j) (leftAt p q hp k) := congrArg Sum.inl (Fin.eq_of_val_eq h)

/-- Phases at equal remainders agree. -/
theorem rightAt_congr {j k : Nat} (h : Eq (j.mod q) (k.mod q)) :
    Eq (rightAt p q hq j) (rightAt p q hq k) := congrArg Sum.inr (Fin.eq_of_val_eq h)

/-- The left phase depends only on the remainder of the tick. -/
theorem leftAt_mod (k : Nat) : Eq (leftAt p q hp (k.mod p)) (leftAt p q hp k) :=
  leftAt_congr hp (Nat.mod_mod_of_dvd k (Arithmetic.dvd_refl p))

/-- The right phase depends only on the remainder of the tick. -/
theorem rightAt_mod (k : Nat) : Eq (rightAt p q hq (k.mod q)) (rightAt p q hq k) :=
  rightAt_congr hq (Nat.mod_mod_of_dvd k (Arithmetic.dvd_refl q))

/-- The value of a pair of sequences at a phase. -/
def phaseValue {A : Type} (f g : Nat → A) (v : Phase p q) : A :=
  Sum.rec (motive := fun _ => A) (fun i => f i.val) (fun j => g j.val) v

/-- At a left phase the first sequence is read. -/
theorem phaseValue_left {A : Type} {f : Nat → A} (g : Nat → A) (h : PeriodicFrom f Nat.zero p)
    (k : Nat) : Eq (phaseValue f g (leftAt p q hp k)) (f k) := h.mod k

/-- At a right phase the second sequence is read. -/
theorem phaseValue_right {A : Type} (f : Nat → A) {g : Nat → A} (h : PeriodicFrom g Nat.zero q)
    (k : Nat) : Eq (phaseValue f g (rightAt p q hq k)) (g k) := h.mod k

/-- All phases. -/
def allPhases (p q : Nat) : List (Phase p q) :=
  (List.map Sum.inl (FiniteOrbit.finAll p)).append (List.map Sum.inr (FiniteOrbit.finAll q))

/-- The list contains every phase. -/
theorem mem_allPhases (v : Phase p q) : List.Mem v (allPhases p q) :=
  Sum.rec (motive := fun v => List.Mem v (allPhases p q))
    (fun i => List.mem_append.mpr (Or.inl (List.mem_map_of_mem (FiniteOrbit.mem_finAll i))))
    (fun j => List.mem_append.mpr (Or.inr (List.mem_map_of_mem (FiniteOrbit.mem_finAll j)))) v

/-- Phases can be compared. -/
def samePhase (a b : Phase p q) : Decidable (Eq a b) :=
  @instDecidableEqSum _ _ (instDecidableEqFin p) (instDecidableEqFin q) a b

end Phases

/-! ### Finding an edge that improves a label -/

/-- Some edge improves the label of its end. -/
def Improvable {V : Type} (edge : V → V → Nat → Prop) (d : V → Nat) : Prop :=
  Exists (fun x => Exists (fun y => Exists (fun w =>
    And (edge x y w) (Nat.lt ((d x).add w) (d y)))))

/-- A finite family of edges contains one that improves a label, or none does. -/
theorem improve_family {V : Type} {edge : V → V → Nat → Prop} (m : Nat) {source target : Nat → V}
    {weight : Nat → Nat} (edges : ∀ k, Nat.lt k m → edge (source k) (target k) (weight k))
    (d : V → Nat) : Or (Improvable edge d)
      (∀ k, Nat.lt k m → Nat.le (d (target k)) ((d (source k)).add (weight k))) :=
  (Pigeonhole.all_or_exists (P := fun _ => Improvable edge d)
    (Q := fun k => Nat.lt k m → Nat.le (d (target k)) ((d (source k)).add (weight k))) m
    (fun k _ => (Nat.lt_or_ge k m).elim
      (fun inside => (Nat.lt_or_ge ((d (source k)).add (weight k)) (d (target k))).elim
        (fun h => Or.inl (Exists.intro _ (Exists.intro _ (Exists.intro _
          (And.intro (edges k inside) h)))))
        (fun h => Or.inr (fun _ => h)))
      (fun outside => Or.inr (fun inside => False.elim (Nat.lt_irrefl k
        (Nat.lt_of_lt_of_le inside outside)))))).elim
    (fun every => Or.inr (fun k inside => every k (Nat.le_of_lt inside) inside))
    (fun found => found.elim (fun _ h => Or.inl h.right))

/-- Either some edge is found, or both searches end without one. -/
theorem or_both {A B C : Prop} (h : Or C A) (g : Or C B) : Or C (And A B) :=
  h.elim Or.inl (fun a => g.elim Or.inl (fun b => Or.inr (And.intro a b)))

/-! ### Distances of integers -/

section Certificates
set_option allowUnsafeReducibility true
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul Omega.Int.subNatNat

/-- Two integers differ by at most `n` exactly when each is at most the other plus `n`. -/
theorem natAbs_sub_le_iff {a b : Int} {n : Nat} : Iff (Nat.le (a.sub b).natAbs n)
    (And (a.le (b.add (Int.ofNat n))) (b.le (a.add (Int.ofNat n)))) :=
  let x := Expr.var
  let v := values3 a b (Int.ofNat n)
  Iff.intro
    (fun h =>
      have one : (a.sub b).le (Int.ofNat n) :=
        Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr h)
      have two : (a.sub b).neg.le (Int.ofNat n) := Int.le_trans Int.le_natAbs
        (Int.ofNat_le.mpr (Eq.subst (motive := fun m => Nat.le m n)
          (Int.natAbs_neg (a.sub b)).symm h))
      And.intro
        (le_of_combination v (x 0) ((x 1).add (x 2)) ((x 2).sub ((x 0).sub (x 1))) rfl one)
        (le_of_combination v (x 1) ((x 0).add (x 2)) ((x 2).sub ((x 0).sub (x 1)).neg) rfl two))
    (fun h => Int.ofNat_le.mp ((Int.natAbs_eq (a.sub b)).elim
      (fun e => Eq.subst (motive := fun z : Int => z.le (Int.ofNat n)) e
        (le_of_combination v ((x 0).sub (x 1)) (x 2) (((x 1).add (x 2)).sub (x 0)) rfl h.left))
      (fun e =>
        have flip : Eq (a.sub b).neg (Int.ofNat (a.sub b).natAbs) :=
          (congrArg Int.neg e).trans (Int.neg_neg _)
        Eq.subst (motive := fun z : Int => z.le (Int.ofNat n)) flip
          (le_of_combination v ((x 0).sub (x 1)).neg (x 2) (((x 0).add (x 2)).sub (x 1)) rfl
            h.right))))

end Certificates

/-! ### Unweighted walks -/

section Unweighted
variable {V : Type} {edge : V → V → Prop}

/-- An unweighted edge with a fixed weight. -/
def Uniform (edge : V → V → Prop) (cap : Nat) (x y : V) (w : Nat) : Prop :=
  And (edge x y) (Eq w cap)

/-- With a fixed weight of the edges a walk of `n` edges weighs `n * cap`. -/
theorem Walk.uniform (cap : Nat) {start finish : V} {n : Nat} (path : Walk edge start n finish) :
    WeightedWalk (Uniform edge cap) start (n.mul cap) finish :=
  Walk.rec (motive := fun n y _ => WeightedWalk (Uniform edge cap) start (n.mul cap) y)
    (Eq.subst (motive := fun w => WeightedWalk (Uniform edge cap) start w start)
      (Nat.zero_mul cap).symm WeightedWalk.nil)
    (fun {n _ y} _ link ih => Eq.subst
      (motive := fun w => WeightedWalk (Uniform edge cap) start w y) (Nat.succ_mul n cap).symm
      (ih.snoc (And.intro link rfl))) path

/-- With the weight one the weight of a walk is its number of edges. -/
theorem WeightedWalk.count {start finish : V} {n : Nat}
    (path : WeightedWalk (Uniform edge Nat.one) start n finish) : Walk edge start n finish :=
  WeightedWalk.rec (motive := fun n y _ => Walk edge start n y) Walk.nil
    (fun {n _ y w} _ link ih =>
      have next : Walk edge start n.succ y := ih.snoc link.left
      Eq.subst (motive := fun w : Nat => Walk edge start (n.add w) y) (a := Nat.one) (b := w)
        link.right.symm next) path

end Unweighted

/-- In a graph whose edges can be used in both directions, so can walks. -/
theorem WeightedWalk.reverse {V : Type} {edge : V → V → Nat → Prop}
    (symm : ∀ x y w, edge x y w → edge y x w) {start finish : V} {n : Nat}
    (path : WeightedWalk edge start n finish) : WeightedWalk edge finish n start :=
  WeightedWalk.rec (motive := fun n y _ => WeightedWalk edge y n start) WeightedWalk.nil
    (fun {n x y w} _ link ih => Eq.subst (motive := fun t => WeightedWalk edge y t start)
      (Nat.add_comm w n) ((WeightedWalk.single (symm x y w link)).append ih)) path

/-- In a graph whose edges can be used in both directions, two sequences of vertices with the
periods `p` and `q` that are joined at every tick of the window are connected at every tick. -/
theorem connected_of_window {V : Type} {edge : V → V → Nat → Prop}
    (symm : ∀ x y w, edge x y w → edge y x w) {p q : Nat} (hp : Nat.lt Nat.zero p)
    (hq : Nat.lt Nat.zero q) {l r : Nat → V} (hl : ∀ k, Eq (l (k.mod p)) (l k))
    (hr : ∀ k, Eq (r (k.mod q)) (r k))
    (window : ∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
      Exists (fun w => edge (l k) (r k) w)) (n : Nat) :
    Exists (fun cost => WeightedWalk edge (l n) cost (r n)) :=
  Arithmetic.agree_of_window (E := fun x y => Exists (fun cost => WeightedWalk edge x cost y))
    (fun _ => Exists.intro Nat.zero WeightedWalk.nil)
    (fun h => h.elim (fun cost path => Exists.intro cost (path.reverse symm)))
    (fun h g => h.elim (fun a one => g.elim (fun b two =>
      Exists.intro (a.add b) (one.append two)))) hp hq hl hr
    (fun k hk => (window k hk).elim (fun w link => Exists.intro w (WeightedWalk.single link))) n

/-! ### The exact gap of periodic sequences -/

section Exact
variable (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)

/-- Observed pairs can be read in both directions. -/
theorem ObservedEdge.symm {x y : Phase p q} (h : ObservedEdge p q hp hq x y) :
    ObservedEdge p q hp hq y x := h.elim (fun k h =>
  Exists.intro k (And.intro h.left (h.right.elim Or.inr Or.inl)))

private theorem observed_improve (d : Phase p q → Nat) :
    Or (Improvable (Uniform (ObservedEdge p q hp hq) Nat.one) d)
      (Stable (Uniform (ObservedEdge p q hp hq) Nat.one) d) :=
  let size := (p.add q).sub (Nat.gcd p q)
  (or_both
    (improve_family (edge := Uniform (ObservedEdge p q hp hq) Nat.one) size
      (source := leftAt p q hp) (target := rightAt p q hq) (weight := fun _ => Nat.one)
      (fun k hk => And.intro (Exists.intro k (And.intro hk (Or.inl (And.intro rfl rfl)))) rfl) d)
    (improve_family (edge := Uniform (ObservedEdge p q hp hq) Nat.one) size
      (source := rightAt p q hq) (target := leftAt p q hp) (weight := fun _ => Nat.one)
      (fun k hk => And.intro (Exists.intro k (And.intro hk (Or.inr (And.intro rfl rfl)))) rfl)
      d)).elim Or.inl
    (fun stable => Or.inr (fun _ y w link =>
      let Goal := fun (x y : Phase p q) => Nat.le (d y) ((d x).add w)
      have cost : ∀ x y : Phase p q, Nat.le (d y) ((d x).add Nat.one) → Goal x y := fun x y h =>
        Eq.subst (motive := fun w : Nat => Nat.le (d y) ((d x).add w)) link.right.symm h
      link.left.elim (fun k h => h.right.elim
        (fun e => Eq.subst (motive := fun x => Goal x y) e.left.symm
          (Eq.subst (motive := Goal (leftAt p q hp k)) e.right.symm
            (cost _ _ (stable.left k h.left))))
        (fun e => Eq.subst (motive := fun x => Goal x y) e.right.symm
          (Eq.subst (motive := Goal (rightAt p q hq k)) e.left.symm
            (cost _ _ (stable.right k h.left)))))))

/-- **The exact gap of two periodic sequences at a tick.** Let two integer sequences have the
periods `p` and `q` and differ by at most `cap` at every tick of the window `p + q - gcd p q`.
Their difference at any tick is at most `cap` times the least number of observed pairs that lead
from the left phase to the right phase, and some pair of sequences attains this bound. -/
theorem observedPhase_exact_periodic_gap (tick cap : Nat) :
    Exists (fun n => And (Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) n
        (rightAt p q hq tick))
      (And (∀ m, Walk (ObservedEdge p q hp hq) (leftAt p q hp tick) m (rightAt p q hq tick) →
          Nat.le n m)
      (And (∀ f g : Nat → Int,
          (∀ k, Eq (f (k.add p)) (f k)) → (∀ k, Eq (g (k.add q)) (g k)) →
          (∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
            Nat.le ((f k).sub (g k)).natAbs cap) →
          Nat.le ((f tick).sub (g tick)).natAbs (n.mul cap))
        (Exists (fun f : Nat → Int => Exists (fun g : Nat → Int =>
          And (∀ k, Eq (f (k.add p)) (f k)) (And (∀ k, Eq (g (k.add q)) (g k))
          (And (∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) →
              Nat.le ((f k).sub (g k)).natAbs cap)
            (Eq ((f tick).sub (g tick)).natAbs (n.mul cap)))))))))) :=
  let edge := Uniform (ObservedEdge p q hp hq) Nat.one
  let l := leftAt p q hp
  let r := rightAt p q hq
  have symm : ∀ c x y w, Uniform (ObservedEdge p q hp hq) c x y w →
      Uniform (ObservedEdge p q hp hq) c y x w := fun _ _ _ _ h =>
    And.intro (h.left.symm) h.right
  have shift : ∀ k : Nat, Eq ((k.add p).mod p) (k.mod p) := fun k => Nat.add_mod_right k p
  have shift' : ∀ k : Nat, Eq ((k.add q).mod q) (k.mod q) := fun k => Nat.add_mod_right k q
  (connected_of_window (edge := edge) (symm Nat.one) hp hq (l := l) (r := r) (leftAt_mod hp)
    (rightAt_mod hq) (fun k hk => Exists.intro Nat.one (And.intro
      (Exists.intro k (And.intro hk (Or.inl (And.intro rfl rfl)))) rfl)) tick).elim
    (fun _ connected =>
      (exists_least_walk samePhase (allPhases p q) mem_allPhases (observed_improve p q hp hq)
        connected).elim (fun d hd =>
          let n := d (r tick)
          have path : Walk (ObservedEdge p q hp hq) (l tick) n (r tick) := hd.right.right.left.count
          have scaled : ∀ x y, ObservedEdge p q hp hq x y →
              (Int.ofNat ((d y).mul cap)).le
                ((Int.ofNat ((d x).mul cap)).add (Int.ofNat cap)) := fun x y h =>
            Int.ofNat_le.mpr (Eq.subst (motive := Nat.le ((d y).mul cap))
              (Nat.succ_mul (d x) cap) (Nat.mul_le_mul_right cap
                (hd.right.left x y Nat.one (And.intro h rfl))))
          Exists.intro n (And.intro path (And.intro
            (fun m other => hd.right.right.right m
              (Eq.subst (motive := fun w => WeightedWalk edge (l tick) w (r tick))
                (Nat.mul_one m) (other.uniform Nat.one)))
            (And.intro
              (fun f g hf hg tested =>
                let value := phaseValue (p := p) (q := q) f g
                have atL : ∀ k, Eq (value (l k)) (f k) := phaseValue_left hp g (fun k _ => hf k)
                have atR : ∀ k, Eq (value (r k)) (g k) := phaseValue_right hq f (fun k _ => hg k)
                have bounded : ∀ x y w, Uniform (ObservedEdge p q hp hq) cap x y w →
                    (value y).le ((value x).add (Int.ofNat w)) := fun x y _ link =>
                  Eq.subst (motive := fun w : Nat => (value y).le ((value x).add (Int.ofNat w)))
                    link.right.symm (link.left.elim (fun k h =>
                      have both := natAbs_sub_le_iff.mp (tested k h.left)
                      h.right.elim
                        (fun e => Eq.mpr (Eq.map₂ (fun a b : Int => a.le (b.add (Int.ofNat cap)))
                          ((congrArg value e.right).trans (atR k))
                          ((congrArg value e.left).trans (atL k))) both.right)
                        (fun e => Eq.mpr (Eq.map₂ (fun a b : Int => a.le (b.add (Int.ofNat cap)))
                          ((congrArg value e.left).trans (atL k))
                          ((congrArg value e.right).trans (atR k))) both.left)))
                have there := path.uniform cap
                natAbs_sub_le_iff.mpr (And.intro
                  (Eq.mp (Eq.map₂ (fun a b : Int => a.le (b.add (Int.ofNat (n.mul cap))))
                    (atL tick) (atR tick)) ((there.reverse (symm cap)).label_le bounded))
                  (Eq.mp (Eq.map₂ (fun a b : Int => a.le (b.add (Int.ofNat (n.mul cap))))
                    (atR tick) (atL tick)) (there.label_le bounded))))
              (Exists.intro (fun k => Int.ofNat ((d (l k)).mul cap))
                (Exists.intro (fun k => Int.ofNat ((d (r k)).mul cap)) (And.intro
                  (fun k => congrArg (fun v => Int.ofNat ((d v).mul cap))
                    (leftAt_congr hp (shift k)))
                  (And.intro
                    (fun k => congrArg (fun v => Int.ofNat ((d v).mul cap))
                      (rightAt_congr hq (shift' k)))
                    (And.intro
                      (fun k hk => natAbs_sub_le_iff.mpr (And.intro
                        (scaled _ _ (Exists.intro k (And.intro hk (Or.inr (And.intro rfl rfl)))))
                        (scaled _ _ (Exists.intro k (And.intro hk (Or.inl
                          (And.intro rfl rfl)))))))
                      ((congrArg (fun z : Int => (z.sub (Int.ofNat (n.mul cap))).natAbs)
                          (congrArg Int.ofNat ((congrArg (fun m : Nat => m.mul cap) hd.left).trans
                            (Nat.zero_mul cap)))).trans
                        ((congrArg Int.natAbs (Int.zero_sub _)).trans
                          ((Int.natAbs_neg _).trans (Int.natAbs_ofNat' _))))))))))))))

end Exact

end Omega.Computability.ArchivePeriod
