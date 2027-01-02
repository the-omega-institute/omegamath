/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Eigenvalues
public import OmegaMath.Computability.EffectiveFunction.Determinants
public import OmegaMath.Computability.EffectiveFunction.RealRoots

/-!
Omega original.

The real eigenvalues of a rational matrix on codes. The characteristic polynomial, the isolating
intervals of the real eigenvalues, and the list of the intervals of all real eigenvalues at a level
`k`, each repeated by its multiplicity, are computable from the size, the entries and `k`, for every
class of functions closed under recursion. In particular one primitive recursive function maps the
code of a rational matrix, given by its rows, and `k` to the code of the list of its real eigenvalue
intervals at level `k`.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMatrix

open Computability
open Computability.Coding (nat ratio interval)
open CoeffList (coeff)
open Determinant (charpoly rowsFrom)
open RatioInterval.Sequence (RealNumber)
open RatioPolynomial (ratios)

/-! ### Matrices as lists of rows -/

/-- The entry of a list of rows in the row `i` and the column `j`, zero beyond the ends. -/
def entryOf (rows : List (List FiniteRatio)) (i j : Nat) : FiniteRatio :=
  coeff ratios (coeff (CoeffList.poly ratios) rows i) j

/-- The rows of the part of size `n` of a matrix. -/
def rowsOf (n : Nat) (m : Nat → Nat → FiniteRatio) : List (List FiniteRatio) :=
  rowsFrom n Nat.zero (fun i => rowsFrom n Nat.zero (m i))

private theorem coeff_rowsFrom {A : Type} {relation : A → A → Prop}
    (R : CommSemiringOps A relation) (f : Nat → A) (n : Nat) : ∀ k i, Nat.lt i n →
      Eq (coeff R (rowsFrom n k f) i) (f (k.add i)) :=
  Nat.rec (motive := fun n => ∀ k i, Nat.lt i n → Eq (coeff R (rowsFrom n k f) i) (f (k.add i)))
    (fun _ i l => False.elim (Nat.not_succ_le_zero i l))
    (fun n ih k i => Nat.rec (motive := fun i => Nat.lt i n.succ →
        Eq (coeff R (rowsFrom n.succ k f) i) (f (k.add i))) (fun _ => rfl)
      (fun i _ l => (ih k.succ i (Nat.le_of_succ_le_succ l)).trans
        (congrArg f (Nat.succ_add k i))) i) n

/-- Every matrix has the entries of a list of rows, up to its size. -/
theorem entryOf_rowsOf (n : Nat) (m : Nat → Nat → FiniteRatio) {i j : Nat} (hi : Nat.lt i n)
    (hj : Nat.lt j n) : Eq (entryOf (rowsOf n m) i j) (m i j) :=
  (congrArg (fun p => coeff ratios p j) ((coeff_rowsFrom (CoeffList.poly ratios)
    (fun i => rowsFrom n Nat.zero (m i)) n Nat.zero i hi).trans
      (congrArg (fun i => rowsFrom n Nat.zero (m i)) (Nat.zero_add i)))).trans
    ((coeff_rowsFrom ratios (m i) n Nat.zero j hj).trans (congrArg (m i) (Nat.zero_add j)))

/-- The computed eigenvalues of a matrix of size `n` depend only on the entries below `n`. -/
theorem eigenvalueList_congr_of_lt {n : Nat} {m m' : Nat → Nat → FiniteRatio}
    (e : ∀ i j, Nat.lt i n → Nat.lt j n → Eq (m i j) (m' i j)) :
    Eq (eigenvalueList n m) (eigenvalueList n m') :=
  have transport : ∀ {p q : List FiniteRatio}, Eq p q →
      ∀ (hp : Not (CoeffList.Same ratios p List.nil)) (hq : Not (CoeffList.Same ratios q List.nil)),
      Eq (RatioPolynomial.repeatedRoots p hp) (RatioPolynomial.repeatedRoots q hq) :=
    fun {p} {_} g => Eq.rec (motive := fun q _ => ∀ (hp : Not (CoeffList.Same ratios p List.nil))
      (hq : Not (CoeffList.Same ratios q List.nil)), Eq (RatioPolynomial.repeatedRoots p hp)
        (RatioPolynomial.repeatedRoots q hq)) (fun _ _ => rfl) g
  transport (Determinant.charpoly_congr_of_lt e) _ _

/-- A matrix has the same computed eigenvalues as the matrix given by the list of its rows. -/
theorem eigenvalueList_rowsOf (n : Nat) (m : Nat → Nat → FiniteRatio) :
    Eq (eigenvalueList n (entryOf (rowsOf n m))) (eigenvalueList n m) :=
  eigenvalueList_congr_of_lt (fun _ _ hi hj => entryOf_rowsOf n m hi hj)

/-! ### The algorithms on codes -/

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {X : Type u} {c : Coding X}
include h

/-- The entries of a computable list of rows are computable. -/
theorem computable_entryOf {rows : X → List (List FiniteRatio)}
    (hr : Computable C c ratio.list.list rows) {i j : X → Nat} (hi : Computable C c nat i)
    (hj : Computable C c nat j) : Computable C c ratio (fun x => entryOf (rows x) (i x) (j x)) :=
  CoeffList.computable_coeff h (CoeffList.computable_coeff h hr hi) hj

variable {m : X → Nat → Nat → FiniteRatio}
variable (hm : Computable C (c.prod (nat.prod nat)) ratio (fun q => m q.fst q.snd.fst q.snd.snd))
variable {n : X → Nat} (hn : Computable C c nat n)
include hm hn

/-- The characteristic polynomial of a computable matrix is computable. -/
theorem computable_charpoly :
    Computable C c ratio.list (fun x => charpoly rationalRing (n x) (m x)) :=
  Determinant.computable_charpoly h (effective_rationalRing h) hm hn

/-- **The isolating intervals of the real eigenvalues are computable** from the size and the entries
of a rational matrix. -/
theorem computable_eigenvalueIntervals :
    Computable C c interval.list (fun x => eigenvalueIntervals (n x) (m x)) :=
  RatioPolynomial.computable_realRoots h (computable_charpoly h hm hn)
    (fun x => charpoly_ne_zero (n x) (m x))

/-- The interval of a computable level for the eigenvalue in a computable interval is
computable. -/
theorem computable_eigenvalueIn {I : X → RatioInterval} (hI : Computable C c interval I)
    {k : X → Nat} (hk : Computable C c nat k) :
    Computable C c interval (fun x => eigenvalueIn (n x) (m x) (I x) (k x)) :=
  RatioPolynomial.computable_realRoot h (computable_charpoly h hm hn) hI hk

/-- **The list of all real eigenvalues at a level is computable**: the intervals of the level `k` of
the real eigenvalues of a rational matrix, in increasing order and each repeated by its multiplicity
in the characteristic polynomial, are computable from the size, the entries and `k`. -/
theorem computable_eigenvalueList {k : X → Nat} (hk : Computable C c nat k) :
    Computable C c interval.list
      (fun x => List.map (fun y : RealNumber => y.val (k x)) (eigenvalueList (n x) (m x))) :=
  RatioPolynomial.computable_repeatedRoots h (computable_charpoly h hm hn)
    (fun x => charpoly_ne_zero (n x) (m x)) hk

end

/-- **The map from a rational matrix to the list of its real eigenvalues at a level is primitive
recursive.** The argument is a size `n`, a matrix given by its rows and a level `k`. The value is
the list of the intervals of the level `k` of the real eigenvalues, in increasing order and each
repeated by its multiplicity as a root of the characteristic polynomial. Missing entries of the rows
are read as zero, and the list is empty if there is no real eigenvalue. -/
theorem primitiveRecursive_eigenvalueList :
    Computable PrimitiveRecursive (nat.prod (ratio.list.list.prod nat)) interval.list
      (fun q => List.map (fun y : RealNumber => y.val q.snd.snd)
        (eigenvalueList q.fst (entryOf q.snd.fst))) :=
  have h := primitiveRecursive_closed
  let c := nat.prod (ratio.list.list.prod nat)
  have i := h.identity c
  have j := h.identity (c.prod (nat.prod nat))
  have entries : Computable PrimitiveRecursive (c.prod (nat.prod nat)) ratio
      (fun q => entryOf q.fst.snd.fst q.snd.fst q.snd.snd) :=
    computable_entryOf h (h.fst (h.snd (h.fst j))) (h.fst (h.snd j)) (h.snd (h.snd j))
  computable_eigenvalueList h (c := c)
    (m := fun q : Prod Nat (Prod (List (List FiniteRatio)) Nat) => entryOf q.snd.fst)
    (n := fun q => q.fst) (k := fun q => q.snd.snd) entries (h.fst i) (h.snd (h.snd i))

/-- **One primitive recursive function on codes computes the real eigenvalues of all rational
matrices.** It maps the code of the size `n`, the `n` rows of `n` entries of a matrix `m` and a
level `k` to the code of the list of the intervals of the level `k` of the real eigenvalues of `m`,
in increasing order and each repeated by its multiplicity as a root of the characteristic
polynomial. The list is empty if there is no real eigenvalue. -/
theorem exists_primitiveRecursive_eigenvalueList :
    Exists (fun g : Nat → Nat => And (PrimitiveRecursive g)
      (∀ (n : Nat) (m : Nat → Nat → FiniteRatio) (k : Nat),
        Eq (g ((nat.prod (ratio.list.list.prod nat)).code (Prod.mk n (Prod.mk (rowsOf n m) k))))
          (interval.list.code (List.map (fun y : RealNumber => y.val k) (eigenvalueList n m))))) :=
  primitiveRecursive_eigenvalueList.elim (fun g hg => ⟨g, hg.left, fun n m k =>
    (hg.right (Prod.mk n (Prod.mk (rowsOf n m) k))).trans
      (congrArg (fun L => interval.list.code (List.map (fun y : RealNumber => y.val k) L))
        (eigenvalueList_rowsOf n m))⟩)

end Omega.RationalMatrix
