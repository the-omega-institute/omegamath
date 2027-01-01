/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.RatioInterval.Sequence.Diagonal
public import OmegaMath.Computability.IntervalMachine.EffectiveRoots
public import OmegaMath.Computability.Recursive.Universal

/-!
Omega original.

The diagonal sequence of a computable family of interval sequences is computable in the same class.
Hence no family that is computable in both indices contains, up to overlap, all effective interval
machines of the class. Applied to the evaluation of all programs for primitive recursive functions,
this gives an interval machine that is effective for the total recursive functions and overlaps no
machine that is effective for the primitive recursive ones.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio Omega.Computability
open Coding (nat ratio interval)
open Omega.RatioInterval (quarterAway)
open Omega.RatioInterval.Sequence (diagonal clearLevel)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
include h

/-- The quarter of a computable interval that stays clear of another one is computable. -/
theorem computable_quarterAway {X : Type u} {c : Coding X} {J K : X → RatioInterval}
    (hJ : Computable C c interval J) (hK : Computable C c interval K) :
    Computable C c interval (fun x => quarterAway (J x) (K x)) :=
  h.bySign (computable_lowerHalf h (computable_lowerHalf h hJ))
    (computable_upperHalf h (computable_upperHalf h hJ))
    (h.num (h.ratioSub (h.lower hK) (computable_midpoint h hJ)))

variable {F : Nat → Nat → RatioInterval}
variable (hF : Computable C (nat.prod nat) interval (fun q => F q.fst q.snd))
include hF

/-- The diagonal sequence of a computable family is computable. -/
theorem computable_diagonal : Computable C nat interval (diagonal F) :=
  have i := h.identity (nat.prod (nat.prod interval))
  have n := h.fst (h.snd i)
  have level : Computable C (nat.prod (nat.prod interval)) nat (fun q => clearLevel q.snd.fst) :=
    h.natMul (h.constant (nat.prod (nat.prod interval)) nat Nat.one.succ) (h.natSucc n)
  h.natRec (s := fun q => quarterAway q.snd.snd (F q.snd.fst (clearLevel q.snd.fst)))
    (h.constant nat interval ⟨FiniteRatio.zero, FiniteRatio.one⟩)
    (computable_quarterAway h (h.snd (h.snd i)) (h.compose hF (h.prodMk n level)))
    (h.identity nat)

/-- The counting machine of the diagonal sequence of a computable family is an effective interval
machine. -/
theorem isEffective_diagonal : IsEffective C (Machine.ofStream (diagonal F)) :=
  (isEffective_ofStream_iff h _).mpr (And.intro (computable_diagonal h hF)
    (RatioInterval.Sequence.isDyadic_diagonal F))

/-- **An effective number outside every effective list.** For a family of interval sequences that is
computable in both indices there is an effective interval machine that overlaps no ordered, nested
machine of width at most `2^-k` at step `k` that reads out a member of the family. -/
theorem exists_isEffective_overlaps_none : Exists (fun N : Machine RatioInterval Nat =>
    And (IsEffective C N) (∀ n (S : Type u) (M : Machine RatioInterval S),
      IsDyadic M → M.Reads (F n) → Not (Overlap N M))) :=
  Exists.intro (Machine.ofStream (diagonal F)) (And.intro (isEffective_diagonal h hF)
    (fun _ _ _ hM r v => RatioInterval.Sequence.not_overlap_diagonal
      (((isDyadic_iff_of_reads r).mp hM).rate _)
      ((overlap_iff_of_reads (Machine.reads_ofStream _) r).mp v _)))

omit hF in
/-- **The effective numbers of a class have no list in the class.** No family of interval sequences
that is computable in both indices contains a sequence at the dyadic rate for every effective
interval machine, up to overlap. -/
theorem no_effective_list : Not (Exists (fun F : Nat → Nat → RatioInterval =>
    And (Computable C (nat.prod nat) interval (fun q => F q.fst q.snd))
      (∀ N : Machine RatioInterval Nat, IsEffective C N →
        Exists (fun n => And (RatioInterval.Sequence.IsDyadic (F n))
          (Overlap N (Machine.ofStream (F n))))))) :=
  fun e => e.elim (fun _ hF => (exists_isEffective_overlaps_none h hF.left).elim (fun N hN =>
    (hF.right N hN.left).elim (fun n hn => hN.right n Nat _
      ((isDyadic_ofStream_iff _).mpr hn.left) (Machine.reads_ofStream _) hn.right)))

end

/-- **The two classes have different numbers.** There is an interval machine that is effective for
the total recursive functions and overlaps no interval machine that is effective for the primitive
recursive functions. -/
theorem exists_recursive_overlaps_no_primitiveRecursive :
    Exists (fun N : Machine RatioInterval Nat => And (IsEffective Recursive N)
      (∀ (S : Type u) (M : Machine RatioInterval S),
        IsEffective PrimitiveRecursive M → Not (Overlap N M))) :=
  let F : Nat → Nat → RatioInterval := fun e k => interval.decode (Program.value e k)
  have hF : Computable Recursive (nat.prod nat) interval (fun q => F q.fst q.snd) :=
    Exists.intro _ (And.intro Program.recursive_value (fun q =>
      (Eq.map₂ Program.value (Pairing.left_pair q.fst q.snd)
        (Pairing.right_pair q.fst q.snd)).trans
          (Coding.bijective_interval (Program.value q.fst q.snd)).symm))
  (exists_isEffective_overlaps_none recursive_closed hF).elim (fun N hN =>
    Exists.intro N (And.intro hN.left (fun S M hM v => hM.right.elim (fun I hI =>
      (Machine.computable_of_reads primitiveRecursive_closed hM.left hI.left).elim (fun _ hg =>
        (Program.exists_program hg.left).elim (fun e he =>
          have item : ∀ k, Eq (I k) (F e k) := fun k =>
            (interval.decode_code (I k)).symm.trans
              (congrArg interval.decode ((he k).trans (hg.right k)).symm)
          hN.right e S M hM.right
            (fun k => (hI.left k).trans (congrArg Option.some (item k))) v))))))

end Omega.IntervalMachine
