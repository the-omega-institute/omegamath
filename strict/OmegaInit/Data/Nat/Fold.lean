/-
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Leonardo de Moura, Kim Morrison
-/
module
prelude
public import OmegaInit.Data.List.FinRange
import OmegaInit.Data.Nat.Lemmas
import all OmegaInit.Data.Fin.Fold
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Fin.Lemmas

namespace Omega.Nat

private theorem foldTR._proof_1 (n m : Nat) (h : Nat.le m.succ n) : Not (Nat.le m n) → False :=
  fun neg => neg (Nat.le_of_succ_le h)

private theorem foldTR._proof_2 (n m : Nat) (h : Nat.le m.succ n) : Not (Nat.lt (Nat.sub n m.succ) n) → False :=
  fun neg => neg (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) h) (Nat.zero_lt_succ m))

end Omega.Nat

port_structural_code private Nat.foldTR.loop on_arg 4 with_private_proofs Nat.foldTR._proof_1, Nat.foldTR._proof_2
port_structural_code private Nat.anyTR.loop on_arg 3 with_private_proofs Nat.foldTR._proof_1, Nat.foldTR._proof_2
port_structural_code private Nat.allTR.loop on_arg 3 with_private_proofs Nat.foldTR._proof_1, Nat.foldTR._proof_2

namespace Omega.Nat
public def fold {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n → α → α) (init : α) : α :=
  foldTR.loop n f n (Nat.le_refl n) init

public def foldRev {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n → α → α) (init : α) : α :=
  Fin.foldr n (fun i => f i.val i.isLt) init

public def any (n : Nat) (f : (i : Nat) → Nat.lt i n → Bool) : Bool := anyTR.loop n f n (Nat.le_refl _)
public def all (n : Nat) (f : (i : Nat) → Nat.lt i n → Bool) : Bool := allTR.loop n f n (Nat.le_refl _)

@[inline] public def foldTR {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n → α → α) (init : α) : α :=
  fold n f init
@[inline] public def anyTR (n : Nat) (f : (i : Nat) → Nat.lt i n → Bool) : Bool := any n f
@[inline] public def allTR (n : Nat) (f : (i : Nat) → Nat.lt i n → Bool) : Bool := all n f

private theorem sameIndex {α : Sort u} {n i j : Nat} (f : (i : Nat) → Nat.lt i n → α)
    (w : Eq i j) (hi : Nat.lt i n) (hj : Nat.lt j n) : Eq (f i hi) (f j hj) :=
  Eq.rec (motive := fun k _ => ∀ h : Nat.lt k n, Eq (f i hi) (f k h)) (fun _ => rfl) w hj

private theorem ascendingSucc {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → α → α)
    (j : Nat) (h : Nat.le j n) (a : α) :
    Eq (foldTR.loop n.succ f j.succ (Nat.succ_le_succ h) a)
      (f n (Nat.lt_succ_self n) (foldTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h a)) :=
  Nat.rec (motive := fun j => ∀ (h : Nat.le j n) (a : α),
    Eq (foldTR.loop n.succ f j.succ (Nat.succ_le_succ h) a)
      (f n (Nat.lt_succ_self n) (foldTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h a)))
    (fun _ _ => rfl)
    (fun k ih hk b =>
      let lo := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk) (Nat.zero_lt_succ k)
      let hi := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k.succ) (Nat.succ_le_succ hk)) (Nat.zero_lt_succ k.succ)
      (ih (Nat.le_of_succ_le hk) (f (Nat.sub n.succ k.succ.succ) hi b)).trans
        (congrArg (fun g => f n (Nat.lt_succ_self _) (foldTR.loop n (fun i h => f i (Nat.lt_succ_of_lt h))
          k (Nat.le_of_succ_le hk) (g b)))
          (sameIndex f (Nat.succ_sub_succ n k.succ) hi (Nat.lt_succ_of_lt lo)))) j h a

private theorem forwardSucc {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → α → α) (a : α) :
    Eq (fold n.succ f a) (f n (Nat.lt_succ_self n) (fold n (fun i h => f i (Nat.lt_succ_of_lt h)) a)) :=
  ascendingSucc n f n (Nat.le_refl n) a

private theorem reversePrefix {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → α → α)
    (j : Nat) (h : Nat.le j n) (a : α) :
    Eq (Fin.foldr.loop n.succ (fun i => f i.val i.isLt) j (Nat.le_step h) a)
      (Fin.foldr.loop n (fun i => f i.val (Nat.lt_succ_of_lt i.isLt)) j h a) :=
  Nat.rec (motive := fun j => ∀ (h : Nat.le j n) (a : α),
    Eq (Fin.foldr.loop n.succ (fun i => f i.val i.isLt) j (Nat.le_step h) a)
      (Fin.foldr.loop n (fun i => f i.val (Nat.lt_succ_of_lt i.isLt)) j h a))
    (fun _ _ => rfl) (fun k ih hk b => ih (Nat.le_of_succ_le hk) (f k (Nat.lt_succ_of_lt hk) b)) j h a

private theorem reverseSucc {α : Type u} (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → α → α) (a : α) :
    Eq (foldRev n.succ f a) (foldRev n (fun i h => f i (Nat.lt_succ_of_lt h)) (f n (Nat.lt_succ_self n) a)) :=
  reversePrefix n f n (Nat.le_refl n) (f n (Nat.lt_succ_self _) a)

private theorem anySuffix (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → Bool)
    (j : Nat) (h : Nat.le j n) :
    Eq (anyTR.loop n.succ f j.succ (Nat.succ_le_succ h))
      (Bool.or (anyTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h) (f n (Nat.lt_succ_self n))) :=
  Nat.rec (motive := fun j => ∀ h : Nat.le j n,
    Eq (anyTR.loop n.succ f j.succ (Nat.succ_le_succ h)) (Bool.or
      (anyTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h) (f n (Nat.lt_succ_self n))))
    (fun _ => Bool.or_false _)
    (fun k ih hk =>
      let lo := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk) (Nat.zero_lt_succ k)
      let hi := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k.succ) (Nat.succ_le_succ hk)) (Nat.zero_lt_succ k.succ)
      let elem := f (Nat.sub n k.succ) (Nat.lt_succ_of_lt lo)
      (congrArg (fun x => Bool.or x (anyTR.loop n.succ f k.succ (Nat.succ_le_succ (Nat.le_of_lt hk))))
        (sameIndex f (Nat.succ_sub_succ n k.succ) hi (Nat.lt_succ_of_lt lo))).trans
          ((congrArg (Bool.or elem) (ih (Nat.le_of_lt hk))).trans (Bool.or_assoc _ _ _).symm)) j h

private theorem anySucc {n : Nat} (f : (i : Nat) → Nat.lt i n.succ → Bool) :
    Eq (any n.succ f) (Bool.or (any n (fun i h => f i (Nat.lt_succ_of_lt h))) (f n (Nat.lt_succ_self n))) :=
  anySuffix n f n (Nat.le_refl _)

private theorem allSuffix (n : Nat) (f : (i : Nat) → Nat.lt i n.succ → Bool)
    (j : Nat) (h : Nat.le j n) :
    Eq (allTR.loop n.succ f j.succ (Nat.succ_le_succ h))
      (Bool.and (allTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h) (f n (Nat.lt_succ_self n))) :=
  Nat.rec (motive := fun j => ∀ h : Nat.le j n,
    Eq (allTR.loop n.succ f j.succ (Nat.succ_le_succ h)) (Bool.and
      (allTR.loop n (fun i hi => f i (Nat.lt_succ_of_lt hi)) j h) (f n (Nat.lt_succ_self n))))
    (fun _ => Bool.and_true _)
    (fun k ih hk =>
      let lo := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk) (Nat.zero_lt_succ k)
      let hi := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k.succ) (Nat.succ_le_succ hk)) (Nat.zero_lt_succ k.succ)
      let elem := f (Nat.sub n k.succ) (Nat.lt_succ_of_lt lo)
      (congrArg (fun x => Bool.and x (allTR.loop n.succ f k.succ (Nat.succ_le_succ (Nat.le_of_lt hk))))
        (sameIndex f (Nat.succ_sub_succ n k.succ) hi (Nat.lt_succ_of_lt lo))).trans
          ((congrArg (Bool.and elem) (ih (Nat.le_of_lt hk))).trans (Bool.and_assoc _ _ _).symm)) j h

private theorem allSucc {n : Nat} (f : (i : Nat) → Nat.lt i n.succ → Bool) :
    Eq (all n.succ f) (Bool.and (all n (fun i h => f i (Nat.lt_succ_of_lt h))) (f n (Nat.lt_succ_self n))) :=
  allSuffix n f n (Nat.le_refl _)

private theorem toNext (n i : Nat) (h : Nat.lt i n) : Nat.lt i n.succ := Nat.lt_succ_of_lt h
private theorem transferBound {n m : Nat} (w : Eq n m) (i : Nat) (h : Nat.lt i m) : Nat.lt i n :=
  Eq.subst (motive := fun k => Nat.lt i k) w.symm h
private theorem addBound {n m : Nat} (i : Nat) (h : Nat.lt i m) : Nat.lt (Nat.add n i) (Nat.add n m) :=
  Nat.add_lt_add_left h n
private theorem widenBound {n m : Nat} (i : Nat) (h : Nat.lt i n) : Nat.lt i (Nat.add n m) :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
end Omega.Nat

port_private_declaration Nat.fold._proof_1 using Omega.Nat.lt_succ_self
port_private_declaration Nat.fold._proof_2 using Omega.Nat.toNext
port_private_declaration Nat.fold.eq_2 using fun x n f => Omega.Nat.forwardSucc n f x
port_private_declaration Nat.foldRev.eq_2 using fun x n f => Omega.Nat.reverseSucc n f x
port_private_declaration Nat.any.eq_2 using fun _ f => Omega.Nat.anySucc f
port_private_declaration Nat.all.eq_2 using fun _ f => Omega.Nat.allSucc f

port_private_declaration Nat.fold.match_1
port_private_declaration Nat.any.match_1
port_private_declaration Nat.fold.eq_def using
  fun n => Nat.casesOn n (fun _ _ => rfl) (fun k f x => Omega.Nat.forwardSucc k f x)
port_private_declaration Nat.foldRev.eq_def using
  fun n => Nat.casesOn n (fun _ _ => rfl) (fun k f x => Omega.Nat.reverseSucc k f x)
port_private_declaration Nat.any.eq_def using
  fun n => Nat.casesOn n (fun _ => rfl) (fun _ f => Omega.Nat.anySucc f)
port_private_declaration Nat.all.eq_def using
  fun n => Nat.casesOn n (fun _ => rfl) (fun _ f => Omega.Nat.allSucc f)

port_proof Nat.fold_succ._proof_1 using Omega.Nat.lt_succ_self
port_proof Nat.fold_succ._proof_2 using Omega.Nat.toNext
port_proof Nat.fold_congr._proof_2 using Omega.Nat.transferBound
port_proof Nat.fold_add._proof_2 using Omega.Nat.addBound
port_proof Nat.fold_add._proof_4 using Omega.Nat.widenBound
port_proof Nat.fold_eq_foldTR by_reflexivity
port_proof Nat.any_eq_anyTR by_reflexivity
port_proof Nat.all_eq_allTR by_reflexivity
port_proof Nat.fold_zero by_reflexivity
port_proof Nat.fold_succ using Omega.Nat.forwardSucc
port_proof Nat.foldRev_zero by_reflexivity
port_proof Nat.foldRev_succ using Omega.Nat.reverseSucc
port_proof Nat.any_zero by_reflexivity
port_proof Nat.any_succ using Omega.Nat.anySucc
port_proof Nat.all_zero by_reflexivity
port_proof Nat.all_succ using Omega.Nat.allSucc
port_proof Nat.fold_congr by_constructive_casts
port_proof Nat.foldRev_congr by_constructive_casts
port_proof Nat.any_congr by_constructive_casts
port_proof Nat.all_congr by_constructive_casts
port_proof Nat.fold_add by_constructive_casts
port_proof Nat.foldRev_add by_constructive_casts

namespace Omega.Prod

private theorem foldI._proof_3 (i : Prod Nat Nat) (j : Nat) : Nat.le i.1 (Nat.add i.1 j) :=
  Nat.le_add_right _ _
private theorem foldI._proof_4 (i : Prod Nat Nat) (j : Nat) : Nat.lt j (Nat.sub i.2 i.1) →
    Nat.lt (Nat.add i.1 j) i.2 := fun h =>
  Eq.subst (motive := fun k => Nat.lt k i.2) (Nat.add_comm j i.1) (Nat.add_lt_of_lt_sub h)

@[inline] public def foldI {α : Type u} (i : Prod Nat Nat)
    (f : (j : Nat) → Nat.le i.1 j → Nat.lt j i.2 → α → α) (init : α) : α :=
  Nat.fold (Nat.sub i.2 i.1) (fun j h => f (Nat.add i.1 j) (foldI._proof_3 i j) (foldI._proof_4 i j h)) init

@[inline] public def anyI (i : Prod Nat Nat) (f : (j : Nat) → Nat.le i.1 j → Nat.lt j i.2 → Bool) : Bool :=
  Nat.any (Nat.sub i.2 i.1) (fun j h => f (Nat.add i.1 j) (foldI._proof_3 i j) (foldI._proof_4 i j h))

@[inline] public def allI (i : Prod Nat Nat) (f : (j : Nat) → Nat.le i.1 j → Nat.lt j i.2 → Bool) : Bool :=
  Nat.all (Nat.sub i.2 i.1) (fun j h => f (Nat.add i.1 j) (foldI._proof_3 i j) (foldI._proof_4 i j h))

end Omega.Prod

namespace Omega.Nat

private theorem stepLe (n i : Nat) (h : Nat.lt i n) : Nat.le (Nat.add i 1) n := h
private theorem stepLeWeak (n i : Nat) (h : Nat.lt i n) : Nat.le i n := Nat.le_of_lt h

end Omega.Nat

port_definition Nat.dfold._auto_1
port_proof Nat.dfold._proof_3 using Omega.Nat.stepLeWeak
port_proof Nat.dfold._proof_4 using Omega.Nat.stepLe
port_proof Nat.dfold._proof_6 using Omega.Nat.zero_le
port_proof Nat.dfold._proof_7 using Omega.Nat.le_refl
port_definition Nat.dfoldRev._auto_1

namespace Omega.Nat

section
attribute [local csimp] Omega.Nat.rec_eq_recCompiled
private def reverseSpec (n : Nat) : {α : (i : Nat) → (h : autoParam (Nat.le i n) dfoldRev._auto_1) → Type u} →
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h)) →
    (init : α n (Nat.le_refl n)) → α 0 (Nat.zero_le n) :=
  Nat.rec (motive := fun n => {α : (i : Nat) → Nat.le i n → Type u} →
    ((i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h)) →
    α n (Nat.le_refl n) → α 0 (Nat.zero_le n))
    (fun {_} _ a => a)
    (fun k ih {α} f a => @ih (fun i h => α i (Nat.le_step h))
      (fun i h => f i (Nat.lt_succ_of_lt h)) (f k (Nat.lt_succ_self k) a)) n

private def forwardSpec (n : Nat) : {α : (i : Nat) → (h : autoParam (Nat.le i n) dfold._auto_1) → Type u} →
    (f : (i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h) →
    (init : α 0 (Nat.zero_le n)) → α n (Nat.le_refl n) :=
  Nat.rec (motive := fun n => {α : (i : Nat) → Nat.le i n → Type u} →
    ((i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h) →
    α 0 (Nat.zero_le n) → α n (Nat.le_refl n))
    (fun {_} _ a => a)
    (fun k ih {α} f a => f k (Nat.lt_succ_self k)
      (@ih (fun i h => α i (Nat.le_step h)) (fun i h => f i (Nat.lt_succ_of_lt h)) a)) n

end

private abbrev Cursor (n : Nat) (α : (i : Nat) → Nat.le i n → Type u) :=
  PSigma (fun j : Fin n.succ => α j.val (Nat.le_of_succ_le_succ j.isLt))

private def retreat {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (s : Cursor n α) : Cursor n α :=
  let i := s.1.val
  have hi := Nat.le_of_succ_le_succ s.1.isLt
  have hpred := Nat.le_trans (Nat.pred_le i) hi
  let shift {j k : Nat} (w : Eq j k) {h : Nat.le j n} (a : α j h) (hk : Nat.le k n) : α k hk :=
    Eq.rec (motive := fun t _ => (ht : Nat.le t n) → α t ht) (fun _ => a) w hk
  PSigma.mk (Fin.mk (Nat.sub i 1) (Nat.succ_le_succ hpred)) (
    @dite _ (Eq i 0) (Nat.decEq i 0)
      (fun w => shift (w.trans (congrArg Nat.pred w).symm) s.2 hpred)
      (fun nz =>
        have w := Nat.succ_pred_eq_of_ne_zero nz
        have lt := Eq.subst (motive := fun k => Nat.le k n) w.symm hi
        f (Nat.sub i 1) lt (shift w.symm s.2 lt)))

private def finish {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (s : Cursor n α) : α 0 (Nat.zero_le _) :=
  let hi := Nat.le_of_succ_le_succ s.1.isLt
  reverseSpec s.1.val (α := fun i h => α i (Nat.le_trans h hi)) (fun i h => f i (Nat.lt_of_lt_of_le h hi)) s.2

private theorem finishRetreat {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (s : Cursor n α) : Eq (finish f (retreat f s)) (finish f s) :=
  Nat.casesOn (motive := fun j => ∀ (h : Nat.le j n) (a : α j h),
    let t : Cursor n α := PSigma.mk (Fin.mk j (Nat.succ_le_succ h)) a
    Eq (finish f (retreat f t)) (finish f t))
    s.1.val (fun _ _ => rfl) (fun _ _ _ => rfl) (Nat.le_of_succ_le_succ s.1.isLt) s.2

private theorem finishLoop {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (j : Nat) (h : Nat.le j n) (s : Cursor n α) :
    Eq (finish f (foldTR.loop n (fun _ _ => retreat f) j h s)) (finish f s) :=
  Nat.rec (motive := fun j => ∀ (h : Nat.le j n) (s : Cursor n α),
    Eq (finish f (foldTR.loop n (fun _ _ => retreat f) j h s)) (finish f s))
    (fun _ _ => rfl)
    (fun _ ih hk t => (ih (Nat.le_of_succ_le hk) (retreat f t)).trans (finishRetreat f t)) j h s

end Omega.Nat
section
attribute [local csimp] Omega.Nat.rec_eq_recCompiled
port_alternative_definition Nat.dfoldRev from OmegaChecks.InitPort.Alternatives.NatFold
end

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.dfoldRev

namespace Omega.Nat
private theorem reverseCorrect (n : Nat) {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (init : α n (Nat.le_refl n)) : Eq (dfoldRev n f init) (reverseSpec n f init) :=
  finishLoop f n (Nat.le_refl _) (PSigma.mk (Fin.mk n (Nat.lt_succ_self n)) init)

public def dfold (n : Nat) {α : (i : Nat) → (h : autoParam (Nat.le i n) dfold._auto_1) → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h)
    (init : α 0 (Nat.zero_le n)) : α n (Nat.le_refl n) :=
  dfoldRev n (α := fun i h => α i h → α n (Nat.le_refl n))
    (fun i h rest a => rest (f i h a)) (fun a => a) init

private theorem continueFold (n : Nat) {α : (i : Nat) → Nat.le i n → Type u} {β : Type v}
    (f : (i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h)
    (g : α n (Nat.le_refl n) → β) (a : α 0 (Nat.zero_le n)) :
    Eq (reverseSpec n (α := fun i h => α i h → β) (fun i h rest x => rest (f i h x)) g a)
      (g (forwardSpec n f a)) :=
  Nat.rec (motive := fun n => ∀ {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h)
    (g : α n (Nat.le_refl n) → β) (a : α 0 (Nat.zero_le n)),
    Eq (reverseSpec n (α := fun i h => α i h → β) (fun i h rest x => rest (f i h x)) g a)
      (g (forwardSpec n f a)))
    (fun {_} _ _ _ => rfl)
    (fun k ih {α} f g a => @ih (fun i h => α i (Nat.le_step h))
      (fun i h => f i (Nat.lt_succ_of_lt h)) (fun x => g (f k (Nat.lt_succ_self _) x)) a) n f g a

private theorem forwardCorrect (n : Nat) {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i (Nat.le_of_lt h) → α i.succ h)
    (init : α 0 (Nat.zero_le n)) : Eq (dfold n f init) (forwardSpec n f init) :=
  (congrArg (fun g => g init) (reverseCorrect n (α := fun i h => α i h → α n (Nat.le_refl n))
    (fun i h rest x => rest (f i h x)) (fun a => a))).trans (continueFold n f (fun a => a) init)

private theorem depSucc {n : Nat} {α : (i : Nat) → Nat.le i n.succ → Type u}
    (f : (i : Nat) → (h : Nat.lt i n.succ) → α i (Nat.le_of_lt h) → α i.succ h)
    (init : α 0 (Nat.zero_le _)) :
    Eq (dfold n.succ f init) (f n (Nat.lt_succ_self _) (dfold n (α := fun i h => α i (Nat.le_step h))
      (fun i h => f i (Nat.lt_succ_of_lt h)) init)) :=
  (forwardCorrect n.succ f init).trans (congrArg (f n (Nat.lt_succ_self _))
    (forwardCorrect n (α := fun i h => α i (Nat.le_step h)) (fun i h => f i (Nat.lt_succ_of_lt h)) init).symm)

private theorem depRevSucc {n : Nat} {α : (i : Nat) → Nat.le i n.succ → Type u}
    (f : (i : Nat) → (h : Nat.lt i n.succ) → α i.succ h → α i (Nat.le_of_lt h))
    (init : α n.succ (Nat.le_refl _)) :
    Eq (dfoldRev n.succ f init) (dfoldRev n (α := fun i h => α i (Nat.le_step h))
      (fun i h => f i (Nat.lt_succ_of_lt h)) (f n (Nat.lt_succ_self _) init)) :=
  (reverseCorrect n.succ f init).trans
    (reverseCorrect n (α := fun i h => α i (Nat.le_step h)) (fun i h => f i (Nat.lt_succ_of_lt h)) _).symm

end Omega.Nat

port_definition Nat.fold_eq_finRange_foldl.match_1 with_native_code
port_proof Nat.fold_eq_finRange_foldl by_constructive_casts
port_proof Nat.foldRev_eq_finRange_foldr by_constructive_casts
port_proof Nat.any_eq_finRange_any by_constructive_casts
port_proof Nat.all_eq_finRange_all by_constructive_casts
port_proof Eq.congr_simp by_constructive_casts exposing_proof

port_definition Nat.dfold_zero._auto_1
port_definition Nat.dfold_succ._auto_3
port_definition Nat.dfold_congr._auto_1
port_definition Nat.dfold_add._auto_5
port_definition Nat.dfoldRev_zero._auto_1
port_definition Nat.dfoldRev_succ._auto_3
port_definition Nat.dfoldRev_congr._auto_1
port_definition Nat.dfoldRev_add._auto_5

namespace Omega.Nat

public theorem dfold_zero._proof_4 (i : Nat) (h : Nat.lt i 0) : Nat.le i 0 := Nat.le_of_lt h
public theorem dfold_zero._proof_5 (i : Nat) (h : Nat.lt i 0) : Nat.le i.succ 0 := h
public theorem dfold_zero._proof_7 : Nat.le 0 0 := Nat.zero_le 0
public theorem dfold_succ._proof_5 {n : Nat} (i : Nat) (h : Nat.lt i n.succ) : Nat.le i n.succ := Nat.le_of_lt h
public theorem dfold_succ._proof_6 {n : Nat} (i : Nat) (h : Nat.lt i n.succ) : Nat.le i.succ n.succ := h
public theorem dfold_succ._proof_8 {n : Nat} : Nat.le 0 n.succ := Nat.zero_le _
public theorem dfold_succ._proof_9 {n : Nat} (i : Nat) (h : Nat.le i n) : Nat.le i n.succ := Nat.le_step h
public theorem dfoldRev_succ._proof_6 {n : Nat} : Nat.le n.succ n.succ := Nat.le_refl _
public theorem dfold_congr._proof_4 {n m : Nat} (_ : Eq n m) (i : Nat) (h : Nat.lt i n) : Nat.le i n :=
  Nat.le_of_lt h
public theorem dfold_congr._proof_6 {n m : Nat} (_ : Eq n m) (i : Nat) (h : Nat.lt i n) : Nat.le i.succ n := h
public theorem dfold_congr._proof_8 {n m : Nat} (_ : Eq n m) : Nat.le 0 n := Nat.zero_le _
public theorem dfold_congr._proof_10 {n m : Nat} (w : Eq n m) (i : Nat) (h : Nat.le i m) : Nat.le i n :=
  Eq.subst (motive := fun k => Nat.le i k) w.symm h
public theorem dfoldRev_congr._proof_4 {n : Nat} : {m : Nat} → Nat.le n n := Nat.le_refl _
public theorem dfold_add._proof_8 {n m : Nat} (i : Nat) (h : Nat.lt i (Nat.add n m)) : Nat.le i (Nat.add n m) :=
  Nat.le_of_lt h
public theorem dfold_add._proof_10 {n m : Nat} (i : Nat) (h : Nat.lt i (Nat.add n m)) : Nat.le i.succ (Nat.add n m) := h
public theorem dfold_add._proof_12 {n m : Nat} : Nat.le 0 (Nat.add n m) := Nat.zero_le _
public theorem dfold_add._proof_14 {n m : Nat} (i : Nat) (h : Nat.le i m) : Nat.le (Nat.add n i) (Nat.add n m) :=
  Nat.add_le_add_left h n
public theorem dfold_add._proof_16 {n m : Nat} (i : Nat) (h : Nat.le i n) : Nat.le i (Nat.add n m) :=
  Nat.le_trans h (Nat.le_add_right _ _)
public theorem dfoldRev_add._proof_8 {n m : Nat} : Nat.le (Nat.add n m) (Nat.add n m) := Nat.le_refl _

end Omega.Nat

port_proof Nat.dfold_congr._proof_11 by_constructive_casts
port_private_declaration Nat.dfoldRev._proof_10 using fun _ _ h => Omega.Nat.le_step h
port_private_declaration Nat.dfoldRev._proof_11 using Omega.Nat.toNext
port_private_declaration Nat.dfoldRev._proof_12 using Omega.Nat.lt_succ_self
port_private_declaration Nat.dfoldRev.eq_2 using fun _ _ f init => Omega.Nat.depRevSucc f init
port_proof Nat.dfoldRev_congr._proof_5 by_constructive_casts
port_proof Nat.dfold_zero by_reflexivity
port_proof Nat.dfold_succ using Omega.Nat.depSucc
port_proof Nat.dfold_congr by_constructive_casts
namespace Omega.Nat
private abbrev SplitDependent.{u} (n m : Nat) := ∀ {α : (i : Nat) → Nat.le i (Nat.add n m) → Type u}
    (f : (i : Nat) → (h : Nat.lt i (Nat.add n m)) → α i (Nat.le_of_lt h) → α i.succ h)
    (a : α 0 (Nat.zero_le _)),
    Eq (dfold (Nat.add n m) f a)
      (dfold m (α := fun i h => α (Nat.add n i) (Nat.add_le_add_left h n))
        (fun i h => f (Nat.add n i) (Nat.add_lt_add_left h n))
        (dfold n (α := fun i h => α i (Nat.le_trans h (Nat.le_add_right n m)))
          (fun i h => f i (widenBound i h)) a))

private theorem splitDependent {n m : Nat} : SplitDependent n m :=
  Nat.rec (motive := SplitDependent n) (fun {_} _ _ => rfl) (fun k ih {α} f a =>
    (depSucc (n := Nat.add n k) f a).trans
      ((congrArg (f (Nat.add n k) (Nat.lt_succ_self _))
        (@ih (fun i h => α i (Nat.le_step h)) (fun i h => f i (Nat.lt_succ_of_lt h)) a)).trans
        (depSucc (n := k) (α := fun i h => α (Nat.add n i) (Nat.add_le_add_left h n))
          (fun i h => f (Nat.add n i) (Nat.add_lt_add_left h n)) _).symm)) m
end Omega.Nat

port_proof Nat.dfold_add using Omega.Nat.splitDependent
port_proof Nat.dfoldRev_zero by_reflexivity
port_proof Nat.dfoldRev_succ using Omega.Nat.depRevSucc
port_private_declaration Nat.dfoldRev._proof_1 using Omega.Nat.dfold_zero._proof_5
port_private_declaration Nat.dfoldRev._proof_2 using Omega.Nat.dfold_zero._proof_4
port_private_declaration Nat.dfoldRev._proof_6 using Omega.Nat.dfold_zero._proof_7
port_private_declaration Nat.dfoldRev._proof_7 using fun n => @Omega.Nat.dfold_succ._proof_6 n
port_private_declaration Nat.dfoldRev._proof_8 using fun n => @Omega.Nat.dfold_succ._proof_5 n
port_private_declaration Nat.dfoldRev._proof_9 using fun n => Omega.Nat.le_refl n.succ
port_private_declaration Nat.dfoldRev.match_1
namespace Omega.Nat
port_private_declaration Nat.dfoldRev.eq_def using fun n {α} f init =>
  @Nat.casesOn (fun k => ∀ {β : (i : Nat) → Nat.le i k → Type _}
    (step : (i : Nat) → (h : Nat.lt i k) → β i.succ h → β i (Nat.le_of_lt h))
    (last : β k (Nat.le_refl k)), Eq (dfoldRev k step last)
      (dfoldRev.match_1 (fun j {γ} _ _ => γ 0 (Nat.zero_le j)) k step last
        (fun _ _ x => x) (fun j γ g x => dfoldRev j (α := fun i h => γ i (Nat.le_step h))
          (fun i h => g i (Nat.lt_succ_of_lt h)) (g j (Nat.lt_succ_self j) x)))) n
    (fun {_} _ _ => rfl) (fun _ {_} step last => depRevSucc step last) α f init
end Omega.Nat
port_proof Nat.dfoldRev_congr by_constructive_casts
port_proof Nat.dfoldRev_add by_constructive_casts

/- The strict module exposes the twelve zero and successor equations and the
three Prod interval definitions for direct rewriting. The private eq_2 and
eq_def proofs of fold, foldRev, any, all and dfoldRev have the pinned kernel
types. In an import-all client, Lean still generates reserved equation names
from the strict bodies. Use the public *_succ theorems for successor rewriting.

ModuleSurface admits simp
theorem registrations only for Init.Data.Nat.Lcm and requires an exposed body
for simp unfolding. The pinned interval definitions seal their bodies.

The four finRange comparison theorems have grind equality registrations
upstream. The strict parser does not accept that attribute. dfoldRev_congr's
congr registration requires Lean.Meta.congrExtension correspondence.

The upstream specialize attributes on fold, foldRev, any, all, dfold and dfoldRev
require Lean.Compiler.specializeAttr correspondence. The three csimp rules
fold_eq_foldTR, any_eq_anyTR and all_eq_allTR require Lean.Compiler.CSimp.ext
correspondence. Each side already uses the same bounded loop here. -/

attribute [irreducible] Omega.Nat.fold Omega.Nat.foldRev Omega.Nat.foldTR Omega.Nat.any Omega.Nat.anyTR
  Omega.Nat.all Omega.Nat.allTR Omega.Nat.dfold Omega.Prod.foldI Omega.Prod.anyI Omega.Prod.allI

public section
namespace Nat
export _root_.Omega.Nat (fold foldTR fold_succ fold_zero fold_congr fold_add fold_eq_foldTR fold_eq_finRange_foldl
  foldRev foldRev_succ foldRev_zero foldRev_congr foldRev_add foldRev_eq_finRange_foldr
  any anyTR any_succ any_zero any_congr any_eq_anyTR any_eq_finRange_any
  all allTR all_succ all_zero all_congr all_eq_allTR all_eq_finRange_all
  dfold dfold_succ dfold_zero dfold_congr dfold_add dfoldRev dfoldRev_succ dfoldRev_zero dfoldRev_congr dfoldRev_add)
end Nat
namespace Omega.Eq
export _root_.Eq (congr_simp)
end Omega.Eq
