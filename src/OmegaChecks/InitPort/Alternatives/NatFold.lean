module
import all Init.Data.Nat.Fold

/-! Transport along equal indices while unfolding a dependent natural-number fold. -/

open Nat

namespace OmegaChecks.InitPort.Alternatives

/-- The kernel recursor computes both constructor equations of the compiled recursor. -/
public noncomputable def Nat.recCompiled : type_of% @_root_.Nat.recCompiled :=
  @_root_.Nat.rec

public def Nat.repeatTR : type_of% @_root_.Nat.repeatTR := @_root_.Nat.«repeat»

public def Nat.foldTR : type_of% @_root_.Nat.foldTR := @_root_.Nat.fold

public def Nat.anyTR : type_of% @_root_.Nat.anyTR := @_root_.Nat.any

public def Nat.allTR : type_of% @_root_.Nat.allTR := @_root_.Nat.all

public theorem Nat.dfoldCast_eq_dfoldCast_iff :
    type_of% (private_decl% @_root_.Nat.dfoldCast_eq_dfoldCast_iff) := by
  intros
  exact ⟨fun _ => Subsingleton.elim .., fun h => h ▸ rfl⟩

public theorem Nat.dfold_loop_succ :
    type_of% (private_decl% @_root_.Nat.dfold_loop_succ) := by
  intro n j α f a w
  induction j with
  | zero =>
    simp only [Nat.dfold.loop, Nat.sub_zero, Nat.dfoldCast_rfl]
    rfl
  | succ j ih =>
    rw [Nat.dfold.loop, ih _ (by omega)]
    congr 2
    simp only [Nat.succ_eq_add_one, Nat.dfoldCast_trans]
    rw [Nat.apply_dfoldCast (h := by omega) f]
    erw [Nat.dfoldCast_trans (h := by omega)]
    rfl

public theorem Nat.dfold_succ : type_of% @_root_.Nat.dfold_succ := by
  intro n α f init
  unfold Nat.dfold
  rw [_root_.Nat.dfold_loop_succ (w := Nat.le_refl _)]
  congr 2
  simp only [Nat.dfoldCast_trans]
  rfl

public theorem Nat.dfold.eq_1 : type_of% (private_decl% @_root_.Nat.dfold.eq_1) := by
  intro n
  induction n with
  | zero =>
    intro α f init
    exact _root_.Nat.dfold_zero f init
  | succ n ih =>
    intro α f init
    rw [_root_.Nat.dfold_succ, _root_.Nat.dfold_loop_succ (w := Nat.le_refl _)]
    apply congrArg (f n _)
    rw [ih, _root_.Nat.dfoldCast_trans]
    rfl

public theorem Nat.dfold_add : type_of% @_root_.Nat.dfold_add := by
  intro n m α f init
  induction m with
  | zero => rw [Nat.dfold_zero]; rfl
  | succ m ih =>
    simp only [Nat.add_succ, Nat.dfold_succ, ih, -eq_self]
    rfl

private noncomputable def reverseSpec (n : Nat) : {α : (i : Nat) → (h : autoParam (Nat.le i n) _root_.Nat.dfoldRev._auto_1) → Type u} →
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h)) →
    (init : α n (Nat.le_refl n)) → α 0 (Nat.zero_le n) :=
  Nat.rec (motive := fun n => {α : (i : Nat) → Nat.le i n → Type u} →
    ((i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h)) →
    α n (Nat.le_refl n) → α 0 (Nat.zero_le n))
    (fun {_} _ a => a)
    (fun k ih {α} f a => @ih (fun i h => α i (Nat.le_succ_of_le h))
      (fun i h => f i (Nat.lt_succ_of_lt h)) (f k (Nat.lt_succ_self k) a)) n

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

private noncomputable def finish {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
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

public noncomputable def Nat.dfoldRev (n : Nat) {α : (i : Nat) → (h : autoParam (Nat.le i n) _root_.Nat.dfoldRev._auto_1) → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (init : α n (Nat.le_refl n)) : α 0 (Nat.zero_le n) :=
  let s : Cursor n @α := PSigma.mk (Fin.mk n (Nat.lt_succ_self n)) init
  finish f (_root_.Nat.fold n (fun _ _ => retreat f) s)

private theorem preserveFinish {n : Nat} {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (m : Nat) (s : Cursor n α) : Eq (finish f (_root_.Nat.fold m (fun _ _ => retreat f) s)) (finish f s) := by
  induction m with
  | zero => rfl
  | succ k ih => rw [_root_.Nat.fold_succ, finishRetreat]; exact ih

private theorem reverseSpec_eq (n : Nat) {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (a : α n (Nat.le_refl n)) : Eq (reverseSpec n f a) (_root_.Nat.dfoldRev n f a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [_root_.Nat.dfoldRev_succ]
    exact ih (α := fun i h => α i (Nat.le_succ_of_le h)) (fun i h => f i (Nat.lt_succ_of_lt h)) _

public theorem dfoldRev_eq (n : Nat) {α : (i : Nat) → Nat.le i n → Type u}
    (f : (i : Nat) → (h : Nat.lt i n) → α i.succ h → α i (Nat.le_of_lt h))
    (a : α n (Nat.le_refl n)) : Eq (Nat.dfoldRev n f a) (_root_.Nat.dfoldRev n f a) :=
  (preserveFinish f n (PSigma.mk (Fin.mk n (Nat.lt_succ_self n)) a)).trans (reverseSpec_eq n f a)

end OmegaChecks.InitPort.Alternatives
