/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

noncomputable section

@[expose] public section

set_option linter.unusedVariables.funArgs false in
@[reducible] def optParam (α : Sort u) (default : α) : Sort u := α

@[reducible] def outParam (α : Sort u) : Sort u := α

@[reducible] def semiOutParam (α : Sort u) : Sort u := α

port_compiler_markers
port_kernel_naturals
attribute [macro_inline] dite
init_quot
port_quotient_interfaces
port_definition Quot.liftOn with_native_code

set_option genCtorIdx false

port_inductive Option
port_inductive List
port_native_records Prod

namespace Omega

inductive True : Prop where
  | intro


end Omega


namespace Omega

def False.elim {C : Sort u} (h : False) : C := False.casesOn (fun _ => C) h


end Omega

port_prop_record And

namespace Omega

inductive Or (a b : Prop) : Prop where
  | inl (h : a) : Or a b
  | inr (h : b) : Or a b


theorem Or.elim {a b c : Prop} (h : Or a b) (left : a → c) (right : b → c) : c :=
  Or.rec (motive := fun _ => c) left right h


end Omega

port_inductive Nat.le

namespace Omega
namespace Nat

protected def lt (n m : Nat) : Prop := Nat.le (succ n) m

theorem zero_le (n : Nat) : Nat.le zero n :=
  Nat.rec (motive := fun k => Nat.le zero k) Nat.le.refl (fun _ h => Nat.le.step h) n

theorem succ_le_succ {n m : Nat} : Nat.le n m → Nat.le (succ n) (succ m) := fun h =>
  Nat.le.rec (motive := fun k _ => Nat.le (succ n) (succ k)) Nat.le.refl
    (fun _ ih => Nat.le.step ih) h

private theorem weakenLeft {n m : Nat} (h : Nat.le (succ n) m) : Nat.le n m :=
  Nat.le.rec (motive := fun k _ => Nat.le n k) (Nat.le.step Nat.le.refl)
    (fun _ ih => Nat.le.step ih) h

theorem le_of_succ_le_succ {n m : Nat} : Nat.le (succ n) (succ m) → Nat.le n m := fun h =>
  Nat.le.rec (n := succ n) (motive := fun k _ => Nat.le n (pred k)) Nat.le.refl (fun evidence _ => weakenLeft evidence) h

theorem not_succ_le_zero (n : Nat) : Not (Nat.le (succ n) zero) := fun h =>
  Nat.le.rec (n := succ n) (motive := fun k _ => Nat.casesOn (motive := fun _ => Prop) k False (fun _ => True))
    True.intro (fun _ _ => True.intro) h

protected theorem le_refl (n : Nat) : Nat.le n n := Nat.le.refl

protected theorem le_trans {n m k : Nat} : Nat.le n m → Nat.le m k → Nat.le n k := fun h g =>
  Nat.le.rec (motive := fun k _ => Nat.le n k) h (fun _ ih => Nat.le.step ih) g

protected theorem le_antisymm {n m : Nat} (h₁ : Nat.le n m) (h₂ : Nat.le m n) : Eq n m :=
  (Nat.rec (motive := fun n => ∀ m, Nat.le n m → Nat.le m n → Eq n m)
    (fun m => Nat.rec (motive := fun m => Nat.le zero m → Nat.le m zero → Eq zero m)
      (fun _ _ => rfl) (fun k _ _ h => False.elim (not_succ_le_zero k h)) m)
    (fun n smaller m => Nat.rec (motive := fun m => Nat.le (succ n) m → Nat.le m (succ n) → Eq (succ n) m)
      (fun h _ => False.elim (not_succ_le_zero n h))
      (fun m _ h g => congrArg succ (smaller m (le_of_succ_le_succ h) (le_of_succ_le_succ g))) m) n) m h₁ h₂

theorem succ_sub_succ_eq_sub (n m : Nat) : Eq (Nat.sub (succ n) (succ m)) (Nat.sub n m) :=
  Nat.rec (motive := fun i => Eq (pred (Nat.sub (succ n) i)) (Nat.sub n i))
    rfl (fun _ h => congrArg pred h) m

end Nat

inductive Empty : Type

set_option bootstrap.inductiveCheckResultingUniverse false in
inductive PEmpty : Sort u where

set_option linter.defProp false in
@[match_pattern] protected def HEq.rfl {α : Sort u} {a : α} : HEq a a := HEq.refl a


theorem id_eq (a : α) : Eq (id a) a := Omega.rfl

def Function.comp {α : Sort u} {β : Sort v} {δ : Sort w}
    (f : β → δ) (g : α → β) : α → δ := fun x => f (g x)

def Function.const {α : Sort u} (β : Sort v) (a : α) : β → α := fun _ => a

end Omega


namespace Omega

theorem Or.intro_left (b : Prop) (h : a) : Or a b := Or.inl h

theorem Or.intro_right (a : Prop) (h : b) : Or a b := Or.inr h

theorem Or.resolve_left (h : Or a b) (na : Not a) : b := h.elim (fun ha => absurd ha na) id

theorem Or.resolve_right (h : Or a b) (nb : Not b) : a := h.elim id (fun hb => absurd hb nb)

theorem Or.neg_resolve_left (h : Or (Not a) b) (ha : a) : b := h.elim (absurd ha) id

theorem Or.neg_resolve_right (h : Or a (Not b)) (nb : b) : a := h.elim id (absurd nb)

class inductive Nonempty (α : Sort u) : Prop where
  | intro (val : α) : Nonempty α


protected theorem Nonempty.elim {α : Sort u} {p : Prop} (h₁ : Nonempty α) (h₂ : α → p) : p :=
  Nonempty.rec (motive := fun _ => p) h₂ h₁

set_option checkBinderAnnotations false in
abbrev inferInstance {α : Sort u} [i : α] : α := i

set_option checkBinderAnnotations false in
abbrev «inferInstanceAs» (α : Sort u) [i : α] : α := i

set_option linter.unusedVariables.funArgs false in
@[reducible] def namedPattern {α : Sort u} (x a : α) (h : Eq x a) : α := a


end Omega


namespace Omega




end Omega


namespace Omega


protected def Bool.dcond {α : Sort u} (c : Bool)
    (x : Eq c true → α) (y : Eq c false → α) : α :=
  Bool.rec (motive := fun b => (Eq b true → α) → (Eq b false → α) → α)
    (fun _ no => no Omega.rfl) (fun yes _ => yes Omega.rfl) c x y

def Bool.or (x y : Bool) : Bool := Bool.casesOn x y true

def Bool.and (x y : Bool) : Bool := Bool.casesOn x false y

def Bool.not (x : Bool) : Bool := Bool.casesOn x true false

def Bool.Internal.or (x y : Bool) : Bool := Bool.or x y

def Bool.Internal.and (x y : Bool) : Bool := Bool.and x y

def Bool.Internal.not : Bool → Bool := Bool.not

theorem Bool.and_eq_internalAnd : Eq Bool.and Bool.Internal.and := Omega.rfl

theorem Bool.or_eq_internalOr : Eq Bool.or Bool.Internal.or := Omega.rfl

theorem Bool.not_eq_internalNot : Eq Bool.not Bool.Internal.not := Omega.rfl

open Bool (or and not)

def Bool.beq (a b : Bool) : Bool := Bool.casesOn b (Bool.not a) a

theorem Bool.eq_false_of_ne_true : {b : Bool} → Not (Eq b true) → Eq b false :=
  fun {b} => Bool.rec (motive := fun b => Not (Eq b true) → Eq b false)
    (fun _ => Omega.rfl) (fun h => False.elim (h Omega.rfl)) b

theorem Bool.eq_true_of_ne_false : {b : Bool} → Not (Eq b false) → Eq b true :=
  fun {b} => Bool.rec (motive := fun b => Not (Eq b false) → Eq b true)
    (fun h => False.elim (h Omega.rfl)) (fun _ => Omega.rfl) b

theorem Bool.ne_false_of_eq_true : {b : Bool} → Eq b true → Not (Eq b false) :=
  fun h g => Eq.subst (motive := Bool.rec (motive := fun _ => Prop) True False) (g.symm.trans h) True.intro

theorem Bool.ne_true_of_eq_false : {b : Bool} → Eq b false → Not (Eq b true) :=
  fun h g => Bool.ne_false_of_eq_true g h

end Omega

namespace Omega

/-- A computation with access to a read-only environment. -/
def ReaderT (ρ : Type u) (m : Type u → Type v) (α : Type u) : Type (max u v) := ρ → m α

def ReaderT.mk {ρ : Type u} {m : Type u → Type v} {α : Type u} (x : ρ → m α) : ReaderT ρ m α := x

def ReaderT.run {ρ : Type u} {m : Type u → Type v} {α : Type u} (x : ReaderT ρ m α) (r : ρ) : m α :=
  x r

protected def ReaderT.adapt {ρ : Type u} {m : Type u → Type v} {ρ' α : Type u}
    (f : ρ' → ρ) : ReaderT ρ m α → ReaderT ρ' m α := fun x r => x (f r)

end Omega

namespace Omega.Option

protected def map {α : Type _} {β : Type _} (f : α → β) : Option α → Option β :=
  fun x => Option.casesOn (motive := fun _ => Option β) x none (fun a => some (f a))

def getD {α : Type _} (opt : Option α) (dflt : α) : α :=
  Option.casesOn (motive := fun _ => α) opt dflt (fun a => a)

end Omega.Option

namespace Omega.Nat

protected theorem lt_irrefl (n : Nat) : Not (Nat.lt n n) :=
  Nat.rec (motive := fun k => Not (Nat.lt k k)) (not_succ_le_zero zero)
    (fun _ ih h => ih (le_of_succ_le_succ h)) n

theorem le_of_ble_eq_true {n m : Nat} (h : Eq (Nat.ble n m) Bool.true) : Nat.le n m :=
  Nat.rec (motive := fun n => ∀ m, Eq (Nat.ble n m) Bool.true → Nat.le n m)
    (fun m _ => zero_le m)
    (fun n ih m => Nat.rec (motive := fun m => Eq (Nat.ble (succ n) m) Bool.true → Nat.le (succ n) m)
      (fun e => False.elim (Bool.ne_true_of_eq_false Omega.rfl e))
      (fun k _ e => succ_le_succ (ih k e)) m) n m h

theorem ble_eq_true_of_le {n m : Nat} (h : Nat.le n m) : Eq (Nat.ble n m) Bool.true :=
  Nat.rec (motive := fun n => ∀ m, Nat.le n m → Eq (Nat.ble n m) Bool.true)
    (fun _ _ => Omega.rfl)
    (fun n ih m => Nat.rec (motive := fun m => Nat.le (succ n) m → Eq (Nat.ble (succ n) m) Bool.true)
      (fun e => False.elim (not_succ_le_zero n e)) (fun k _ e => ih k (le_of_succ_le_succ e)) m) n m h

/-- Subtract a positive divisor at most once per remaining fuel unit. -/
@[extern "lean_nat_div", no_expose] protected noncomputable def _root_.Nat.div (x y : @& Nat) : Nat :=
  Nat.rec zero (fun d _ =>
    Nat.rec (motive := fun _ => Nat → Nat) (fun _ => zero)
      (fun _ previous n => Bool.rec zero (succ (previous (Nat.sub n (succ d)))) (Nat.ble (succ d) n))
      (succ x) x) y

port_kernel_division_code Nat.div

export _root_.Nat (div)

private def remainder (d fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => zero)
    (fun _ previous n => Bool.rec n (previous (Nat.sub n (succ d))) (Nat.ble (succ d) n)) fuel n

attribute [irreducible] Nat.div

end Omega.Nat


port_definition List.below
port_definition List.brecOn.go
port_definition List.brecOn

namespace Omega.List

@[instance_reducible] def length {α : Type _} : List α → Nat := fun xs =>
  List.brecOn (motive := fun _ : List α => Nat) xs (fun ys below =>
    List.casesOn (motive := fun ys => List.below (motive := fun _ : List α => Nat) ys → Nat)
      ys (fun _ => Nat.zero) (fun _ _ prior => Nat.succ prior.fst) below)

@[implicit_reducible] protected def append {α : Type _} : (xs ys : List α) → List α := fun xs ys =>
  List.brecOn (motive := fun _ : List α => List α → List α) xs (fun l prior ys =>
    List.casesOn (motive := fun l =>
        List.below (motive := fun _ : List α => List α → List α) l → List α)
      l (fun _ => ys) (fun a _ prev => cons a (prev.fst ys)) prior) ys

@[implicit_reducible] def concat {α : Type u} : List α → α → List α := fun l b =>
  List.brecOn (motive := fun _ : List α => α → List α) l (fun xs below b =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List α => α → List α) xs → List α)
      xs (fun _ => cons b nil) (fun a _ prior => cons a (prior.fst b)) below) b

@[implicit_reducible] def map {α : Type _} {β : Type _} (f : α → β) (l : List α) : List β :=
  List.brecOn (motive := fun _ : List α => List β) l (fun xs below =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List α => List β) xs → List β)
      xs (fun _ => nil) (fun a _ prior => cons (f a) prior.fst) below)

def foldl {α : Type u} {β : Type v} (f : α → β → α) : (init : α) → List β → α := fun init l =>
  List.brecOn (motive := fun _ : List β => α → α) l (fun xs below acc =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List β => α → α) xs → α)
      xs (fun _ => acc) (fun b _ prior => prior.fst (f acc b)) below) init

def lengthTRAux {α : Type _} : List α → Nat → Nat := fun xs n =>
  List.brecOn (motive := fun _ : List α => Nat → Nat) xs (fun ys below acc =>
    List.casesOn (motive := fun ys => List.below (motive := fun _ : List α => Nat → Nat) ys → Nat)
      ys (fun _ => acc) (fun _ _ prior => prior.fst (Nat.succ acc)) below) n

@[no_expose] def lengthTR {α : Type _} (as : List α) : Nat := length as
attribute [irreducible] lengthTR

@[implicit_reducible] def flatten {α : Type _} : List (List α) → List α := fun l =>
  List.brecOn (motive := fun _ : List (List α) => List α) l (fun xs below =>
    List.casesOn (motive := fun xs => List.below (motive := fun _ : List (List α) => List α) xs → List α)
      xs (fun _ => nil) (fun head _ prior => List.append head prior.fst) below)

end Omega.List

port_native_records Inhabited
port_proof instNonemptyOfInhabited by_constructive_casts
attribute [local instance] Omega.instNonemptyOfInhabited

port_definition List.concat.match_1 with_native_code
port_structural_code List.concat on_arg 2

port_inductive LE
port_definition LE.le
port_inductive LT
port_definition LT.lt

port_definition Decidable.isFalse
port_definition Decidable.isTrue
port_definition ite


namespace Omega

theorem instDecidableAnd._proof_1 {p q : Prop} [dp : Decidable p] [dq : Decidable q] :
    Bool.Reflects (Bool.and (@Decidable.decide p dp) (@Decidable.decide q dq)) (And p q) :=
  have reflect : ∀ a b : Bool, Bool.Reflects a p → Bool.Reflects b q → Bool.Reflects (Bool.and a b) (And p q) :=
    fun a => Bool.casesOn (motive := fun a => ∀ b : Bool, Bool.Reflects a p → Bool.Reflects b q →
        Bool.Reflects (Bool.and a b) (And p q)) a
      (fun _ hp _ both => hp (And.left both))
      (fun b => Bool.casesOn (motive := fun b => p → Bool.Reflects b q → Bool.Reflects b (And p q))
        b (fun _ hq both => hq (And.right both)) And.intro)
  reflect _ _ (@Decidable.reflects_decide p dp) (@Decidable.reflects_decide q dq)

@[local instance, instance_reducible] def instDecidableAnd {p q : Prop} [dp : Decidable p] [dq : Decidable q] : Decidable (And p q) :=
  Decidable.intro (Bool.and (@Decidable.decide p dp) (@Decidable.decide q dq)) instDecidableAnd._proof_1

end Omega

port_definition instDecidableOr.match_3 with_native_code
port_definition instDecidableOr.match_1 with_native_code
port_proof instDecidableOr._proof_1
port_definition instDecidableOr with_native_code
attribute [local instance] Omega.instDecidableOr

port_definition instDecidableNot.match_1 with_native_code
port_proof instDecidableNot._proof_1
port_definition instDecidableNot with_native_code
attribute [local instance] Omega.instDecidableNot

port_native_records BEq
port_definition DecidableEq

namespace Omega

public theorem Bool.decEq._proof_1 (a b : Bool) : Bool.Reflects (Bool.beq a b) (Eq a b) :=
  Bool.casesOn (motive := fun a => Bool.Reflects (Bool.beq a b) (Eq a b)) a
    (Bool.casesOn (motive := fun b => Bool.Reflects (Bool.beq Bool.false b) (Eq Bool.false b)) b
      Omega.rfl (Bool.ne_true_of_eq_false Omega.rfl))
    (Bool.casesOn (motive := fun b => Bool.Reflects (Bool.beq Bool.true b) (Eq Bool.true b)) b
      (Bool.ne_false_of_eq_true Omega.rfl) Omega.rfl)

end Omega

port_definition Bool.decEq with_native_code
port_definition instDecidableEqBool with_native_code
attribute [local instance] Omega.instDecidableEqBool

port_definition instBEqOfDecidableEq with_native_code
attribute [local instance 500] Omega.instBEqOfDecidableEq

port_native_records Trans
port_definition instTransEq with_native_code
port_definition instTransEq_1 with_native_code

attribute [local instance] _root_.instOfNatNat
attribute [local instance] Omega.instTransEq Omega.instTransEq_1 _root_.instHAdd

port_inductive Append
port_definition Append.append
port_inductive HAppend
port_definition HAppend.hAppend
port_definition instHAppendOfAppend

port_native_records Mul, Div, Inv, Mod, Pow, NatPow, HomogeneousPow, SMul
port_native_records HMul, HDiv, HMod, HPow, HSMul
port_definition instHMul with_native_code
port_definition instHPow with_native_code
port_definition instPowNat with_native_code
attribute [local instance] Omega.instHMul Omega.instHPow Omega.instPowNat Omega.instHAppendOfAppend

namespace Omega
attribute [local instance] _root_.instAddNat
port_definition instMulNat with_native_code
port_definition instNatPowNat with_native_code
attribute [local instance] Omega.instMulNat Omega.instNatPowNat

port_definition instDecidableEqNat with_native_code
attribute [local instance] Omega.instDecidableEqNat

@[local instance, instance_reducible] def instLENat : LE Nat := LE.mk Nat.le
@[local instance, instance_reducible] def instLTNat : LT Nat := LT.mk Nat.lt

@[local instance, instance_reducible] def Nat.decLe (n m : Nat) : Decidable (@LE.le Nat instLENat n m) :=
  Decidable.intro (Nat.ble n m)
    (Bool.casesOn (motive := fun b => Eq (Nat.ble n m) b → Bool.Reflects b (Nat.le n m)) (Nat.ble n m)
      (fun e h => Bool.ne_false_of_eq_true (Nat.ble_eq_true_of_le h) e) Nat.le_of_ble_eq_true Omega.rfl)

@[local instance, instance_reducible] def Nat.decLt (n m : Nat) : Decidable (@LT.lt Nat instLTNat n m) := Nat.decLe (Nat.succ n) m

end Omega

port_native_records Array
port_definition List.toArray
port_definition Array.push with_native_code
port_definition Array.emptyWithCapacity with_native_code
port_definition Array.mkEmpty

namespace Omega
def Array.empty {α : Type u} : Array α := Array.emptyWithCapacity Nat.zero
end Omega

port_native_records Sub, HSub
port_definition instHSub with_native_code
port_definition instSubNat with_native_code

end
end

attribute [local instance] Omega.instLENat Omega.instLTNat Omega.Nat.decLe Omega.Nat.decLt Omega.instDecidableAnd

-- Lean's pattern elaborator uses these root names for patterns, cases and argument-free branches.

port_native_records Neg, Dvd
port_native_records Zero, One
port_native_records OrElse, AndThen, AndOp, XorOp, OrOp, Complement, ShiftLeft, ShiftRight
port_native_records HOrElse, HAndThen, HAnd, HXor, HOr, HShiftLeft, HShiftRight

port_definition instHDiv with_native_code
port_definition instHMod with_native_code
port_definition instHSMul with_native_code
port_definition instHOrElseOfOrElse with_native_code
port_definition instHAndThenOfAndThen with_native_code
port_definition instHAndOfAndOp with_native_code
port_definition instHXorOfXorOp with_native_code
port_definition instHOrOfOrOp with_native_code
port_definition instHShiftLeftOfShiftLeft with_native_code
port_definition instHShiftRightOfShiftRight with_native_code

port_native_records PLift, ULift, MProd
port_native_records Bind, Pure, Functor, Seq, SeqLeft, SeqRight
port_native_records MonadLift, MonadLiftT, MonadEval, MonadEvalT, MonadFunctor, MonadFunctorT
port_native_records MonadReader, MonadReaderOf, MonadWithReader, MonadWithReaderOf
port_native_records MonadState, MonadStateOf, MonadExcept, MonadExceptOf
port_inductive Except
port_inductive EStateM.Result
port_definition EStateM
port_native_records EStateM.Backtrackable
port_definition instInhabitedSort with_native_code
port_definition instInhabitedForall with_native_code
port_definition instInhabitedBool.default with_native_code
port_definition instInhabitedBool with_native_code
port_definition instInhabitedNat with_native_code
port_definition instInhabitedOption with_native_code
port_definition instInhabitedList with_native_code
port_definition instInhabitedULift with_native_code
port_definition instInhabitedReaderT with_native_code
port_definition instInhabitedExcept with_native_code
port_definition instMonadLiftT with_native_code
port_definition instMonadLiftTOfMonadLift with_native_code
port_definition instMonadEvalOfMonadLift with_native_code
port_definition instMonadEvalT with_native_code
port_definition instMonadEvalTOfMonadEval with_native_code
port_definition instMonadFunctorTOfMonadFunctor with_native_code
port_definition monadFunctorRefl with_native_code
port_definition throwThe with_native_code
port_definition tryCatchThe with_native_code
port_definition instMonadExceptOfMonadExceptOf with_native_code
port_definition readThe with_native_code
port_definition instMonadReaderOfMonadReaderOf with_native_code
port_definition liftM with_native_code
port_definition instMonadReaderOfOfMonadLift with_native_code
port_definition withTheReader with_native_code
port_definition instMonadWithReaderOfMonadWithReaderOf with_native_code
port_definition instMonadWithReaderOfOfMonadFunctor with_native_code
port_definition instMonadWithReaderOfReaderT with_native_code
port_definition getThe with_native_code
port_definition instMonadStateOfMonadStateOf with_native_code
port_definition instMonadStateOfOfMonadLift with_native_code
port_definition ReaderT.instMonadLift with_native_code
port_definition ReaderT.instMonadExceptOf with_native_code
port_definition ReaderT.instMonadFunctor with_native_code
port_definition EStateM.pure with_native_code
port_definition EStateM.set with_native_code
port_definition EStateM.get with_native_code
port_definition EStateM.modifyGet.match_1 with_native_code
port_definition EStateM.modifyGet with_native_code
port_definition EStateM.throw with_native_code
port_definition EStateM.run with_native_code
port_definition EStateM.dummyRestore with_native_code
port_definition EStateM.dummySave with_native_code
port_definition EStateM.nonBacktrackable with_native_code
port_definition EStateM.instInhabitedResult with_native_code
port_definition EStateM.instInhabited with_native_code
port_definition EStateM.instMonadStateOf with_native_code

port_native_records Applicative, Monad

port_definition instInhabitedForallOfMonad with_native_code
port_definition instInhabitedOfMonad with_native_code
port_proof instNonemptyOfMonad by_constructive_casts
port_definition ReaderT.read with_native_code
port_definition ReaderT.pure with_native_code
port_definition ReaderT.bind with_native_code
port_definition ReaderT.instFunctorOfMonad with_native_code
port_definition ReaderT.instApplicativeOfMonad with_native_code
port_definition ReaderT.instMonad with_native_code
port_definition instMonadReaderOfReaderTOfMonad with_native_code
port_definition EStateM.adaptExcept.match_1 with_native_code
port_definition EStateM.adaptExcept with_native_code
port_definition EStateM.bind.match_1 with_native_code
port_definition EStateM.bind with_native_code
port_definition EStateM.map with_native_code
port_definition EStateM.tryCatch.match_1 with_native_code
port_definition EStateM.tryCatch with_native_code
port_definition EStateM.orElse with_native_code
port_definition EStateM.seqRight with_native_code
port_definition EStateM.run' with_native_code
port_definition EStateM.instMonad with_native_code
port_definition EStateM.instMonadExceptOfOfBacktrackable with_native_code
port_definition EStateM.instOrElseOfBacktrackable with_native_code
port_definition MonadExcept.ofExcept.match_1 with_native_code
port_definition MonadExcept.ofExcept with_native_code
port_definition MonadExcept.orElse with_native_code
port_definition MonadExcept.instOrElse with_native_code

port_native_records Membership

port_native_records Subtype

port_constructor_eliminators Bool, Nat, Option, List, Except, EStateM.Result

port_native_records Min, Max
port_definition getModify with_native_code
port_definition modify with_native_code
port_definition modifyThe with_native_code
port_definition modifyGetThe with_native_code
port_definition Pi.instInhabited with_native_code
port_definition instSMulOfMul with_native_code
port_definition instPowOfHomogeneousPow with_native_code

port_definition NonemptyType with_native_code
port_definition instInhabitedNonemptyType with_native_code

port_definition DecidableRel
port_definition DecidableLT
port_definition DecidableLE
port_definition Option.noConfusionType
port_definition Option.noConfusion
port_definition Option.some.noConfusion

port_definition List.append.match_1 with_native_code
port_structural_code List.append on_arg 2
port_definition instDecidableEqList.match_1 with_native_code
port_structural_code List.map on_arg 4
port_structural_code List.flatten on_arg 2 using
  fun {α} xs => Omega.List.casesOn (motive := fun _ => Omega.List α) xs Omega.List.nil
    (fun head rest => Omega.List.append head (Omega.List.flatten rest))
port_definition List.flatMap with_native_code
port_definition List.foldl.match_1 with_native_code
port_structural_code List.foldl on_arg 5 using
  fun {α β} f acc xs => Omega.List.casesOn (motive := fun _ : Omega.List β => α) xs acc
    (fun x tail => Omega.List.foldl f (f acc x) tail)
port_definition List.lengthTRAux.match_1 with_native_code
port_structural_code List.lengthTRAux on_arg 2 using
  fun {α} xs acc => Omega.List.casesOn (motive := fun _ => Omega.Nat) xs acc
    (fun _ tail => Omega.List.lengthTRAux tail (Omega.Nat.succ acc))

namespace Omega.List

private theorem lengthTRAuxSucc {α : Type u} (xs : List α) (acc : Nat) :
    Eq (lengthTRAux xs acc.succ) (lengthTRAux xs acc).succ :=
  List.rec (motive := fun l => ∀ k : Nat, Eq (lengthTRAux l k.succ) (lengthTRAux l k).succ)
    (fun _ => Omega.rfl) (fun _ _ ih k => ih k.succ) xs acc

private theorem lengthCode {α : Type u} (xs : List α) : Eq (length xs) (lengthTRAux xs Nat.zero) :=
  List.rec (motive := fun l => Eq (length l) (lengthTRAux l Nat.zero)) Omega.rfl
    (fun _ tail ih => (congrArg Nat.succ ih).trans (lengthTRAuxSucc tail Nat.zero).symm) xs

end Omega.List

port_pointwise_code List.length using Omega.List.lengthCode

port_definition minOfLe with_native_code
port_definition maxOfLe with_native_code
port_definition instMinNat with_native_code
attribute [local instance] Omega.instMinNat Omega.instSubNat
port_definition Decidable.falseTrueCases with_native_code
namespace Omega

end Omega


port_definition Array.size with_native_code
port_definition Array.mkArray0 with_native_code
port_definition Array.mkArray1 with_native_code
port_definition Array.mkArray2 with_native_code
port_definition Array.mkArray3 with_native_code
port_definition Array.mkArray4 with_native_code
port_definition Array.mkArray5 with_native_code
port_definition Array.mkArray6 with_native_code
port_definition Array.mkArray7 with_native_code
port_definition Array.mkArray8 with_native_code

port_inductive Fin
port_definition Fin.val with_native_code
port_proof Fin.isLt
port_definition instLTFin with_native_code
port_definition instLEFin with_native_code
port_definition Fin.decLt with_native_code
port_definition Fin.decLe with_native_code
attribute [coe] Omega.Fin.val

port_native_records BitVec
port_definition BitVec.toNat with_native_code
port_definition BitVec.ofNatLT with_native_code
port_definition instLTBitVec with_native_code
port_definition instLEBitVec with_native_code
attribute [local instance] Omega.instLTBitVec Omega.instLEBitVec
port_proof instDecidableLtBitVec._proof_1
port_definition instDecidableLtBitVec with_native_code
port_proof instDecidableLeBitVec._proof_1
port_definition instDecidableLeBitVec with_native_code

port_proof Fin.eq_of_val_eq
port_proof Fin.val_eq_of_eq
port_definition instDecidableEqFin.match_1
port_proof instDecidableEqFin._proof_1
port_definition instDecidableEqFin with_native_code
port_definition BitVec.decEq.match_1
port_definition BitVec.noConfusionType
port_definition BitVec.noConfusion
port_proof BitVec.decEq._proof_1
port_definition BitVec.decEq with_native_code
port_definition instDecidableEqBitVec with_native_code

port_native_records UInt8
port_definition UInt8.decEq.match_1
port_definition UInt8.noConfusionType
port_definition UInt8.noConfusion
port_proof UInt8.decEq._proof_1
port_definition UInt8.decEq with_native_code
port_definition instDecidableEqUInt8 with_native_code
port_definition UInt8.lt
port_definition UInt8.le
port_definition instLTUInt8 with_native_code
port_proof UInt8.decLt._proof_1
port_definition UInt8.decLt with_native_code
port_definition instLEUInt8 with_native_code
port_proof UInt8.decLe._proof_1
port_definition UInt8.decLe with_native_code

port_native_records UInt16
port_definition UInt16.decEq.match_1
port_definition UInt16.noConfusionType
port_definition UInt16.noConfusion
port_proof UInt16.decEq._proof_1
port_definition UInt16.decEq with_native_code
port_definition instDecidableEqUInt16 with_native_code

port_native_records UInt32
port_definition UInt32.decEq.match_1
port_definition UInt32.noConfusionType
port_definition UInt32.noConfusion
port_proof UInt32.decEq._proof_1
port_definition UInt32.decEq with_native_code
port_definition instDecidableEqUInt32 with_native_code
port_definition UInt32.toNat with_native_code
port_definition instLTUInt32 with_native_code
port_proof UInt32.decLt._proof_1
port_definition UInt32.decLt with_native_code
port_definition instLEUInt32 with_native_code
port_proof UInt32.decLe._proof_1
port_definition UInt32.decLe with_native_code

port_native_records UInt64
port_definition UInt64.decEq.match_1
port_definition UInt64.noConfusionType
port_definition UInt64.noConfusion
port_proof UInt64.decEq._proof_1
port_definition UInt64.decEq with_native_code
port_definition instDecidableEqUInt64 with_native_code

port_definition instMinUInt32 with_native_code
port_definition instMaxUInt32 with_native_code
port_native_records ByteArray
port_definition ByteArray.emptyWithCapacity with_native_code
port_definition ByteArray.empty with_native_code
port_definition ByteArray.push.match_1 with_native_code
port_definition ByteArray.push with_native_code
port_definition ByteArray.size.match_1 with_native_code
port_definition ByteArray.size with_native_code
port_definition List.toByteArray.match_1 with_native_code
port_definition List.toByteArray.loop._f
port_definition List.toByteArray.loop
port_structural_code List.toByteArray.loop on_arg 1
port_definition List.toByteArray with_native_code

port_proof noConfusion_of_Nat
port_definition List.get.match_1 with_native_code
port_definition List.get._f
port_definition List.get
port_structural_code List.get on_arg 2
port_definition Array.getInternal with_native_code
port_definition Array.getD with_native_code
port_definition List.set.match_1 with_native_code
port_definition List.set._f
port_definition List.set
port_structural_code List.set on_arg 2
port_definition Array.appendCore.loop.match_1 with_native_code
port_definition Array.appendCore.loop._f
port_definition Array.appendCore.loop
port_structural_code Array.appendCore.loop on_arg 3
port_definition Array.appendCore with_native_code
port_definition Array.extract.loop._f
port_definition Array.extract.loop
port_structural_code Array.extract.loop on_arg 3
port_definition Array.extract with_native_code

port_definition List.beq.match_1 with_native_code
port_definition List.beq._f
port_definition List.beq
port_structural_code List.beq on_arg 3
port_definition List.hasDecEq.go.match_3
port_definition PLift.noConfusionType
port_definition PLift.noConfusion
port_definition PLift.up.noConfusion
port_definition ULift.noConfusionType
port_definition ULift.noConfusion
port_definition ULift.up.noConfusion
port_definition List.noConfusionType
port_definition List.noConfusion
port_definition List.hasDecEq.go.match_1
port_proof List.hasDecEq._proof_1
port_definition List.hasDecEq.go._f
port_proof List.hasDecEq.go
port_definition List.hasDecEq with_native_code
port_proof instDecidableEqList._proof_1
port_proof instDecidableEqList._proof_2
port_proof instDecidableEqList._proof_3
port_definition instDecidableEqList.match_5 with_native_code
port_definition decEq with_native_code
port_definition instDecidableEqList.match_3 with_native_code
port_proof instDecidableEqList._proof_4
port_proof instDecidableEqList._proof_5
port_proof instDecidableEqList._proof_6
port_definition instDecidableEqList with_native_code
port_definition List.instDecidableEqNil with_native_code
port_definition List.instDecidableNilEq with_native_code

port_definition Prod.noConfusionType
port_definition Prod.noConfusion
port_definition Prod.mk.noConfusion with_pinned_visibility
port_definition Subtype.noConfusionType
port_definition Subtype.noConfusion

port_proof Nat.lt_add_one
port_proof Nat.lt_succ_self
port_proof Nat.le_succ
port_proof Nat.pred_le
port_proof Nat.sub_le
port_proof Nat.lt_succ_of_le
port_proof Nat.sub_lt
port_proof Nat.lt_of_lt_of_le
port_proof Nat.div_rec_lemma
port_proof Nat.le_of_lt_succ
port_proof Nat.div_rec_fuel_lemma
port_definition Nat.div.go.match_1
port_definition Nat.modCore.go._f
port_definition Nat.modCore.go

namespace Omega.Nat

@[expose, irreducible] public protected noncomputable def modCore (x y : @& Nat) : Nat :=
  dite (LT.lt zero y) (fun hy => Nat.modCore.go y hy (succ x) x (Nat.lt_succ_self x)) (fun _ => x)

@[extern "lean_nat_mod", expose] public protected noncomputable def _root_.Nat.mod : @& Nat → @& Nat → Nat := fun x y =>
  Nat.casesOn x zero (fun k => ite (LE.le y (succ k)) (Nat.modCore (succ k) y) (succ k))

port_kernel_division_code Nat.mod

export _root_.Nat (mod)

private def modCoreGoImpl (y : Nat) (_ : LT.lt 0 y) (fuel x : Nat) (_ : LT.lt x fuel) : Nat := Nat.mod x y

attribute [implemented_by modCoreGoImpl] Nat.modCore.go
attribute [implemented_by _root_.Nat.mod] Nat.modCore

end Omega.Nat

port_definition GE.ge
port_definition Nat.eq_or_lt_of_le._f
port_proof Nat.eq_or_lt_of_le
port_proof Nat.le_succ_of_le
port_definition Nat.lt_or_ge._f
port_proof Nat.lt_or_ge
port_proof Nat.lt_of_not_le
port_proof Nat.not_lt_zero
port_proof Nat.modCoreGo_lt
port_proof Nat.modCore_lt

namespace Omega.Nat

public theorem mod_lt (x : Nat) {y : Nat} (hy : Nat.lt zero y) : Nat.lt (Nat.mod x y) y :=
  Nat.casesOn (motive := fun n => Nat.lt (Nat.mod n y) y) x hy (fun k =>
    let dec := Nat.decLe y (succ k)
    let check : (d : Decidable (LE.le y (succ k))) →
        Nat.lt (@ite Nat (LE.le y (succ k)) d (Nat.modCore (succ k) y) (succ k)) y :=
      fun d => Decidable.casesOn d fun p =>
        Bool.casesOn (motive := fun bit => (h : Bool.Reflects bit (LE.le y (succ k))) →
            Nat.lt (@ite Nat (LE.le y (succ k)) (Decidable.intro bit h) (Nat.modCore (succ k) y) (succ k)) y)
          p (fun h => Nat.lt_of_not_le h) (fun _ => Nat.modCore_lt hy)
    check dec)

end Omega.Nat

public section
namespace Bool
export _root_.Omega.Bool (and and_eq_internalAnd beq ctorElim ctorElimType ctorIdx dcond decEq eq_false_of_ne_true eq_true_of_ne_false ne_false_of_eq_true ne_true_of_eq_false not not_eq_internalNot or or_eq_internalOr)
end Bool
namespace Bool.false
export _root_.Omega.Bool.false (elim)
end Bool.false
namespace Bool.true
export _root_.Omega.Bool.true (elim)
end Bool.true
namespace Decidable
export _root_.Omega.Decidable (falseTrueCases isFalse isTrue)
end Decidable
namespace False
export _root_.Omega.False (elim)
end False
namespace HEq
export _root_.Omega.HEq (rfl)
end HEq
namespace Nat
export _root_.Omega.Nat (ble_eq_true_of_le ctorElim ctorElimType ctorIdx decLe decLt le le_antisymm le_of_ble_eq_true le_of_succ_le_succ le_refl le_trans lt lt_irrefl modCore modCore_lt mod_lt not_succ_le_zero succ_le_succ succ_sub_succ_eq_sub zero_le)
end Nat
namespace Nat.succ
export _root_.Omega.Nat.succ (elim)
end Nat.succ
namespace Nat.zero
export _root_.Omega.Nat.zero (elim)
end Nat.zero


port_definition GT.gt
port_proof Nat.lt_trans
port_proof decide_eq_false
port_proof of_decide_eq_true
port_proof Nat.brecOn.eq

public section
namespace Nat
export _root_.Omega.Nat (div_rec_fuel_lemma div_rec_lemma eq_or_lt_of_le le_of_lt_succ le_succ le_succ_of_le lt_add_one lt_of_lt_of_le lt_of_not_le lt_or_ge lt_succ_of_le lt_succ_self lt_trans modCoreGo_lt not_lt_zero pred_le sub_le sub_lt)
end Nat
namespace Nat.brecOn
export _root_.Omega.Nat.brecOn (eq)
end Nat.brecOn

port_definition Nat.isValidChar
port_definition UInt32.isValidChar
port_native_records Char, String.Pos.Raw
port_definition Char.ctorIdx
port_definition Char.noConfusionType
port_definition Char.noConfusion
port_definition Char.mk.noConfusion
port_definition String.Pos.Raw.ctorIdx
port_definition String.Pos.Raw.noConfusionType
port_definition String.Pos.Raw.noConfusion
port_definition String.Pos.Raw.mk.noConfusion
port_definition instDecidableEqRaw.match_3
port_definition instDecidableEqRaw.match_1
port_proof instDecidableEqRaw._proof_1
port_proof instDecidableEqRaw._proof_2
port_definition instDecidableEqRaw with_native_code with_pinned_visibility

port_proof Char.ext
port_proof Char.val_eq_of_eq
port_proof Char.ne_of_val_ne
port_proof Char.val_ne_of_ne
port_definition instDecidableEqChar.match_1
port_proof instDecidableEqChar._proof_1
port_definition instDecidableEqChar with_native_code
port_definition UInt8.size
port_definition UInt8.ofNatLT with_native_code with_pinned_visibility
port_proof instInhabitedUInt8._proof_1 by_constructive_casts
port_definition instInhabitedUInt8 with_native_code with_pinned_visibility
attribute [local instance] Omega.instInhabitedUInt8
attribute [local instance] Omega.instLTUInt8 Omega.instLEUInt8 Omega.UInt8.decLt Omega.UInt8.decLe
attribute [local instance] Omega.instLTUInt32 Omega.instLEUInt32 Omega.UInt32.decLt Omega.UInt32.decLe
port_definition UInt64.size
port_definition UInt64.ofNatLT with_native_code with_pinned_visibility
port_proof instInhabitedUInt64._proof_1 by_constructive_casts
port_definition instInhabitedUInt64 with_native_code with_pinned_visibility
attribute [local instance] Omega.instInhabitedUInt64

namespace Nat
export _root_.Omega.Nat (isValidChar)
end Nat

namespace Omega.System.Platform
@[extern "omega_word_System_Platform_getNumBits"] opaque getNumBits (_ : Unit) :
    Subtype (fun n : Nat => Or (Eq n 32) (Eq n 64)) :=
  Subtype.mk 64 (Or.inr Omega.rfl)
end Omega.System.Platform

port_definition System.Platform.numBits with_native_code
port_proof System.Platform.numBits_eq
port_definition UInt16.size
port_definition USize.size
port_native_records USize
port_definition UInt32.size
port_definition UInt32.ofNatLT with_native_code
port_proof Char.ofNatAux._private_1
port_definition Char.ofNatAux with_native_code
port_proof Char.ofNat._proof_1
port_proof Char.ofNat._proof_2
port_definition Char.ofNat with_native_code
port_proof Char.utf8Size._proof_1
port_proof Char.utf8Size._proof_2
port_proof Char.utf8Size._proof_3
port_definition Char.utf8Size with_native_code
attribute [match_pattern] Omega.Char.ofNat

port_proof Nat.zero_lt_succ
port_proof Nat.add_pos_right
port_proof Nat.mul_pos
port_proof Nat.pow_pos._f
port_proof Nat.pow_pos
port_definition Nat.instMod with_native_code
port_definition Nat.instDiv with_native_code

namespace Nat
export _root_.Omega.Nat (add_pos_right instDiv instMod mul_pos pow_pos zero_lt_succ)
end Nat
port_definition Fin.Internal.ofNat with_native_code
port_proof BitVec.ofNat._proof_1
port_definition BitVec.ofNat with_native_code
port_definition UInt8.ofNat with_native_code
port_definition String.utf8EncodeChar with_native_code
port_definition List.utf8Encode with_native_code
port_inductive ByteArray.IsValidUTF8
port_native_records String
port_proof String.ofList._proof_1
port_definition String.ofList with_native_code
port_inductive Lean.Name
port_definition Lean.Name.mkStr1 with_native_code
port_definition Lean.Name.mkStr2 with_native_code
port_definition Lean.SyntaxNodeKind
port_inductive Lean.ParserDescr
port_definition Lean.TrailingParserDescr

port_proof Nat.lt_of_le_of_lt
port_proof Nat.pred_le_pred
port_proof Nat.succ_pos

public section
namespace Nat
export _root_.Omega.Nat (lt_of_le_of_lt pred_le_pred succ_pos)
end Nat

port_definition DecidablePred by_constructive_casts
port_private_declaration decide_eq_true.match_1_1
port_proof decide_eq_true by_constructive_casts
port_private_declaration of_decide_eq_false.match_1_1
port_proof of_decide_eq_false by_constructive_casts
port_private_declaration Nat.lt_of_le_of_ne.match_1_1
port_proof Nat.lt_of_le_of_ne by_constructive_casts

namespace Nat
export _root_.Omega.Nat (lt_of_le_of_ne)
end Nat

port_definition panicCore with_native_code
port_definition panic
attribute [never_extract] Omega.panicCore Omega.panic

port_definition List.cons.noConfusion
port_proof List.brecOn.eq

port_native_records Substring.Raw
port_inductive Lean.SourceInfo
port_definition Lean.SourceInfo.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_inductive Lean.Syntax.Preresolved
namespace Omega.Lean
public inductive Syntax where
  | missing
  | node (info : SourceInfo) (kind : SyntaxNodeKind) (args : Omega.Array Syntax)
  | atom (info : SourceInfo) (val : Omega.String)
  | ident (info : SourceInfo) (rawVal : Omega.Substring.Raw) (val : Name) (preresolved : Omega.List Syntax.Preresolved)
end Omega.Lean
port_definition Lean.instInhabitedSyntax with_native_code
port_definition Lean.mkAtom with_native_code
port_definition String.utf8ByteSize with_native_code
port_definition String.rawEndPos with_native_code
port_definition String.toRawSubstring with_native_code
port_definition Lean.Name.mkStr4 with_native_code

port_definition Nat.succ.noConfusion
namespace Nat.succ
export _root_.Omega.Nat.succ (noConfusion)
end Nat.succ

namespace Omega
@[extern "omega_word_mixHash"] public opaque mixHash (u₁ u₂ : UInt64) : UInt64 :=
  UInt64.ofBitVec (BitVec.ofNat 64 0)
end Omega

port_native_records Hashable
namespace Omega
export Hashable (hash)
end Omega

namespace Omega
@[extern "omega_string_hash"] public protected opaque String.hash (s : @& String) : UInt64 :=
  instInhabitedUInt64.default
end Omega
port_definition instHashableString with_native_code keeping_private_names with_pinned_visibility

/- Init.Prelude.unsafeCast has no safe inhabitant at the official type.
At universe levels 0, 0 it sends True.intro to False by choosing the implicit
source True and target False. InitInventory.UnsafeCast.refuteSafeCast checks
this application against the pinned signature and replays the implication. -/

/- Classical.ofNonempty takes Nonempty α to an element of α at the same universe.
Passing the instance explicitly gives Classical.choice. See InitBoundaries.choiceFromOfNonempty. -/

namespace Omega.List.get

public theorem _proof_1 {α : Type u} (_ : α) (as : List α) (i : Nat)
    (h : Nat.lt (Nat.succ i) (Nat.succ (List.length as))) :
    Nat.le (Nat.succ i) (List.length as) := Nat.le_of_succ_le_succ h

end Omega.List.get

port_definition Lean.PrettyPrinter.UnexpandM
port_definition Lean.PrettyPrinter.Unexpander
port_definition Lean.Name.below
port_definition Lean.Name.brecOn.go
port_definition Lean.Name.brecOn
port_private_declaration Lean.Name.beq.match_1
port_definition String.decEq.match_3
port_definition String.decEq.match_1
port_proof String.decEq._proof_1 by_constructive_casts
port_proof String.decEq._proof_2 by_constructive_casts
port_definition String.decEq with_native_code
port_definition instDecidableEqString with_native_code
port_definition Lean.Name.beq._f
port_definition Lean.Name.beq
port_structural_code Lean.Name.beq on_arg 1
port_definition Lean.Name.instBEq with_native_code
port_private_declaration Lean.Syntax.getKind.match_1
port_definition Lean.Name.mkSimple
port_definition Lean.identKind
port_definition Lean.Syntax.getKind with_native_code
port_definition Lean.Syntax.isOfKind with_native_code
port_private_declaration Lean.Syntax.setKind.match_1
port_definition Lean.Syntax.getArg with_native_code
port_definition Lean.Syntax.getNumArgs
port_definition Lean.Syntax.isNodeOf
port_definition Lean.nullKind
port_definition Lean.Syntax.matchesNull with_native_code
port_definition Lean.SyntaxNodeKinds
port_native_records Lean.TSyntax
port_native_records Lean.MonadRef
port_private_declaration Lean.SourceInfo.fromRef.match_1
port_private_declaration Lean.SourceInfo.getPos?.match_1
port_definition Lean.SourceInfo.getPos?
/- The pinned partial queries expose an opaque zero-axiom kernel value.
Their runtime entries traverse strict child arrays and run the pinned position query at each node. -/
namespace Omega.Lean.Syntax
@[extern "omega_word_Lean_Syntax_getHeadInfo_x3f"]
public opaque getHeadInfo? (_ : Syntax) : Option SourceInfo := .none
end Omega.Lean.Syntax
port_definition Lean.Syntax.getHeadInfo
port_definition Lean.Syntax.getPos?
namespace Omega.Lean.Syntax
@[extern "omega_word_Lean_Syntax_getTailPos_x3f"]
public opaque getTailPos? (_ : Syntax) (canonicalOnly := Bool.false) : Option String.Pos.Raw := .none
end Omega.Lean.Syntax
port_definition Lean.SourceInfo.fromRef with_native_code
port_definition Lean.MonadRef.mkInfoFromRefPos with_native_code
port_definition Lean.MacroScope
port_native_records Lean.MonadQuotation
port_definition Lean.PrettyPrinter.instMonadQuotationUnexpandM with_native_code
port_definition Lean.Syntax.node3 with_native_code
port_definition Lean.Syntax.node2 with_native_code
port_definition Lean.Syntax.node1 with_native_code

port_definition NonemptyType.type with_native_code
port_definition Lean.instInhabitedName with_native_code

port_definition Array.get!Internal with_native_code
port_proof of_decide_eq_self_eq_true by_constructive_casts

/- unsafeCast
A safe implementation at this polymorphic cast type specializes to a proof of False. The pinned
implementation uses unsafe kernel reduction. See noSafeCastAtProp. -/

port_definition USize.ofNatLT with_native_code with_pinned_visibility
port_proof USize.size_eq by_constructive_rules

port_definition USize.noConfusionType keeping_private_names with_pinned_visibility
port_definition USize.noConfusion keeping_private_names with_pinned_visibility
port_proof USize.decEq.match_1 by_constructive_rules with_pinned_visibility
port_proof USize.decEq._proof_1 by_constructive_rules with_pinned_visibility
port_definition USize.decEq with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqUSize with_native_code keeping_private_names with_pinned_visibility
attribute [local instance] Omega.instDecidableEqUSize
port_private_declaration USize.size_pos.match_1_1 by_constructive_rules keeping_private_names
port_proof USize.size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_definition instInhabitedUSize with_native_code keeping_private_names with_pinned_visibility
attribute [local instance] Omega.instInhabitedUSize
attribute [local instance] Omega.instDecidableEqChar
port_definition instInhabitedRaw with_native_code keeping_private_names with_pinned_visibility

attribute [local instance] Omega.instInhabitedRaw
attribute [local instance] Omega.instDecidableEqRaw
port_definition instInhabitedRaw_1 with_native_code keeping_private_names with_pinned_visibility
attribute [local instance] Omega.instInhabitedRaw_1
attribute [local instance] Omega.Applicative.toFunctor
attribute [local instance] Omega.Applicative.toPure
attribute [local instance] Omega.Applicative.toSeq
attribute [local instance] Omega.Applicative.toSeqLeft
attribute [local instance] Omega.Applicative.toSeqRight
attribute [local instance] Omega.Monad.toApplicative
attribute [local instance] Omega.Monad.toBind
attribute [local instance] Omega.instNonemptyOfMonad
attribute [local instance] Omega.instMonadLiftTOfMonadLift
attribute [local instance] Omega.instMonadLiftT
attribute [local instance] Omega.ReaderT.instMonadLift
attribute [local instance] Omega.ReaderT.instMonad
attribute [local instance] Omega.instHashableString
attribute [local instance] Omega.Lean.instInhabitedSyntax

port_definition Fin.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition Fin.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility

port_definition UInt16.ofNatLT with_native_code keeping_private_names with_pinned_visibility
port_definition UInt16.ofBitVec.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition UInt8.ofBitVec.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition UInt32.ofBitVec.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition UInt64.ofBitVec.noConfusion with_native_code keeping_private_names with_pinned_visibility
port_definition USize.ofBitVec.noConfusion with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Name.mkStr3 with_native_code with_pinned_visibility

port_handle_model Lean.Macro.MethodsRefPointed
port_definition Lean.Macro.MethodsRef with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.defaultMaxRecDepth with_native_code
port_native_records Lean.Macro.Context
port_inductive Lean.Macro.Exception
port_inductive Lean.Macro.State
port_definition Lean.MacroM with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro with_native_code keeping_private_names with_pinned_visibility
port_native_records Lean.MacroScopesView
port_definition Lean.instInhabitedMacroScopesView with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.mkNum with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.mkStr with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.assembleParts.match_1 keeping_private_names
port_private_declaration Lean.assembleParts._f keeping_private_names
port_structural_code private Lean.assembleParts on_arg 1 keeping_private_names
port_private_declaration Lean.extractImported.match_1 keeping_private_names
port_private_declaration Lean.extractImported._f keeping_private_names
port_structural_code private Lean.extractImported on_arg 3 keeping_private_names
port_private_declaration Lean.extractMainModule._f keeping_private_names
port_structural_code private Lean.extractMainModule on_arg 2 keeping_private_names
port_private_declaration Lean.extractMacroScopesAux.match_1 keeping_private_names
port_private_declaration Lean.extractMacroScopesAux._f keeping_private_names
port_structural_code private Lean.extractMacroScopesAux on_arg 1 keeping_private_names
port_definition Lean.Name.hasMacroScopes.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.hasMacroScopes._f with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.hasMacroScopes keeping_private_names with_pinned_visibility
port_structural_code Lean.Name.hasMacroScopes on_arg 1 keeping_private_names
port_definition Lean.extractMacroScopes with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.appendCore.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.appendCore._f with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.appendCore keeping_private_names with_pinned_visibility
port_structural_code Lean.Name.appendCore on_arg 2 keeping_private_names
port_private_declaration Lean.MacroScopesView.review.match_1 keeping_private_names
port_definition Lean.MacroScopesView.review with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.addMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition String.toRawSubstring' with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.instMonadRefMacroM with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.State.macroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.State.traceMsgs with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Macro.State.expandedMacroDecls keeping_private_names
port_definition Lean.Macro.withFreshMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.instMonadQuotationMacroM with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.node4 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.node5 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.node6 with_native_code keeping_private_names with_pinned_visibility

port_definition Substring.Raw.bsize.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Substring.Raw.bsize with_native_code keeping_private_names with_pinned_visibility

/- Open original interfaces in Init.Prelude.

funext equates functions with pointwise equal values on every dependent fiber.
The pinned proof factors evaluation through the quotient by pointwise equality.
Pi.instNonempty combines the nonemptiness of every fiber into a nonempty dependent
function space. At Type-valued fibers its full statement is equivalent to the
propositional axiom of choice. For Prop-valued fibers it has the constructive
implementation PropositionalChoice.productsIntoProp. -/

port_definition Array.noConfusionType with_native_code keeping_private_names with_pinned_visibility
port_definition Array.noConfusion with_native_code keeping_private_names with_pinned_visibility

port_definition List.foldl._f with_native_code keeping_private_names with_pinned_visibility

port_definition Subtype.mk.noConfusion with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Name.ctorIdx with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Name.mkStr5 with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.TSyntaxArray with_native_code keeping_private_names with_pinned_visibility
port_syntax_array_conversion Lean.TSyntaxArray.raw
port_syntax_array_conversion Lean.TSyntaxArray.mk
port_native_records Lean.Syntax.TSepArray
port_private_declaration Lean.eraseMacroScopesAux.match_1 keeping_private_names
port_private_declaration Lean.eraseMacroScopesAux._f keeping_private_names
port_structural_code private Lean.eraseMacroScopesAux on_arg 1 keeping_private_names
port_definition Lean.Name.eraseMacroScopes with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Syntax.isIdent.match_1 keeping_private_names
port_definition Lean.Syntax.isIdent with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.getId with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.matchesIdent with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.node7 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.getArgs with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.reservedMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.throwError with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Syntax.setKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.mkAtomFrom with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.mkNode with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.mkNullNode with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.maxRecDepthErrorMessage with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.withIncRecDepth with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.replaceRef.match_1 keeping_private_names
port_definition Lean.replaceRef with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.withRef with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.throwErrorAt with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.numLitKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.getOptional? with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.nameLitKind with_native_code
port_definition Lean.strLitKind with_native_code
port_definition Lean.Macro.trace with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Syntax.node8 with_native_code keeping_private_names with_pinned_visibility

port_definition Lean.Name.append.match_1 keeping_private_names with_pinned_visibility
port_definition Lean.Name.append with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instAppendName with_native_code keeping_private_names with_pinned_visibility
attribute [local instance] Omega.Lean.instAppendName

port_native_records Lean.Syntax.SepArray
port_definition Lean.charLitKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.hexnumKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.scientificLitKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.hygieneInfoKind with_native_code keeping_private_names with_pinned_visibility

port_proof Lean.Name.brecOn.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Name.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Name.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.num.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.anonymous.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.str.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Name.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Name.str.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Name.num.noConfusion keeping_private_names with_pinned_visibility
port_private_declaration Lean.SourceInfo.getTrailing?.match_1 keeping_private_names
port_definition Lean.SourceInfo.getTrailing? with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.SourceInfo.getTrailingTailPos?.match_1 keeping_private_names
port_definition Lean.SourceInfo.getTailPos? with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.getTrailingTailPos? with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Syntax.isMissing.match_1 keeping_private_names
port_definition Lean.Syntax.isMissing with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.fieldIdxKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.groupKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.interpolatedStrKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.interpolatedStrLitKind with_native_code keeping_private_names with_pinned_visibility

port_native_records Lean.Macro.Methods
port_definition Lean.Macro.instInhabitedMethods.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.instInhabitedMethods with_native_code keeping_private_names with_pinned_visibility
port_handle_model Lean.Macro.mkMethods
port_definition Lean.Macro.instInhabitedMethodsRef with_native_code keeping_private_names with_pinned_visibility

namespace Omega.Lean.Macro

@[extern "omega_word_Lean_Macro_getMethods"]
public opaque getMethods : MacroM Methods := fun _ s => EStateM.Result.ok instInhabitedMethods.default s

end Omega.Lean.Macro

port_definition Lean.Macro.expandMacro? with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.getCurrNamespace with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.hasDecl with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.resolveNamespace with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.resolveGlobalName with_native_code keeping_private_names with_pinned_visibility

attribute [local instance] Omega.Lean.Macro.instInhabitedMethods
attribute [local instance] Omega.Lean.Macro.instInhabitedMethodsRef

port_definition Add.casesOn keeping_private_names with_pinned_visibility
port_definition Add.ctorIdx keeping_private_names with_pinned_visibility
port_definition Add.noConfusionType keeping_private_names with_pinned_visibility
port_definition Add.noConfusion keeping_private_names with_pinned_visibility
port_definition Add.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Add.recOn keeping_private_names with_pinned_visibility
port_definition AndOp.ctorIdx keeping_private_names with_pinned_visibility
port_definition AndOp.noConfusionType keeping_private_names with_pinned_visibility
port_definition AndOp.noConfusion keeping_private_names with_pinned_visibility
port_definition AndOp.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition AndThen.ctorIdx keeping_private_names with_pinned_visibility
port_definition AndThen.noConfusionType keeping_private_names with_pinned_visibility
port_definition AndThen.noConfusion keeping_private_names with_pinned_visibility
port_definition AndThen.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Append.ctorIdx keeping_private_names with_pinned_visibility
port_definition Append.noConfusionType keeping_private_names with_pinned_visibility
port_definition Append.noConfusion keeping_private_names with_pinned_visibility
port_definition Append.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Applicative.ctorIdx keeping_private_names with_pinned_visibility
port_definition Applicative.noConfusionType keeping_private_names with_pinned_visibility
port_definition Applicative.noConfusion keeping_private_names with_pinned_visibility
port_definition Applicative.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Array.ctorIdx keeping_private_names with_pinned_visibility
port_definition Array.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition BEq.noConfusionType keeping_private_names with_pinned_visibility
port_definition BEq.noConfusion keeping_private_names with_pinned_visibility
port_definition BEq.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Bind.ctorIdx keeping_private_names with_pinned_visibility
port_definition Bind.noConfusionType keeping_private_names with_pinned_visibility
port_definition Bind.noConfusion keeping_private_names with_pinned_visibility
port_definition Bind.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition BitVec.ctorIdx keeping_private_names with_pinned_visibility
port_definition BitVec.ofFin.noConfusion keeping_private_names with_pinned_visibility
port_definition Bool.Internal.and.match_1 keeping_private_names with_pinned_visibility
port_definition Bool.dcond.match_1 keeping_private_names with_pinned_visibility
port_definition Bool.decEq.match_1 keeping_private_names with_pinned_visibility
port_definition Bool.recOn keeping_private_names with_pinned_visibility
port_definition ByteArray.ctorIdx keeping_private_names with_pinned_visibility
port_definition ByteArray.noConfusionType keeping_private_names with_pinned_visibility
port_definition ByteArray.noConfusion keeping_private_names with_pinned_visibility
port_definition ByteArray.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Complement.ctorIdx keeping_private_names with_pinned_visibility
port_definition Complement.noConfusionType keeping_private_names with_pinned_visibility
port_definition Complement.noConfusion keeping_private_names with_pinned_visibility
port_definition Complement.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Decidable.noConfusionType keeping_private_names with_pinned_visibility
port_definition Decidable.noConfusion keeping_private_names with_pinned_visibility
port_definition Decidable.intro.noConfusion keeping_private_names with_pinned_visibility
port_definition Decidable.recOn keeping_private_names with_pinned_visibility
port_definition Div.ctorIdx keeping_private_names with_pinned_visibility
port_definition Div.noConfusionType keeping_private_names with_pinned_visibility
port_definition Div.noConfusion keeping_private_names with_pinned_visibility
port_definition Div.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Dvd.ctorIdx keeping_private_names with_pinned_visibility
port_definition Dvd.noConfusionType keeping_private_names with_pinned_visibility
port_definition Dvd.noConfusion keeping_private_names with_pinned_visibility
port_definition Dvd.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition EStateM.Backtrackable.ctorIdx keeping_private_names with_pinned_visibility
port_definition EStateM.Backtrackable.noConfusionType keeping_private_names with_pinned_visibility
port_definition EStateM.Backtrackable.noConfusion keeping_private_names with_pinned_visibility
port_definition EStateM.Backtrackable.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition EStateM.Result.noConfusionType keeping_private_names with_pinned_visibility
port_definition EStateM.Result.noConfusion keeping_private_names with_pinned_visibility
port_definition EStateM.Result.error.noConfusion keeping_private_names with_pinned_visibility
port_definition EStateM.Result.ok.noConfusion keeping_private_names with_pinned_visibility
port_definition Except.noConfusionType keeping_private_names with_pinned_visibility
port_definition Except.noConfusion keeping_private_names with_pinned_visibility
port_definition Except.error.noConfusion keeping_private_names with_pinned_visibility
port_definition Except.ok.noConfusion keeping_private_names with_pinned_visibility
port_definition False.recOn keeping_private_names with_pinned_visibility
port_definition Fin.ctorIdx keeping_private_names with_pinned_visibility
port_definition Functor.ctorIdx keeping_private_names with_pinned_visibility
port_definition Functor.noConfusionType keeping_private_names with_pinned_visibility
port_definition Functor.noConfusion keeping_private_names with_pinned_visibility
port_definition Functor.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HAdd.casesOn keeping_private_names with_pinned_visibility
port_definition HAdd.ctorIdx keeping_private_names with_pinned_visibility
port_definition HAdd.noConfusionType keeping_private_names with_pinned_visibility
port_definition HAdd.noConfusion keeping_private_names with_pinned_visibility
port_definition HAdd.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HAdd.recOn keeping_private_names with_pinned_visibility
port_definition HAnd.ctorIdx keeping_private_names with_pinned_visibility
port_definition HAnd.noConfusionType keeping_private_names with_pinned_visibility
port_definition HAnd.noConfusion keeping_private_names with_pinned_visibility
port_definition HAnd.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HAndThen.ctorIdx keeping_private_names with_pinned_visibility
port_definition HAndThen.noConfusionType keeping_private_names with_pinned_visibility
port_definition HAndThen.noConfusion keeping_private_names with_pinned_visibility
port_definition HAndThen.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HAppend.ctorIdx keeping_private_names with_pinned_visibility
port_definition HAppend.noConfusionType keeping_private_names with_pinned_visibility
port_definition HAppend.noConfusion keeping_private_names with_pinned_visibility
port_definition HAppend.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HDiv.ctorIdx keeping_private_names with_pinned_visibility
port_definition HDiv.noConfusionType keeping_private_names with_pinned_visibility
port_definition HDiv.noConfusion keeping_private_names with_pinned_visibility
port_definition HDiv.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HEq.recOn keeping_private_names with_pinned_visibility
port_definition HMod.ctorIdx keeping_private_names with_pinned_visibility
port_definition HMod.noConfusionType keeping_private_names with_pinned_visibility
port_definition HMod.noConfusion keeping_private_names with_pinned_visibility
port_definition HMod.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HMul.ctorIdx keeping_private_names with_pinned_visibility
port_definition HMul.noConfusionType keeping_private_names with_pinned_visibility
port_definition HMul.noConfusion keeping_private_names with_pinned_visibility
port_definition HMul.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HOr.ctorIdx keeping_private_names with_pinned_visibility
port_definition HOr.noConfusionType keeping_private_names with_pinned_visibility
port_definition HOr.noConfusion keeping_private_names with_pinned_visibility
port_definition HOr.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HOrElse.ctorIdx keeping_private_names with_pinned_visibility
port_definition HOrElse.noConfusionType keeping_private_names with_pinned_visibility
port_definition HOrElse.noConfusion keeping_private_names with_pinned_visibility
port_definition HOrElse.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HPow.ctorIdx keeping_private_names with_pinned_visibility
port_definition HPow.noConfusionType keeping_private_names with_pinned_visibility
port_definition HPow.noConfusion keeping_private_names with_pinned_visibility
port_definition HPow.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HSMul.ctorIdx keeping_private_names with_pinned_visibility
port_definition HSMul.noConfusionType keeping_private_names with_pinned_visibility
port_definition HSMul.noConfusion keeping_private_names with_pinned_visibility
port_definition HSMul.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HShiftLeft.ctorIdx keeping_private_names with_pinned_visibility
port_definition HShiftLeft.noConfusionType keeping_private_names with_pinned_visibility
port_definition HShiftLeft.noConfusion keeping_private_names with_pinned_visibility
port_definition HShiftLeft.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HShiftRight.ctorIdx keeping_private_names with_pinned_visibility
port_definition HShiftRight.noConfusionType keeping_private_names with_pinned_visibility
port_definition HShiftRight.noConfusion keeping_private_names with_pinned_visibility
port_definition HShiftRight.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HSub.ctorIdx keeping_private_names with_pinned_visibility
port_definition HSub.noConfusionType keeping_private_names with_pinned_visibility
port_definition HSub.noConfusion keeping_private_names with_pinned_visibility
port_definition HSub.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HXor.ctorIdx keeping_private_names with_pinned_visibility
port_definition HXor.noConfusionType keeping_private_names with_pinned_visibility
port_definition HXor.noConfusion keeping_private_names with_pinned_visibility
port_definition HXor.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Hashable.ctorIdx keeping_private_names with_pinned_visibility
port_definition Hashable.noConfusionType keeping_private_names with_pinned_visibility
port_definition Hashable.noConfusion keeping_private_names with_pinned_visibility
port_definition Hashable.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition HomogeneousPow.ctorIdx keeping_private_names with_pinned_visibility
port_definition HomogeneousPow.noConfusionType keeping_private_names with_pinned_visibility
port_definition HomogeneousPow.noConfusion keeping_private_names with_pinned_visibility
port_definition HomogeneousPow.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Inhabited.noConfusionType keeping_private_names with_pinned_visibility
port_definition Inhabited.noConfusion keeping_private_names with_pinned_visibility
port_definition Inhabited.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Inv.ctorIdx keeping_private_names with_pinned_visibility
port_definition Inv.noConfusionType keeping_private_names with_pinned_visibility
port_definition Inv.noConfusion keeping_private_names with_pinned_visibility
port_definition Inv.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition LE.ctorIdx keeping_private_names with_pinned_visibility
port_definition LE.noConfusionType keeping_private_names with_pinned_visibility
port_definition LE.noConfusion keeping_private_names with_pinned_visibility
port_definition LE.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition LT.ctorIdx keeping_private_names with_pinned_visibility
port_definition LT.noConfusionType keeping_private_names with_pinned_visibility
port_definition LT.noConfusion keeping_private_names with_pinned_visibility
port_definition LT.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Context.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Context.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Context.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Context.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.error.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.error.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Macro.Exception.unsupportedSyntax.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.State.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.Macro.State.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Macro.State.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.addMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.addMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.instInhabitedState.default with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Macro.instInhabitedState with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Macro.instNonemptyMethodsRef by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Macro.throwUnsupported with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.MacroScopesView.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.MacroScopesView.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.MacroScopesView.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MacroScopesView.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.getMainModule with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MonadQuotation.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MonadRef.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.MonadRef.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.MonadRef.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.MonadRef.mk.noConfusion keeping_private_names with_pinned_visibility
port_private_declaration Lean.Name.hash.match_1 by_constructive_rules keeping_private_names
port_definition Lean.Name.hash._f keeping_private_names with_pinned_visibility
port_definition Lean.Name.hash keeping_private_names with_pinned_visibility
port_structural_code Lean.Name.hash on_arg 1 using
  fun n => Omega.Lean.Name.casesOn (motive := fun _ => Omega.UInt64) n
    (Omega.UInt64.ofNatLT 1723 (Omega.of_decide_eq_true Omega.rfl))
    (fun p text => Omega.mixHash (Omega.Lean.Name.hash p) (Omega.String.hash text))
    (fun p v => Omega.mixHash (Omega.Lean.Name.hash p)
      (@dite Omega.UInt64 (Omega.Nat.lt v Omega.UInt64.size) (Omega.Nat.decLt v Omega.UInt64.size) (fun h => Omega.UInt64.ofNatLT v h)
        (fun _ => Omega.UInt64.ofNatLT 17 (Omega.of_decide_eq_true Omega.rfl))))
port_definition Lean.Name.mkStr6 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.mkStr7 with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Name.mkStr8 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.simpMacroScopesAux.match_1 by_constructive_rules keeping_private_names
port_private_declaration Lean.simpMacroScopesAux._f by_constructive_rules keeping_private_names
port_structural_code private Lean.simpMacroScopesAux on_arg 1 keeping_private_names
port_definition Lean.Name.simpMacroScopes with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.below keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.binary.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.nodeWithAntiquot.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.trailingNode.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.const.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.unicodeSymbol.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.symbol.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.cat.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.nonReservedSymbol.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.node.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.sepBy1.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.unary.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.parser.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.sepBy.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.binary.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.brecOn.go keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.brecOn keeping_private_names with_pinned_visibility
port_proof Lean.ParserDescr.brecOn.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.cat.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.const.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.node.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.nodeWithAntiquot.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.nonReservedSymbol.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.parser.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.sepBy.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.sepBy1.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.symbol.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.trailingNode.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.unary.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.ParserDescr.unicodeSymbol.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.synthetic.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.none.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.original.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.original.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.SourceInfo.synthetic.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.ctorElimType keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.ctorElim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.decl.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.decl.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.namespace.elim with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.Preresolved.namespace.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.SepArray.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.SepArray.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.SepArray.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.SepArray.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.TSepArray.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.TSepArray.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.TSepArray.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.TSepArray.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.below keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.below_1 keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.below_2 keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn.go keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn keeping_private_names with_pinned_visibility
port_proof Lean.Syntax.brecOn.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn_1.go keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn_1 keeping_private_names with_pinned_visibility
port_proof Lean.Syntax.brecOn_1.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn_2.go keeping_private_names with_pinned_visibility
port_definition Lean.Syntax.brecOn_2 keeping_private_names with_pinned_visibility
port_proof Lean.Syntax.brecOn_2.eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Lean.Syntax.getInfo?.match_1 by_constructive_rules keeping_private_names
port_definition Lean.Syntax.getInfo? with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.Syntax.matchesLit.match_1 by_constructive_rules keeping_private_names
port_definition Lean.Syntax.matchesLit with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.TSyntax.ctorIdx keeping_private_names with_pinned_visibility
port_definition Lean.TSyntax.noConfusionType keeping_private_names with_pinned_visibility
port_definition Lean.TSyntax.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.TSyntax.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Lean.choiceKind with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.firstFrontendMacroScope with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instHashableName with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instInhabitedParserDescr with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instInhabitedSourceInfo with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instInhabitedTSyntax with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instMonadRefOfMonadLiftOfMonadFunctor with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.instMonadQuotationOfMonadFunctorOfMonadLift with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Lean.withRef?.match_1 by_constructive_rules keeping_private_names
port_definition Lean.withRef? with_native_code keeping_private_names with_pinned_visibility
port_definition List.flatten.match_1 keeping_private_names with_pinned_visibility
port_definition MProd.noConfusionType keeping_private_names with_pinned_visibility
port_definition MProd.noConfusion keeping_private_names with_pinned_visibility
port_definition MProd.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Max.ctorIdx keeping_private_names with_pinned_visibility
port_definition Max.noConfusionType keeping_private_names with_pinned_visibility
port_definition Max.noConfusion keeping_private_names with_pinned_visibility
port_definition Max.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Membership.ctorIdx keeping_private_names with_pinned_visibility
port_definition Membership.noConfusionType keeping_private_names with_pinned_visibility
port_definition Membership.noConfusion keeping_private_names with_pinned_visibility
port_definition Membership.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Min.ctorIdx keeping_private_names with_pinned_visibility
port_definition Min.noConfusionType keeping_private_names with_pinned_visibility
port_definition Min.noConfusion keeping_private_names with_pinned_visibility
port_definition Min.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Mod.ctorIdx keeping_private_names with_pinned_visibility
port_definition Mod.noConfusionType keeping_private_names with_pinned_visibility
port_definition Mod.noConfusion keeping_private_names with_pinned_visibility
port_definition Mod.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Monad.ctorIdx keeping_private_names with_pinned_visibility
port_definition Monad.noConfusionType keeping_private_names with_pinned_visibility
port_definition Monad.noConfusion keeping_private_names with_pinned_visibility
port_definition Monad.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadEval.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadEval.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadEval.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadEval.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadEvalT.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadEvalT.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadEvalT.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadEvalT.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadExcept.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadExcept.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadExcept.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadExcept.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadExceptOf.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadExceptOf.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadExceptOf.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadExceptOf.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadFunctor.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadFunctor.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadFunctor.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadFunctor.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadFunctorT.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadFunctorT.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadFunctorT.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadFunctorT.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadLift.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadLift.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadLift.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadLift.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadLiftT.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadLiftT.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadLiftT.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadLiftT.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadReader.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadReader.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadReader.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadReader.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadReaderOf.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadReaderOf.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadReaderOf.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadReaderOf.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadState.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadState.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadState.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadState.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadStateOf.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadStateOf.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadStateOf.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadStateOf.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadWithReader.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadWithReader.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadWithReader.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadWithReader.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadWithReaderOf.ctorIdx keeping_private_names with_pinned_visibility
port_definition MonadWithReaderOf.noConfusionType keeping_private_names with_pinned_visibility
port_definition MonadWithReaderOf.noConfusion keeping_private_names with_pinned_visibility
port_definition MonadWithReaderOf.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Mul.ctorIdx keeping_private_names with_pinned_visibility
port_definition Mul.noConfusionType keeping_private_names with_pinned_visibility
port_definition Mul.noConfusion keeping_private_names with_pinned_visibility
port_definition Mul.mk.noConfusion keeping_private_names with_pinned_visibility
port_private_declaration Nat.ble_self_eq_true.match_1_1 by_constructive_rules keeping_private_names
port_definition Nat.ble_self_eq_true._f keeping_private_names with_pinned_visibility
port_proof Nat.ble_self_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.ble_succ_eq_true.match_1_1 by_constructive_rules keeping_private_names
port_definition Nat.ble_succ_eq_true._f keeping_private_names with_pinned_visibility
port_proof Nat.ble_succ_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.ctorIdx_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.ctorIdx_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Nat.div.go._f keeping_private_names with_pinned_visibility
port_definition Nat.div.go keeping_private_names with_pinned_visibility
port_structural_code Nat.div.go on_arg 3 using
  fun y hy fuel x hfuel =>
    Nat.casesOn (motive := fun f => (n : Nat) → Omega.Nat.lt n f → Nat) fuel
      (fun n h => Omega.False.elim (Omega.Nat.not_succ_le_zero n h))
      (fun k n h => @dite Nat (Omega.Nat.le y n) (Omega.Nat.decLe y n)
        (fun hle => Nat.succ (Omega.Nat.div.go y hy k (Nat.sub n y)
          (Omega.Nat.div_rec_fuel_lemma hy hle h)))
        (fun _ => 0)) x hfuel
port_definition Nat.mod.match_1 keeping_private_names with_pinned_visibility
port_proof Nat.not_le_of_not_ble_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.not_succ_le_self.match_1_1 by_constructive_rules keeping_private_names
port_definition Nat.not_succ_le_self._f keeping_private_names with_pinned_visibility
port_proof Nat.not_succ_le_self by_constructive_rules keeping_private_names with_pinned_visibility
port_definition NatPow.ctorIdx keeping_private_names with_pinned_visibility
port_definition NatPow.noConfusionType keeping_private_names with_pinned_visibility
port_definition NatPow.noConfusion keeping_private_names with_pinned_visibility
port_definition NatPow.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Neg.ctorIdx keeping_private_names with_pinned_visibility
port_definition Neg.noConfusionType keeping_private_names with_pinned_visibility
port_definition Neg.noConfusion keeping_private_names with_pinned_visibility
port_definition Neg.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition OfNat.casesOn keeping_private_names with_pinned_visibility
port_definition OfNat.ctorIdx keeping_private_names with_pinned_visibility
port_definition OfNat.noConfusionType keeping_private_names with_pinned_visibility
port_definition OfNat.noConfusion keeping_private_names with_pinned_visibility
port_definition OfNat.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition OfNat.recOn keeping_private_names with_pinned_visibility
port_definition One.ctorIdx keeping_private_names with_pinned_visibility
port_definition One.noConfusionType keeping_private_names with_pinned_visibility
port_definition One.noConfusion keeping_private_names with_pinned_visibility
port_definition One.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Option.getD.match_1 keeping_private_names with_pinned_visibility
port_definition OrElse.ctorIdx keeping_private_names with_pinned_visibility
port_definition OrElse.noConfusionType keeping_private_names with_pinned_visibility
port_definition OrElse.noConfusion keeping_private_names with_pinned_visibility
port_definition OrElse.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition OrOp.ctorIdx keeping_private_names with_pinned_visibility
port_definition OrOp.noConfusionType keeping_private_names with_pinned_visibility
port_definition OrOp.noConfusion keeping_private_names with_pinned_visibility
port_definition OrOp.mk.noConfusion keeping_private_names with_pinned_visibility
port_proof PLift.down_up by_constructive_rules keeping_private_names with_pinned_visibility
port_proof PLift.up_down by_constructive_rules keeping_private_names with_pinned_visibility
port_definition PProd.noConfusionType keeping_private_names with_pinned_visibility
port_definition PProd.noConfusion keeping_private_names with_pinned_visibility
port_definition PProd.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition PProd.recOn keeping_private_names with_pinned_visibility
port_proof PULift.down_up by_constructive_rules keeping_private_names with_pinned_visibility
port_definition PULift.noConfusionType keeping_private_names with_pinned_visibility
port_definition PULift.noConfusion keeping_private_names with_pinned_visibility
port_definition PULift.up.noConfusion keeping_private_names with_pinned_visibility
port_proof PULift.up_down by_constructive_rules keeping_private_names with_pinned_visibility
port_definition PUnit.recOn keeping_private_names with_pinned_visibility
port_definition Pow.ctorIdx keeping_private_names with_pinned_visibility
port_definition Pow.noConfusionType keeping_private_names with_pinned_visibility
port_definition Pow.noConfusion keeping_private_names with_pinned_visibility
port_definition Pow.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Pure.ctorIdx keeping_private_names with_pinned_visibility
port_definition Pure.noConfusionType keeping_private_names with_pinned_visibility
port_definition Pure.noConfusion keeping_private_names with_pinned_visibility
port_definition Pure.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition SMul.ctorIdx keeping_private_names with_pinned_visibility
port_definition SMul.noConfusionType keeping_private_names with_pinned_visibility
port_definition SMul.noConfusion keeping_private_names with_pinned_visibility
port_definition SMul.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Seq.ctorIdx keeping_private_names with_pinned_visibility
port_definition Seq.noConfusionType keeping_private_names with_pinned_visibility
port_definition Seq.noConfusion keeping_private_names with_pinned_visibility
port_definition Seq.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition SeqLeft.ctorIdx keeping_private_names with_pinned_visibility
port_definition SeqLeft.noConfusionType keeping_private_names with_pinned_visibility
port_definition SeqLeft.noConfusion keeping_private_names with_pinned_visibility
port_definition SeqLeft.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition SeqRight.ctorIdx keeping_private_names with_pinned_visibility
port_definition SeqRight.noConfusionType keeping_private_names with_pinned_visibility
port_definition SeqRight.noConfusion keeping_private_names with_pinned_visibility
port_definition SeqRight.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition ShiftLeft.ctorIdx keeping_private_names with_pinned_visibility
port_definition ShiftLeft.noConfusionType keeping_private_names with_pinned_visibility
port_definition ShiftLeft.noConfusion keeping_private_names with_pinned_visibility
port_definition ShiftLeft.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition ShiftRight.ctorIdx keeping_private_names with_pinned_visibility
port_definition ShiftRight.noConfusionType keeping_private_names with_pinned_visibility
port_definition ShiftRight.noConfusion keeping_private_names with_pinned_visibility
port_definition ShiftRight.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition String.ctorIdx keeping_private_names with_pinned_visibility
port_definition String.noConfusionType keeping_private_names with_pinned_visibility
port_definition String.noConfusion keeping_private_names with_pinned_visibility
port_definition String.ofByteArray.noConfusion keeping_private_names with_pinned_visibility
port_definition Sub.ctorIdx keeping_private_names with_pinned_visibility
port_definition Sub.noConfusionType keeping_private_names with_pinned_visibility
port_definition Sub.noConfusion keeping_private_names with_pinned_visibility
port_definition Sub.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Substring.Raw.ctorIdx keeping_private_names with_pinned_visibility
port_definition Substring.Raw.noConfusionType keeping_private_names with_pinned_visibility
port_definition Substring.Raw.noConfusion keeping_private_names with_pinned_visibility
port_definition Substring.Raw.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Trans.ctorIdx keeping_private_names with_pinned_visibility
port_definition Trans.noConfusionType keeping_private_names with_pinned_visibility
port_definition Trans.noConfusion keeping_private_names with_pinned_visibility
port_definition Trans.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition UInt16.ctorIdx keeping_private_names with_pinned_visibility
port_definition UInt32.ctorIdx keeping_private_names with_pinned_visibility
port_definition UInt64.ctorIdx keeping_private_names with_pinned_visibility
port_definition UInt8.ctorIdx keeping_private_names with_pinned_visibility
port_proof ULift.down_up by_constructive_rules keeping_private_names with_pinned_visibility
port_proof ULift.up_down by_constructive_rules keeping_private_names with_pinned_visibility
port_definition USize.ctorIdx keeping_private_names with_pinned_visibility
port_definition XorOp.ctorIdx keeping_private_names with_pinned_visibility
port_definition XorOp.noConfusionType keeping_private_names with_pinned_visibility
port_definition XorOp.noConfusion keeping_private_names with_pinned_visibility
port_definition XorOp.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition Zero.ctorIdx keeping_private_names with_pinned_visibility
port_definition Zero.noConfusionType keeping_private_names with_pinned_visibility
port_definition Zero.noConfusion keeping_private_names with_pinned_visibility
port_definition Zero.mk.noConfusion keeping_private_names with_pinned_visibility
port_definition instDecidableAnd.match_1 keeping_private_names with_pinned_visibility
port_definition instHashableSubtype with_native_code keeping_private_names with_pinned_visibility
port_proof instInhabitedUInt16._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition instInhabitedUInt16 with_native_code keeping_private_names with_pinned_visibility
port_proof instInhabitedUInt32._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition instInhabitedUInt32 with_native_code keeping_private_names with_pinned_visibility
port_proof instNonemptyForall by_constructive_rules keeping_private_names with_pinned_visibility

namespace Add
export _root_.Omega.Add (casesOn ctorIdx noConfusion noConfusionType recOn)
end Add

namespace Bool
export _root_.Omega.Bool (recOn)
end Bool

namespace Decidable
export _root_.Omega.Decidable (noConfusion noConfusionType recOn)
end Decidable

namespace False
export _root_.Omega.False (recOn)
end False

namespace HAdd
export _root_.Omega.HAdd (casesOn ctorIdx noConfusion noConfusionType recOn)
end HAdd

namespace HEq
export _root_.Omega.HEq (recOn)
end HEq

namespace Nat
export _root_.Omega.Nat (ble_self_eq_true ble_succ_eq_true ctorIdx_succ ctorIdx_zero not_le_of_not_ble_eq_true not_succ_le_self)
end Nat

namespace OfNat
export _root_.Omega.OfNat (casesOn ctorIdx noConfusion noConfusionType recOn)
end OfNat

namespace PProd
export _root_.Omega.PProd (noConfusion noConfusionType recOn)
end PProd

namespace PULift
export _root_.Omega.PULift (down_up noConfusion noConfusionType up_down)
end PULift

namespace PUnit
export _root_.Omega.PUnit (recOn)
end PUnit

namespace Add.mk
export _root_.Omega.Add.mk (noConfusion)
end Add.mk

namespace Decidable.intro
export _root_.Omega.Decidable.intro (noConfusion)
end Decidable.intro

namespace HAdd.mk
export _root_.Omega.HAdd.mk (noConfusion)
end HAdd.mk

namespace Nat.div
export _root_.Omega.Nat.div (go)
end Nat.div

namespace Nat.mod
export _root_.Omega.Nat.mod (match_1)
end Nat.mod

namespace OfNat.mk
export _root_.Omega.OfNat.mk (noConfusion)
end OfNat.mk

namespace PProd.mk
export _root_.Omega.PProd.mk (noConfusion)
end PProd.mk

namespace PULift.up
export _root_.Omega.PULift.up (noConfusion)
end PULift.up

attribute [instance] Omega.instNonemptyOfInhabited Omega.instNonemptyForall Omega.instInhabitedSort Omega.instInhabitedForall
attribute [instance] Omega.Pi.instInhabited Omega.instInhabitedBool Omega.instInhabitedNonemptyType Omega.instInhabitedULift
attribute [instance] Omega.instDecidableAnd Omega.instDecidableOr Omega.instDecidableNot Omega.instDecidableEqBool
attribute [instance 500] Omega.instBEqOfDecidableEq
attribute [instance] Omega.instInhabitedNat _root_.instOfNatNat Omega.instTransEq Omega.instTransEq_1
attribute [instance] _root_.instHAdd Omega.instHSub Omega.instHMul Omega.instHDiv
attribute [instance] Omega.instHMod Omega.instHPow Omega.instPowNat Omega.instPowOfHomogeneousPow
attribute [instance] Omega.instHSMul
attribute [instance 910] Omega.instSMulOfMul
attribute [instance] Omega.instHAppendOfAppend Omega.instHOrElseOfOrElse Omega.instHAndThenOfAndThen Omega.instHAndOfAndOp
attribute [instance] Omega.instHXorOfXorOp Omega.instHOrOfOrOp Omega.instHShiftLeftOfShiftLeft Omega.instHShiftRightOfShiftRight
attribute [instance] _root_.instAddNat Omega.instMulNat Omega.instNatPowNat Omega.instDecidableEqNat
attribute [instance] Omega.instLENat Omega.instLTNat Omega.Nat.decLe Omega.Nat.decLt
attribute [instance] Omega.instMinNat Omega.instSubNat Omega.Nat.instDiv Omega.Nat.instMod
attribute [instance] Omega.instDecidableEqFin Omega.instLTFin Omega.instLEFin Omega.Fin.decLt
attribute [instance] Omega.Fin.decLe Omega.instDecidableEqBitVec Omega.instLTBitVec Omega.instDecidableLtBitVec
attribute [instance] Omega.instLEBitVec Omega.instDecidableLeBitVec Omega.instDecidableEqUInt8 Omega.instInhabitedUInt8
attribute [instance] Omega.instLTUInt8 Omega.instLEUInt8 Omega.UInt8.decLt Omega.UInt8.decLe
attribute [instance] Omega.instDecidableEqUInt16 Omega.instInhabitedUInt16 Omega.instDecidableEqUInt32 Omega.instInhabitedUInt32
attribute [instance] Omega.instLTUInt32 Omega.instLEUInt32 Omega.UInt32.decLt Omega.UInt32.decLe
attribute [instance] Omega.instMaxUInt32 Omega.instMinUInt32 Omega.instDecidableEqUInt64 Omega.instInhabitedUInt64
attribute [instance] Omega.instDecidableEqUSize Omega.instInhabitedUSize Omega.instDecidableEqChar Omega.instInhabitedOption
attribute [instance] Omega.instInhabitedList Omega.instDecidableEqList Omega.List.instDecidableNilEq Omega.List.instDecidableEqNil
attribute [instance] Omega.instDecidableEqString Omega.instInhabitedRaw Omega.instDecidableEqRaw Omega.instInhabitedRaw_1
attribute [instance] Omega.Applicative.toFunctor Omega.Applicative.toPure Omega.Applicative.toSeq Omega.Applicative.toSeqLeft
attribute [instance] Omega.Applicative.toSeqRight Omega.Monad.toApplicative Omega.Monad.toBind Omega.instInhabitedForallOfMonad
attribute [instance] Omega.instInhabitedOfMonad Omega.instNonemptyOfMonad Omega.instMonadLiftTOfMonadLift Omega.instMonadLiftT
attribute [instance] Omega.instMonadEvalOfMonadLift Omega.instMonadEvalTOfMonadEval Omega.instMonadEvalT Omega.instMonadFunctorTOfMonadFunctor
attribute [instance] Omega.monadFunctorRefl Omega.instInhabitedExcept Omega.instMonadExceptOfMonadExceptOf Omega.MonadExcept.instOrElse
attribute [instance] Omega.instInhabitedReaderT Omega.ReaderT.instMonadLift Omega.ReaderT.instMonadExceptOf Omega.ReaderT.instFunctorOfMonad
attribute [instance] Omega.ReaderT.instApplicativeOfMonad Omega.ReaderT.instMonad Omega.ReaderT.instMonadFunctor Omega.instMonadReaderOfMonadReaderOf
attribute [instance] Omega.instMonadReaderOfOfMonadLift Omega.instMonadReaderOfReaderTOfMonad Omega.instMonadWithReaderOfMonadWithReaderOf Omega.instMonadWithReaderOfOfMonadFunctor
attribute [instance] Omega.instMonadWithReaderOfReaderT Omega.instMonadStateOfMonadStateOf Omega.instMonadStateOfOfMonadLift Omega.EStateM.instInhabitedResult
attribute [instance] Omega.EStateM.instInhabited Omega.EStateM.instMonad Omega.EStateM.instOrElseOfBacktrackable Omega.EStateM.instMonadStateOf
attribute [instance] Omega.EStateM.instMonadExceptOfOfBacktrackable Omega.EStateM.nonBacktrackable Omega.instHashableSubtype Omega.instHashableString
attribute [instance] Omega.Lean.instInhabitedName Omega.Lean.instHashableName Omega.Lean.Name.instBEq Omega.Lean.instInhabitedSourceInfo
attribute [instance] Omega.Lean.instInhabitedSyntax Omega.Lean.instInhabitedTSyntax Omega.Lean.instInhabitedParserDescr Omega.Lean.instMonadRefOfMonadLiftOfMonadFunctor
attribute [instance] Omega.Lean.MonadQuotation.toMonadRef Omega.Lean.instMonadQuotationOfMonadFunctorOfMonadLift Omega.Lean.instInhabitedMacroScopesView Omega.Lean.instAppendName
attribute [instance] Omega.Lean.Macro.instNonemptyMethodsRef Omega.Lean.Macro.instInhabitedState Omega.Lean.Macro.instMonadRefMacroM Omega.Lean.Macro.instMonadQuotationMacroM
attribute [instance] Omega.Lean.Macro.instInhabitedMethods
attribute [instance] Omega.Lean.Macro.instInhabitedMethodsRef
attribute [instance] Omega.Lean.PrettyPrinter.instMonadQuotationUnexpandM
attribute [default_instance 100] _root_.instOfNatNat
attribute [default_instance] _root_.instHAdd Omega.instHSub Omega.instHMul Omega.instHDiv
attribute [default_instance] Omega.instHMod Omega.instHPow Omega.instPowNat Omega.instPowOfHomogeneousPow
attribute [default_instance] Omega.instHSMul Omega.instHAppendOfAppend Omega.instHOrElseOfOrElse Omega.instHAndThenOfAndThen
attribute [default_instance] Omega.instHAndOfAndOp Omega.instHXorOfXorOp Omega.instHOrOfOrOp Omega.instHShiftLeftOfShiftLeft
attribute [default_instance] Omega.instHShiftRightOfShiftRight

port_direct_simp_rules

port_defeq_tags

port_grind_pattern Subtype.property
port_grind_pattern Nat.ctorIdx_zero
port_grind_pattern Nat.ctorIdx_succ
port_grind_pattern Fin.isLt
port_grind_pattern Char.valid
