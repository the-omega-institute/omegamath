/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.HeapAgreement.Basic

/-!
Omega original.

The ordinary binary labeling: on words of width `m + 1` exactly `8 * 6 ^ m` ordered triples
satisfy `x - y + z = x xor y xor z`.
-/

noncomputable section

@[expose] public section

namespace Omega.HeapAgreement

open FixedWord

/-- The labeling of words by themselves. -/
def digits {m : Nat} (x : FixedWord m) : FixedWord m := x

/-- The ordinary labelings of adjacent widths are compatible. -/
theorem digits_compatible (m : Nat) : Compatible (m := m) digits digits := fun _ => rfl

/-- The ordinary labeling separates the two words over each lower word. -/
theorem digits_separates (m : Nat) : SeparatesFibers (m := m) digits :=
  fun _ h => Bool.ne_true_of_eq_false rfl (congrArg top h).symm

private theorem digits_block (k p r : Bool) :
    Eq (countIf (Bool.and k (Bool.not (bitXor (bitXor p r) Bool.false)))
        (block p r (fun _ => Bool.false) (fun _ => Bool.false) (fun _ => Bool.false)
          (fun _ => Bool.false)))
      (Nat.mul 6 (Nat.mul 8 (bitValue (Bool.and k
        (Bool.not (bitXor (bitXor p r) Bool.false)))))) :=
  Bool.rec
    (motive := fun k => Eq (countIf (Bool.and k (Bool.not (bitXor (bitXor p r) Bool.false)))
        (block p r (fun _ => Bool.false) (fun _ => Bool.false) (fun _ => Bool.false)
          (fun _ => Bool.false)))
      (Nat.mul 6 (Nat.mul 8 (bitValue (Bool.and k
        (Bool.not (bitXor (bitXor p r) Bool.false)))))))
    rfl (Bool.rec (Bool.rec rfl rfl r) (Bool.rec rfl rfl r) p) k

/-- Each further bit of the ordinary labeling multiplies the count by six. -/
theorem agreementCount_digits_succ (m : Nat) :
    Eq (agreementCount (m := m.succ.succ) digits)
      (Nat.mul 6 (agreementCount (m := m.succ) digits)) :=
  (agreementCount_two_lifts (digits_compatible m) (digits_separates m)
    (digits_compatible m.succ) (digits_separates m.succ)).trans
    ((tripleSum_congr (fun x y z =>
      digits_block (agrees digits x y z) (borrow x y) (carry (sub x y) z))).trans
      ((tripleSum_mul m 6 _).trans (congrArg (Nat.mul 6)
        (agreementCount_lift (digits_compatible m) (digits_separates m)).symm)))

/-- On words of width `m + 1` the ordinary binary labeling turns `x - y + z` modulo
`2 ^ (m + 1)` into bitwise exclusive-or for exactly `8 * 6 ^ m` ordered triples. -/
theorem agreementCount_digits (m : Nat) :
    Eq (agreementCount (fun x : FixedWord m.succ => x)) (Nat.mul 8 (Nat.pow 6 m)) :=
  Nat.rec (motive := fun m =>
      Eq (agreementCount (fun x : FixedWord m.succ => x)) (Nat.mul 8 (Nat.pow 6 m)))
    rfl
    (fun m ih => (agreementCount_digits_succ m).trans
      ((congrArg (Nat.mul 6) ih).trans ((Nat.mul_left_comm 6 8 (Nat.pow 6 m)).trans
        (congrArg (Nat.mul 8) (Nat.mul_comm 6 (Nat.pow 6 m)))))) m

end Omega.HeapAgreement
