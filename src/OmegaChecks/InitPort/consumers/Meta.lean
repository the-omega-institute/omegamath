module
prelude
public import OmegaInit.Meta

namespace MetaConsumers

@[expose] public def identity (n : Nat) : Nat := n

public theorem simpAuto (n : Nat) : Eq (identity n) n := by
  simp! [identity]
  exact Eq.refl n

public def predecessor : Nat → Nat
  | Nat.zero => Nat.zero
  | Nat.succ n => n

public theorem dsimpAuto (n : Nat) : Eq (predecessor (Nat.succ n)) n := by
  dsimp!

public theorem simpAllAuto (n : Nat) (h : Eq n Nat.zero) : Eq (identity n) Nat.zero := by
  generalize Nat.zero = m at h ⊢
  simp_all! [identity]
  exact Eq.refl m

end MetaConsumers
