module
import Init
import OmegaInit.BinderNameHint

/-! A rewrite under a quantifier preserves the name supplied by the caller's lambda. -/

namespace OmegaChecks.Portable.BinderNameHint

private def All (p : Nat → Prop) : Prop := ∀ k, p k
private theorem all_eq (p : Nat → Prop) :
    Eq (All p) (∀ internal, Omega.binderNameHint internal p (p internal)) := rfl

example (P : Nat → Prop) (h : ∀ k, P k) : All (fun surface => P surface) := by
  rw [all_eq]
  unhygienic intro
  exact h surface

example (P : Nat → Prop) (h : ∀ k, P k) : All (fun secondName => P secondName) := by
  simp only [all_eq]
  unhygienic intro
  exact h secondName

end OmegaChecks.Portable.BinderNameHint
