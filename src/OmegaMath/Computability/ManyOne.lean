/-
Adapted from RBarish-UTokyo/NPCompleteness-Lean4, Complexity/Reductions.lean,
revision 3e603e795b44fedcf7d6dd65b7d1e30547ead925 (Apache-2.0).
The admissible maps and language class are parameters here.
-/
module
prelude

public import OmegaInit.Core

/-! Composition and hardness transfer for many-one reductions. -/

noncomputable section
@[expose] public section

namespace Omega.Computability.ManyOne

variable {Word : Type u} (allowed : (Word → Word) → Prop)

/-- A witness translates membership on every input. -/
def Reduces (A B : Word → Prop) : Prop :=
  Exists (fun f => And (allowed f) (∀ x, Iff (A x) (B (f x))))

def Hard (family : (Word → Prop) → Prop) (B : Word → Prop) : Prop :=
  ∀ A, family A → Reduces allowed A B

variable (compose : ∀ {f g : Word → Word}, allowed g → allowed f → allowed (fun x => g (f x)))
variable {A B C : Word → Prop}

include compose in
theorem trans (ab : Reduces allowed A B) (bc : Reduces allowed B C) :
    Reduces allowed A C :=
  Exists.elim ab fun f hf =>
    Exists.elim bc fun g hg =>
      Exists.intro (fun x => g (f x))
        ⟨compose hg.left hf.left, fun x => Iff.trans (hf.right x) (hg.right (f x))⟩

include compose in
theorem hard_of_reduction {family : (Word → Prop) → Prop}
    (hard : Hard allowed family A) (ab : Reduces allowed A B) : Hard allowed family B :=
  fun L hL => trans allowed compose (hard L hL) ab

include compose in
/-- Membership of the target must be supplied independently. -/
theorem complete_of_reduction {family : (Word → Prop) → Prop}
    (hard : Hard allowed family A) (ab : Reduces allowed A B) (member : family B) :
    And (family B) (Hard allowed family B) :=
  ⟨member, hard_of_reduction allowed compose hard ab⟩

end Omega.Computability.ManyOne
