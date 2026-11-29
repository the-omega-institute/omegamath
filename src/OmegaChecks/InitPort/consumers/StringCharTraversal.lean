module
prelude
import OmegaInit.Data.String.Lemmas.Iterate

namespace Omega
example {β : Type u} {m : Type u → Type v} [Monad m] {s : String.Slice} {b : β}
    {f : Char → β → m (ForInStep β)} :
    Eq (ForIn.forIn s b f) (ForIn.forIn (String.Slice.chars s) b f) :=
  @String.Slice.forIn_eq_forIn_chars β m _ s b f

example {β : Type u} {m : Type u → Type v} [Monad m] {s : String} {b : β}
    {f : Char → β → m (ForInStep β)} :
    Eq (ForIn.forIn s b f) (ForIn.forIn (String.chars s) b f) :=
  @String.forIn_eq_forIn_chars β m _ s b f

-- The unrestricted map loop has no finite witness.
open Std Std.Iterators in
section
variable {α β γ : Type w} {m : Type w → Type w'} {n : Type w → Type w''}
    {o : Type x → Type x'} [Monad n] [Monad o] [Iterator α m β]
    {lift : ⦃δ : Type w⦄ → m δ → n δ} {f : β → PostconditionT n γ}
#check_failure (inferInstance : IteratorLoop (Types.Map α m n lift f) n o)
end
end Omega
