module
prelude
import OmegaInit.Data.String.Lemmas.Pattern.Char

namespace Omega
example (c : Char) (s : String.Slice) :
    Eq (String.Slice.find? s c) (String.Slice.find? s (fun d => BEq.beq d c)) :=
  @String.Slice.find?_char_eq_find?_beq c s

example (c : Char) (s : String.Slice) :
    Eq (String.Slice.revFind? s c) (String.Slice.revFind? s (fun d => BEq.beq d c)) :=
  @String.Slice.revFind?_char_eq_revFind?_beq c s

-- Arbitrary patterns have no termination witness.
section
variable {ρ : Type} (pat : ρ) (s : String.Slice)
variable [String.Slice.Pattern.ForwardPattern pat] [String.Slice.Pattern.BackwardPattern pat]
#check_failure (inferInstance : Std.IteratorLoop (String.Slice.Pattern.ToForwardSearcher.DefaultForwardSearcher pat s) Id Id)
#check_failure (inferInstance : Std.IteratorLoop (String.Slice.Pattern.ToBackwardSearcher.DefaultBackwardSearcher pat s) Id Id)
end
end Omega
