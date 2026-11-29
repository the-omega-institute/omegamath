module
prelude
import OmegaInit.Data.String.Slice

namespace Omega

private def matchBoth {ρ : Type} {s : String.Slice} (p : s.Pos) (pat : ρ)
    [String.Slice.Pattern.ForwardPattern pat] [String.Slice.Pattern.BackwardPattern pat] :
    Prod (Option s.Pos) (Option s.Pos) := ⟨p.skip? pat, p.revSkip? pat⟩

example {s : String.Slice} (p : s.Pos) (c : Char) := matchBoth p c
example {s : String.Slice} (p : s.Pos) (test : Char → Bool) := matchBoth p test
example {s : String.Slice} (p : s.Pos) (test : Char → Prop) [DecidablePred test] := matchBoth p test
example {s : String.Slice} (p : s.Pos) (pat : String) := matchBoth p pat
example {s : String.Slice} (p : s.Pos) (pat : String.Slice) := matchBoth p pat

end Omega
