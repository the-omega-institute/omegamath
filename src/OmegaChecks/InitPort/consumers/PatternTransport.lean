module
import Init.Data.String.Lemmas.Pattern.Char
import Init.Data.String.Lemmas.Pattern.Pred
import Init.Data.String.Lemmas.Pattern.TakeDrop.Basic

open String.Slice.Pattern String.Slice.Pattern.Model

private theorem forward {ρ : Type} {pat : ρ} [PatternModel pat] [ForwardPattern pat]
    [LawfulForwardPatternModel pat] {s : String.Slice} {pos : s.Pos} :
    pos.skip? pat = matchAt? pat pos :=
  Option.ext fun _ => Pos.skip?_eq_some_iff.trans matchAt?_eq_some_iff.symm

private theorem backward {ρ : Type} {pat : ρ} [PatternModel pat] [BackwardPattern pat]
    [LawfulBackwardPatternModel pat] {s : String.Slice} {pos : s.Pos} :
    pos.revSkip? pat = revMatchAt? pat pos :=
  Option.ext fun _ => Pos.revSkip?_eq_some_iff.trans revMatchAt?_eq_some_iff.symm

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
local macro "transport_matcher" h:ident : tactic => `(tactic|
  first
  | simpa only [← forward, ← backward] using @$h
  | (intro ρ pat model strict pattern law s pos
     have step := @$h ρ pat model strict pattern law s pos
     first | simpa only [← forward (pat := pat) (pos := pos)] using step
           | simpa only [← backward (pat := pat) (pos := pos)] using step)
  | (intro ρ pat model pattern law s pos
     first | rfl | exact forward | exact backward))
