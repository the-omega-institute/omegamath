module
import Init.Data.Array.Sort.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Slice.Array.Lemmas
import Init.Data.Slice.InternalLemmas
import Init.Data.Slice.Lemmas
import Init.Data.Slice.List.Lemmas

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local macro "transport_slice" h:ident : tactic => `(tactic|
  simpa only [Std.Slice.Internal.toList_eq_toList_iter, Std.Slice.Internal.toArray_eq_toArray_iter,
    Std.Iter.Total.toList, Std.Iter.Total.toArray, Subarray.copy] using @$h)

local macro "transport_fold" h:ident container:ident contents:ident : tactic => `(tactic| (
  intro γ α β δ toIter iter loop lawful finite s init f
  have step := congrArg (fun xs : $container β => xs.foldl f init) ($contents (s := s))
  have result := @$h γ α β δ toIter iter loop lawful finite s init f
  first | exact step.symm.trans result | exact step.trans result))
