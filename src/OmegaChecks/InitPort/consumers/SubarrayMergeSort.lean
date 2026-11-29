module
prelude
import OmegaInit.Data.Array.Sort.Lemmas
import OmegaInit.Data.Slice.Array.Lemmas
import OmegaInit.Data.Iterators.Consumers.Collect

namespace Omega

-- Sorting consumes precisely the elements of the selected interval.
example {α : Type u} {xs : Subarray α} {le : α → α → Bool} :
    Eq (Array.toList (Subarray.mergeSort xs le))
      (List.mergeSort (Array.toList (Array.extract (Subarray.array xs)
        (Subarray.start xs) (Subarray.stop xs))) le) :=
  Eq.trans (Subarray.toList_mergeSort (xs := xs) (le := le))
    (congrArg (fun zs => List.mergeSort zs le) (Subarray.toList_eq (xs := xs)))

end Omega
