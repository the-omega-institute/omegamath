module
prelude
public import OmegaInit.Data.Array.InsertionSort

namespace Omega

@[export omega_test_insertion_sort_default]
public def insertionSortDefault (xs : List Nat) : List Nat :=
  (Array.insertionSort (List.toArray xs)).toList

@[export omega_test_insertion_sort_descending]
public def insertionSortDescending (xs : List Nat) : List Nat :=
  (Array.insertionSort (List.toArray xs) (fun a b => @Decidable.decide (Nat.lt b a) (Nat.decLt b a))).toList

end Omega
