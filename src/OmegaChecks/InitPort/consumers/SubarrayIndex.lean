module
prelude
import OmegaInit.Data.Slice.Array.Lemmas
import OmegaInit.Data.Iterators.Consumers.Collect

namespace Omega
universe u

private abbrev elements (s : Subarray α) : List α :=
  Array.toList (Array.extract (Subarray.array s) (Subarray.start s) (Subarray.stop s))

private theorem lengthElements (s : Subarray α) : Eq (List.length (elements s)) (Std.Slice.size s) :=
  Eq.trans (Eq.symm (congrArg List.length (Subarray.toList_eq (xs := s)))) Subarray.length_toList

private abbrev ListIndex := ∀ {α : Type u} {i : Nat} {s : Subarray α}
    {h : LT.lt i (List.length (elements s))},
  Eq (GetElem.getElem (elements s) i h)
    (GetElem.getElem s i (Nat.lt_of_lt_of_eq h (lengthElements s)))

private abbrev SliceIndex := ∀ {α : Type u} {i : Nat} {s : Subarray α}
    {h : LT.lt i (Std.Slice.size s)},
  Eq (GetElem.getElem s i h)
    (GetElem.getElem (elements s) i (Nat.lt_of_lt_of_eq h (Eq.symm (lengthElements s))))

example (law : type_of% @Subarray.getElem_toList.{u}) : ListIndex.{u} :=
  fun {α} {i} {s} {h} =>
    let eq := @Subarray.toList_eq α s
    let bound := Nat.lt_of_lt_of_eq h (Eq.symm (congrArg List.length eq))
    Eq.trans (getElem_congr_coll (i := i) (w := h) (Eq.symm eq)) (@law α i s bound)

example (law : ListIndex.{u}) : type_of% @Subarray.getElem_toList.{u} :=
  fun {α} {i} {s} {h} =>
    let eq := @Subarray.toList_eq α s
    let bound := Nat.lt_of_lt_of_eq h (congrArg List.length eq)
    Eq.trans (getElem_congr_coll (i := i) (w := h) eq) (@law α i s bound)

example (law : type_of% @Subarray.getElem_eq_getElem_toList.{u}) : SliceIndex.{u} :=
  fun {α} {i} {s} {h} =>
    Eq.trans (@law α i s h) (getElem_congr_coll (i := i) (Subarray.toList_eq (xs := s)))

example (law : SliceIndex.{u}) : type_of% @Subarray.getElem_eq_getElem_toList.{u} :=
  fun {α} {i} {s} {h} =>
    Eq.trans (@law α i s h) (getElem_congr_coll (i := i) (Eq.symm (Subarray.toList_eq (xs := s))))

end Omega
