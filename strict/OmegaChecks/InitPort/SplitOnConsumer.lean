module
prelude
public import OmegaInit.Data.List.SplitOn.Basic

namespace Omega

@[export omega_test_split_predicate]
public def splitPredicate (xs : List Nat) := List.splitOnPTR (fun x => Nat.beq x 0) xs

@[export omega_test_split_element]
public def splitElement (xs : List Nat) := List.splitOn 0 xs

end Omega
