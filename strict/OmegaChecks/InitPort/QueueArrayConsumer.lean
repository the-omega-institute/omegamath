module
prelude
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Queue

namespace Omega

@[export omega_test_queue_array_swap]
public def queueArraySwap (xs : Array (List Nat)) (i j : Nat) (hi : Nat.lt i xs.size) (hj : Nat.lt j xs.size) :=
  Array.swap xs i j

@[export omega_test_queue_array]
public def queueArray (ready pending : List (List Nat)) :=
  Array.toList (Std.Queue.toArray ⟨pending, ready⟩)

end Omega
