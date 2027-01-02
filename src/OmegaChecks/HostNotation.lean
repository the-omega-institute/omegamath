import OmegaInit
import OmegaMath.Data.Int

/-!
An ordinary file loads Lean's whole `Init`. Importing the library must not change what Lean's own
notation means there. Each example fixes the meaning with an official type or declaration.
-/

example : (∃ n : Nat, n = 0) = Exists fun n : Nat => n = 0 := rfl
example : (∃ n > 1, n = 2) = Exists fun n : Nat => n > 1 ∧ n = 2 := rfl
example : (∀ n < 2, n ≤ 1) = ∀ n : Nat, n < 2 → n ≤ 1 := rfl
example : (Σ _ : Nat, Bool) = Sigma fun _ : Nat => Bool := rfl
example : ((_ : Nat) × Bool) = Sigma fun _ : Nat => Bool := rfl
example : ((_ : Nat) ×' Bool) = PSigma fun _ : Nat => Bool := rfl

example := ([1, 2] : List Nat)
example : [1, 2].length = List.length (List.cons 1 (List.cons 2 List.nil)) := rfl
example : #[1, 2].size = Array.size (List.toArray (List.cons 1 (List.cons 2 List.nil))) := rfl
example (xs : List Nat) (i : Fin xs.length) : xs[i] = GetElem.getElem xs i i.isLt := rfl
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i] = GetElem.getElem xs i h := rfl
example (xs : Array Nat) : xs[0]? = GetElem?.getElem? xs 0 := rfl
example (xs : Array Nat) : xs[1:3] = xs.toSubarray 1 3 := rfl
example : (1...3) = Std.Rco.mk 1 3 := rfl
example : [1:3].start = Std.Legacy.Range.start [1:3] := rfl

example : (3#8).toNat = BitVec.toNat (BitVec.ofNat 8 3) := rfl
example : (s!"a{1}").length = String.length (s!"a{1}") := rfl
example (x : Option Nat) : (x <&> (· + 1)) = Functor.mapRev x (· + 1) := rfl

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

example (n : Nat) : n = 0 ∨ 0 < n := by
  if h : n = 0 then exact .inl h else exact .inr (Nat.pos_of_ne_zero h)

example (n : Nat) (h : ((n : Int) = 3)) : n = 3 := by exact_mod_cast h

def sumTo (xs : Array Nat) (i : Nat) : Nat :=
  if h : i < xs.size then xs[i] + sumTo xs (i + 1) else 0
termination_by xs.size - i

def count (n : Nat) : Nat := Id.run do
  let mut total := 0
  for i in [0:n] do total := total + i
  for i in 0...n do total := total + i
  return total
