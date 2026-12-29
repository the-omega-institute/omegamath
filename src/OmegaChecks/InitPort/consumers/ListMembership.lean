import OmegaInit.Data.List.Basic

private abbrev less : Omega.BEq Nat :=
  ⟨fun a b => if a < b then .true else .false⟩

private def flags (query : Nat) (xs : Omega.List Nat) : Bool × Bool :=
  let toBool : Omega.Bool → Bool
    | .true => true
    | .false => false
  (toBool (@Omega.List.elem Nat less query xs), toBool (@Omega.List.contains Nat less xs query))

private def inserted (query : Nat) (xs : Omega.List Nat) : _root_.List Nat :=
  let rec values : Omega.List Nat → _root_.List Nat
    | .nil => .nil
    | .cons a as => .cons a (values as)
  values (@Omega.List.insert Nat less query xs)

#guard flags 2 (.cons 3 .nil) == (true, true)
#guard flags 2 (.cons 1 (.cons 3 .nil)) == (true, true)
#guard flags 3 (.cons 1 (.cons 2 .nil)) == (false, false)
#guard flags 1 .nil == (false, false)
#guard inserted 2 (.cons 3 .nil) == .cons 3 .nil
#guard inserted 2 (.cons 1 (.cons 3 .nil)) == .cons 1 (.cons 3 .nil)
#guard inserted 3 (.cons 1 (.cons 2 .nil)) == .cons 3 (.cons 1 (.cons 2 .nil))
#guard inserted 1 .nil == .cons 1 .nil
