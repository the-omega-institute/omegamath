import OmegaInit.Data.List.Scan.Basic

private def inputs : Omega.List Nat := .cons 1 (.cons 2 (.cons 3 .nil))
private def digits (a b : Nat) := a * 10 + b
private def values : Omega.List Nat → _root_.List Nat
  | .nil => .nil
  | .cons a xs => .cons a (values xs)

private def leftValues : _root_.List Nat := .cons 0 (.cons 1 (.cons 12 (.cons 123 .nil)))
private def rightValues : _root_.List Nat := .cons 60 (.cons 50 (.cons 30 (.cons 0 .nil)))
private def emptyValues : _root_.List Nat := .cons 8 .nil
private def rightTraceValues : _root_.List Nat := .cons 321 (.cons 32 (.cons 3 (.cons 0 .nil)))

#guard values (Omega.List.scanl digits 0 inputs) == leftValues
#guard values (Omega.List.scanr digits 0 inputs) == rightValues
#guard values (@Omega.List.scanlM Omega.Id _ _ Omega.Id.instMonad digits 8 .nil) == emptyValues
#guard values (@Omega.List.scanrM Omega.Id _ _ Omega.Id.instMonad digits 8 .nil) == emptyValues

private abbrev Trace (α : Type) := Nat → α × Nat

@[instance_reducible] private def traceMonad : Omega.Monad Trace where
  pure a s := (a, s)
  bind action next s :=
    let (a, t) := action s
    next a t

private def leftStep (acc digit s : Nat) : Nat × Nat := (digits acc digit, digits s digit)
private def rightStep (digit acc s : Nat) : Nat × Nat := (digits acc digit, digits s digit)

#guard (let (xs, trace) := @Omega.List.scanlM Trace _ _ traceMonad leftStep 0 inputs 0
        (values xs, trace)) == (leftValues, 123)
#guard (let (xs, trace) := @Omega.List.scanrM Trace _ _ traceMonad rightStep 0 inputs 0
        (values xs, trace)) == (rightTraceValues, 321)
