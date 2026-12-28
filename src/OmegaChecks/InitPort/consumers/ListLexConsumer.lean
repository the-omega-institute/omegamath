module
prelude
import OmegaInit.Data.List.Lex

namespace Omega

private def one : List Nat := .cons 1 .nil
private def two : List Nat := .cons 2 .nil

example : Eq (List.lex one two) Bool.true := rfl
example : Eq (two.lex one) Bool.false := rfl
example : Eq (one.lex one) Bool.false := rfl
example : Eq (Omega.List.lex one two (fun _ _ => Bool.false)) Bool.false := rfl
example : Eq ((List.lex one : List Nat → Bool) two) Bool.true := rfl

example {α : Type u} [BEq α] (xs ys : List α) (cmp : α → α → Bool) :
    Eq (xs.lex ys cmp) (List.lex xs ys (lt := cmp)) := rfl

example {α : Type u} [BEq α] [LT α] [DecidableLT α] (xs ys : List α) :
    Eq (xs.lex ys) (List.lex xs ys (fun a b => @Decidable.decide (LT.lt a b) _)) := rfl

end Omega
