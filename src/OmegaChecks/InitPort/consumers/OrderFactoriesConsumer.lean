module
prelude
import OmegaInit.Data.Order.Factories

namespace Omega
open _root_.Omega.Std

section
variable {α : Type u} [i : LE α] [t : Trans i.le i.le i.le]
  [r : Std.Refl i.le] [s : Std.Antisymm i.le] [o : Std.Total i.le]

example : Std.IsPreorder α := Std.IsPreorder.of_le
example : Std.IsPartialOrder α := Std.IsPartialOrder.of_le
example : Std.IsLinearPreorder α := Std.IsLinearPreorder.of_le
example : Std.IsLinearOrder α := Std.IsLinearOrder.of_le
example : Std.IsLinearOrder α := Std.IsLinearOrder.of_le (le_trans := t)
end

section
variable {α : Type u} [i : LE α] [Trans i.le i.le i.le]
variable [m : Min α] [Std.LawfulOrderInf α] [Std.MinEqOr α]

example : Std.LawfulOrderMin α := Std.LawfulOrderMin.of_le_min_iff
example (left : ∀ a b : α, i.le (m.min a b) a) (right : ∀ a b : α, i.le (m.min a b) b) :
    Std.LawfulOrderMin α := Std.LawfulOrderMin.of_min_le left right
end

section
variable {α : Type u} [i : LE α] [Trans i.le i.le i.le]
variable [m : Max α] [Std.LawfulOrderSup α] [Std.MaxEqOr α]

-- The pinned first default names the infimum law. Supply the supremum law explicitly.
example : Std.LawfulOrderMax α := Std.LawfulOrderMax.of_max_le_iff Std.LawfulOrderSup.max_le_iff
example (left : ∀ a b : α, i.le a (m.max a b)) (right : ∀ a b : α, i.le b (m.max a b)) :
    Std.LawfulOrderMax α := Std.LawfulOrderMax.of_le_max left right
end

example {α : Type u} [i : LT α] (a b : α) :
    Eq ((LE.ofLT α).le a b) (Not (i.lt b a)) := rfl

end Omega
