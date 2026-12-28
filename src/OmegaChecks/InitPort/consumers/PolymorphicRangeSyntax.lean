module
prelude
public import OmegaInit.Data.Range.Polymorphic.PRange

example (a b : α) : Omega.Eq ((a...=b) : Omega.Std.Rcc α) (Omega.Std.Rcc.mk a b) := Omega.rfl
example (b : α) : Omega.Eq ((*...=b) : Omega.Std.Ric α) (Omega.Std.Ric.mk b) := Omega.rfl
example (a : α) : Omega.Eq ((a...*) : Omega.Std.Rci α) (Omega.Std.Rci.mk a) := Omega.rfl
example {α : Type} : Omega.Eq ((*...*) : Omega.Std.Rii α) (Omega.Std.Rii.mk) := Omega.rfl
example (a b : α) : Omega.Eq ((a<...=b) : Omega.Std.Roc α) (Omega.Std.Roc.mk a b) := Omega.rfl
example (a : α) : Omega.Eq ((a<...*) : Omega.Std.Roi α) (Omega.Std.Roi.mk a) := Omega.rfl
example (a b : α) : Omega.Eq ((a...<b) : Omega.Std.Rco α) (Omega.Std.Rco.mk a b) := Omega.rfl
example (a b : α) : Omega.Eq ((a...b) : Omega.Std.Rco α) (Omega.Std.Rco.mk a b) := Omega.rfl
example (b : α) : Omega.Eq ((*...<b) : Omega.Std.Rio α) (Omega.Std.Rio.mk b) := Omega.rfl
example (b : α) : Omega.Eq ((*...b) : Omega.Std.Rio α) (Omega.Std.Rio.mk b) := Omega.rfl
example (a b : α) : Omega.Eq ((a<...<b) : Omega.Std.Roo α) (Omega.Std.Roo.mk a b) := Omega.rfl
example (a b : α) : Omega.Eq ((a<...b) : Omega.Std.Roo α) (Omega.Std.Roo.mk a b) := Omega.rfl

example (f g : α → β) (a b : α) :
    Omega.Eq (f a ...< g b) (Omega.Std.Rco.mk (f a) (g b)) := Omega.rfl
