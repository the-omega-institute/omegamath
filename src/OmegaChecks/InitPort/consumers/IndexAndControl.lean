module
prelude
public import OmegaInit.GetElem
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Control.Basic

namespace OmegaChecks.IndexAndControl

public theorem checked (xs : Omega.List α) (i : Omega.Nat) (h : Omega.LT.lt i xs.length) :
    Omega.Eq xs[i] (Omega.GetElem.getElem xs i h) := Omega.rfl

public theorem witnessed (xs : Omega.List α) (i : Omega.Nat) (h : Omega.LT.lt i xs.length) :
    Omega.Eq (xs[i]'h) (Omega.GetElem.getElem xs i h) := Omega.rfl

public theorem optional (xs : Omega.List α) (i : Omega.Nat) :
    Omega.Eq (xs[i]?) (Omega.GetElem?.getElem? xs i) := Omega.rfl

public theorem forced [Omega.Inhabited α] (xs : Omega.List α) (i : Omega.Nat) :
    Omega.Eq (xs[i]!) (Omega.GetElem?.getElem! xs i) := Omega.rfl

public theorem finBound {n m : Omega.Nat} (i : Omega.Fin n) (h : Omega.LE.le n m) :
    Omega.LT.lt i.val m := by get_elem_tactic_extensible

public theorem mapRev {m : Type → Type} [Omega.Functor m] (v : m α) (f : α → β) :
    Omega.Eq (v <&> f) (Omega.Functor.mapRev v f) := Omega.rfl

public theorem orM {m : Type → Type} [Omega.Monad m] {β : Type} [Omega.ToBool β] (a b : m β) :
    Omega.Eq (a <||> b) (Omega.orM a b) := Omega.rfl

public theorem andM {m : Type → Type} [Omega.Monad m] {β : Type} [Omega.ToBool β] (a b : m β) :
    Omega.Eq (a <&&> b) (Omega.andM a b) := Omega.rfl

public theorem kleisliRight {m : Type → Type} [Omega.Bind m] (f : α → m β) (g : β → m γ) :
    Omega.Eq (f >=> g) (Omega.Bind.kleisliRight f g) := Omega.rfl

public theorem kleisliLeft {m : Type → Type} [Omega.Bind m] (f : β → m γ) (g : α → m β) :
    Omega.Eq (f <=< g) (Omega.Bind.kleisliLeft f g) := Omega.rfl

public theorem bindLeft {m : Type → Type} [Omega.Bind m] (f : α → m β) (v : m α) :
    Omega.Eq (f =<< v) (Omega.Bind.bindLeft f v) := Omega.rfl

end OmegaChecks.IndexAndControl
