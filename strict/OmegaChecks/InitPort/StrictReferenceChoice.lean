module
prelude
public import OmegaInit.System.ST

namespace OmegaStrictReference

public abbrev Choice := (α : Type) → Omega.Nonempty α → α

private noncomputable def world : Omega.Void Omega.Unit := Omega.Void.mk (Omega.PUnit.unit : Omega.Unit)

private noncomputable def address : Omega.ST.RefPointed.type :=
  (Omega.ST.Prim.mkRef (Omega.PUnit.unit : Omega.Unit) world).val.ref

/-- The physical handle field and the world are independent of the requested payload type. -/
public noncomputable def selector
    (read : {α : Type} → Omega.ST.Ref Omega.Unit α → Omega.ST Omega.Unit α) : Choice :=
  fun α h => (read (α := α) ⟨address, h⟩ world).val

/-- A selector supplies the sealed logical fallback for taking a cell.
The native operation removes the live payload from that particular cell. -/
public noncomputable def logicalPrimTake (choice : Choice) {σ α : Type}
    (r : @& Omega.ST.Ref σ α) : Omega.ST σ α :=
  Omega.ST.pure (choice α r.h)

/-- Lift the logical fallback at the same monad and state parameters as the public operation. -/
public noncomputable def logicalTake (choice : Choice) {σ : Type} {m : Type → Type}
    [lift : Omega.MonadLiftT (Omega.ST σ) m] {α : Type} (r : Omega.ST.Ref σ α) : m α :=
  lift.monadLift (logicalPrimTake choice r)

/-- The callback extracts the result type from the same choice of payload. -/
public noncomputable def logicalModifyGetUnsafe (choice : Choice) {σ α β : Type}
    (r : Omega.ST.Ref σ α) (f : α → Omega.Prod β α) : Omega.ST σ β :=
  Omega.ST.pure (f (choice α r.h)).fst

/-- At the concrete world, the successful return field must inhabit the requested type. -/
public noncomputable def Lean.Order.ST.bot'
    (bottom : {α σ : Type} → [Omega.Nonempty α] → Omega.Void σ → Omega.ST.Out σ α) : Choice :=
  fun α h => (@bottom α Omega.Unit h world).val

/-- With an empty success type the error field must inhabit the requested type. -/
public noncomputable def Lean.Order.EST.bot
    (bottom : {ε σ α : Type} → [Omega.Nonempty ε] → Omega.EST ε σ α) : Choice :=
  fun α h => match @bottom α Omega.Unit Omega.Empty h world with
    | .ok impossible _ => impossible.elim
    | .error element _ => element

end OmegaStrictReference
