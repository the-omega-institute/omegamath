module
prelude
public import OmegaInit.Core

/-! Dependent elimination with recovered representatives or stable subsingleton fibers. -/

namespace Omega.StrictQuotient

@[expose] public def representative {α : Sort u} {r : α → α → Prop}
    (reflects : ∀ a b, r a b → Eq a b) (q : Quot r) : α :=
  Quot.lift (fun a => a) reflects q

public theorem mk_representative {α : Sort u} {r : α → α → Prop}
    (reflects : ∀ a b, r a b → Eq a b) (q : Quot r) :
    Eq (Quot.mk r (representative reflects q)) q :=
  Quot.ind (β := fun x => Eq (Quot.mk r (representative reflects x)) x) (fun _ => Omega.rfl) q

/-- With an equality-reflecting relation the branch can return data in any dependent fiber. -/
@[expose] public def recOn {α : Sort u} {r : α → α → Prop} {F : Quot r → Sort v}
    (reflects : ∀ a b, r a b → Eq a b) (q : Quot r) (branch : (a : α) → F (Quot.mk r a)) : F q :=
  Eq.ndrec (motive := F) (branch (representative reflects q)) (mk_representative reflects q)

@[expose] public def pliftOn {α : Sort u} {r : α → α → Prop} {β : Sort v}
    (reflects : ∀ a b, r a b → Eq a b) (q : Quot r)
    (branch : (a : α) → Eq q (Quot.mk r a) → β) : β :=
  branch (representative reflects q) (mk_representative reflects q).symm

public theorem recOn_mk {α : Sort u} {r : α → α → Prop} {F : Quot r → Sort v}
    (reflects : ∀ a b, r a b → Eq a b) (a : α) (branch : (b : α) → F (Quot.mk r b)) :
    Eq (recOn reflects (Quot.mk r a) branch) (branch a) := Omega.rfl

public theorem pliftOn_mk {α : Sort u} {r : α → α → Prop} {β : Sort v}
    (reflects : ∀ a b, r a b → Eq a b) (a : α)
    (branch : (b : α) → Eq (Quot.mk r a) (Quot.mk r b) → β) :
    Eq (pliftOn reflects (Quot.mk r a) branch) (branch a Omega.rfl) := Omega.rfl

/-- The input decision tests the original setoid relation on the recovered representatives. -/
@[expose] public def decidableEq {α : Sort u} {s : Setoid α}
    (reflects : ∀ a b, s.r a b → Eq a b) (dec : ∀ a b, Decidable (s.r a b))
    (x y : Quotient s) : Decidable (Eq x y) :=
  let a := representative reflects x
  let b := representative reflects y
  @decidable_of_decidable_of_iff _ _ (dec a b) (Iff.intro (fun h => (mk_representative reflects x).symm.trans
      ((congrArg (Quot.mk s.r) (reflects a b h)).trans (mk_representative reflects y)))
    (fun same => Eq.ndrec (motive := s.r a) (s.iseqv.refl a) (congrArg (representative reflects) same)))

public theorem decide_mk {α : Sort u} {s : Setoid α}
    (reflects : ∀ a b, s.r a b → Eq a b) (dec : ∀ a b, Decidable (s.r a b)) (a b : α) :
    Eq (@Decidable.decide _ (decidableEq reflects dec (Quotient.mk s a) (Quotient.mk s b)))
      (@Decidable.decide _ (dec a b)) :=
  Omega.rfl

/-- Eliminate into subsingleton fibers whose types agree on related representatives. -/
@[expose] public def recOnSubsingleton {α : Sort u} {r : α → α → Prop} {F : Quot r → Sort v}
    (stable : ∀ a b, r a b → Eq (F (Quot.mk r a)) (F (Quot.mk r b)))
    (single : ∀ a, Subsingleton (F (Quot.mk r a))) (q : Quot r)
    (branch : (a : α) → F (Quot.mk r a)) : F q :=
  Quot.hrecOn q branch (fun a b rel => heq_of_eqRec_eq (stable a b rel)
    (@Subsingleton.elim _ (single b) _ (branch b)))

public theorem recOnSubsingleton_mk {α : Sort u} {r : α → α → Prop} {F : Quot r → Sort v}
    (stable : ∀ a b, r a b → Eq (F (Quot.mk r a)) (F (Quot.mk r b)))
    (single : ∀ a, Subsingleton (F (Quot.mk r a))) (a : α)
    (branch : (b : α) → F (Quot.mk r b)) :
    Eq (recOnSubsingleton stable single (Quot.mk r a) branch) (branch a) :=
  @Subsingleton.elim _ (single a) _ _

/-- Change either representative in a binary subsingleton fiber. -/
@[expose] public def recOnSubsingleton₂ {α : Sort u} {β : Sort v}
    {r : α → α → Prop} {s : β → β → Prop} {F : Quot r → Quot s → Sort w}
    (left : ∀ a a' b, r a a' → Eq (F (Quot.mk r a) (Quot.mk s b)) (F (Quot.mk r a') (Quot.mk s b)))
    (right : ∀ a b b', s b b' → Eq (F (Quot.mk r a) (Quot.mk s b)) (F (Quot.mk r a) (Quot.mk s b')))
    (single : ∀ a b, Subsingleton (F (Quot.mk r a) (Quot.mk s b)))
    (x : Quot r) (y : Quot s) (branch : (a : α) → (b : β) → F (Quot.mk r a) (Quot.mk s b)) : F x y :=
  recOnSubsingleton (F := fun t => F t y)
    (fun a a' h => Quot.ind (β := fun t => Eq (F (Quot.mk r a) t) (F (Quot.mk r a') t)) (fun b => left a a' b h) y)
    (fun a => Quot.ind (β := fun t => Subsingleton (F (Quot.mk r a) t)) (single a) y)
    x (fun a => recOnSubsingleton (right a) (single a) y (branch a))

public theorem recOnSubsingleton₂_mk {α : Sort u} {β : Sort v}
    {r : α → α → Prop} {s : β → β → Prop} {F : Quot r → Quot s → Sort w}
    (left : ∀ a a' b, r a a' → Eq (F (Quot.mk r a) (Quot.mk s b)) (F (Quot.mk r a') (Quot.mk s b)))
    (right : ∀ a b b', s b b' → Eq (F (Quot.mk r a) (Quot.mk s b)) (F (Quot.mk r a) (Quot.mk s b')))
    (single : ∀ a b, Subsingleton (F (Quot.mk r a) (Quot.mk s b))) (a : α) (b : β)
    (branch : (a : α) → (b : β) → F (Quot.mk r a) (Quot.mk s b)) :
    Eq (recOnSubsingleton₂ left right single (Quot.mk r a) (Quot.mk s b) branch) (branch a b) :=
  @Subsingleton.elim _ (single a b) _ _

end Omega.StrictQuotient
