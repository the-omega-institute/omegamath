module
prelude
import OmegaMath
#check Omega.Nat.fib
example {α : Type u} (xs ys : Omega.Array α) :
    Omega.Eq (Omega.Array.append xs ys)
      (Omega.Array.foldl Omega.Array.push xs ys Omega.Nat.zero (Omega.Array.size ys)) := Omega.rfl
example {α : Type u} {β : Type v} (f : α → β) (xs : Omega.Array α) :
    Omega.Eq (Omega.Array.map f xs) (@Omega.Array.mapM α β Omega.Id Omega.Id.instMonad f xs) := Omega.rfl
example (a b : Omega.Nat) :
    Omega.Eq ({ fst := a, snd := b } : Omega.Prod Omega.Nat Omega.Nat).fst a := Omega.rfl
example (p : Omega.Prod Omega.Nat Omega.Nat) (b : Omega.Nat) :
    Omega.Eq ({ p with snd := b }).snd b := Omega.rfl
example {p q : Prop} (h : Omega.And p q) : p := h.left
example {p q : Prop} (pq : p → q) (qp : q → p) : Omega.Iff p q := { mp := pq, mpr := qp }
example {p q : Prop} (h : Omega.Iff p q) : q → p := h.mpr
example {n m : Omega.Nat} (h : Omega.Nat.le n m) :
    Omega.Or (Omega.Eq n m) (Omega.Nat.lt n m) :=
  match h with
  | .refl => .inl Omega.rfl
  | .step g => .inr (Omega.Nat.succ_le_succ g)
example {p q : Prop} (h : Omega.Or p q) : Omega.Or q p :=
  match h with
  | .inl a => .inr a
  | .inr b => .inl b
example {α : Sort u} (h : Omega.Nonempty α) : Omega.Exists fun _ : α => Omega.True :=
  match h with
  | .intro a => .intro a Omega.True.intro
example {α : Sort u} {P : α → Prop} (h : Omega.Exists P) : Omega.Nonempty α :=
  match h with
  | .intro a _ => .intro a
example {p : Prop} (d : Omega.Decidable p) : Omega.Eq d d :=
    Omega.Decidable.falseTrueCases (fun _ => Omega.rfl) (fun _ => Omega.rfl) d
example {p : Prop} (h : p) :
    Omega.Eq (@Omega.decide p (Omega.isTrue h)) Omega.true := Omega.rfl
def decisionTag {p : Prop} (d : Omega.Decidable p) : Omega.Bool :=
  match d with
  | Omega.isTrue _ => Omega.true
  | Omega.isFalse _ => Omega.false
example {p : Prop} (h : p) : Omega.Eq (decisionTag (Omega.isTrue h)) Omega.true := Omega.rfl
example {p : Prop} (h : Omega.Not p) : Omega.Eq (decisionTag (Omega.isFalse h)) Omega.false := Omega.rfl
def bothTrue : Omega.Bool → Omega.Bool → Omega.Bool
  | Omega.true, Omega.true => Omega.true
  | _, _ => Omega.false
example : Omega.Eq (bothTrue Omega.true Omega.true) Omega.true := Omega.rfl
example : Omega.Eq (bothTrue Omega.false Omega.true) Omega.false := Omega.rfl
