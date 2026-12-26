/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Prelude
public import OmegaMath.Algebra.Group.Operations
public import OmegaMath.Data.Ratio

/-!
Omega original.

A binary routing network of controlled negations, for every address depth. The
network sends one enable bit to the addressed leaf. A query routes, reads every
leaf into a register and routes back. It keeps the address and the workspace,
and it is a bijection with an explicit inverse network. Register values lie in
any group, commutative or not.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability.ReversibleRouting

/-- Binary addresses of a given depth. The only address of depth zero is empty. -/
def Address : Nat → Type := Nat.rec Unit (fun _ tail => Prod Bool tail)

/-- Workspace wires. Each level of depth doubles their number. -/
def Wires : Nat → Type := Nat.rec Bool (fun _ half => Prod half half)

private theorem pair {A B : Type} {x y : Prod A B} (h : Eq x.1 y.1) (k : Eq x.2 y.2) : Eq x y :=
  (congrArg (fun a => Prod.mk a x.2) h).trans (congrArg (Prod.mk y.1) k)

/-- Negate the target bit when the control bit is set. -/
def controlledNot (control target : Bool) : Bool := Bool.rec target target.not control

private theorem controlledNot_twice (b x : Bool) :
    Eq (controlledNot b (controlledNot b x)) x :=
  Bool.rec (motive := fun b => Eq (controlledNot b (controlledNot b x)) x) rfl
    (Bool.rec (motive := fun x : Bool => Eq x.not.not x) rfl rfl x) b

/-- The wire that carries the input of a network of a given depth. -/
def root : (n : Nat) → Wires n → Bool :=
  Nat.rec (fun w => w) (fun n ih (w : Prod (Wires n) (Wires n)) => ih w.1)

/-- The input wire has the given value and every other wire is clear. -/
def clean : (n : Nat) → Bool → Wires n :=
  Nat.rec (fun e => e) (fun _ ih e => Prod.mk (ih e) (ih .false))

/-- A controlled negation of the input wire. -/
def flipRoot : (n : Nat) → Bool → Wires n → Wires n :=
  Nat.rec controlledNot (fun n ih b (w : Prod (Wires n) (Wires n)) => Prod.mk (ih b w.1) w.2)

private theorem flipRoot_twice (n : Nat) :
    ∀ (b : Bool) (w : Wires n), Eq (flipRoot n b (flipRoot n b w)) w :=
  Nat.rec (motive := fun n => ∀ (b : Bool) (w : Wires n), Eq (flipRoot n b (flipRoot n b w)) w)
    controlledNot_twice
    (fun n ih b (w : Prod (Wires n) (Wires n)) =>
      pair (x := flipRoot n.succ b (flipRoot n.succ b w)) (y := w) (ih b w.1) rfl) n

/-- One branching of the network. The address bit and the left input together control a
negation of the right input, and then the right input controls a negation of the left one. -/
def split (n : Nat) (b : Bool) (w : Prod (Wires n) (Wires n)) : Prod (Wires n) (Wires n) :=
  let r := flipRoot n (b.and (root n w.1)) w.2
  Prod.mk (flipRoot n (root n r) w.1) r

/-- The two controlled negations of a branching in the opposite order. -/
def unsplit (n : Nat) (b : Bool) (w : Prod (Wires n) (Wires n)) : Prod (Wires n) (Wires n) :=
  let l := flipRoot n (root n w.2) w.1
  Prod.mk l (flipRoot n (b.and (root n l)) w.2)

private theorem unsplit_split (n : Nat) (b : Bool) (w : Prod (Wires n) (Wires n)) :
    Eq (unsplit n b (split n b w)) w :=
  let c := fun l : Wires n => b.and (root n l)
  let r := flipRoot n (c w.1) w.2
  have hl : Eq (flipRoot n (root n r) (flipRoot n (root n r) w.1)) w.1 :=
    flipRoot_twice n (root n r) w.1
  pair hl ((congrArg (fun l => flipRoot n (c l) r) hl).trans (flipRoot_twice n (c w.1) w.2))

private theorem split_unsplit (n : Nat) (b : Bool) (w : Prod (Wires n) (Wires n)) :
    Eq (split n b (unsplit n b w)) w :=
  let l := flipRoot n (root n w.2) w.1
  let c := b.and (root n l)
  have hr : Eq (flipRoot n c (flipRoot n c w.2)) w.2 := flipRoot_twice n c w.2
  pair ((congrArg (fun r => flipRoot n (root n r) l) hr).trans
    (flipRoot_twice n (root n w.2) w.1)) hr

/-- The routing network, defined on every workspace state. It branches on the first
address bit and then routes both halves with the remaining bits. -/
def route : (n : Nat) → Address n → Wires n → Wires n :=
  Nat.rec (fun _ w => w) (fun n ih (a : Prod Bool (Address n)) (w : Prod (Wires n) (Wires n)) =>
    Prod.mk (ih a.2 (split n a.1 w).1) (ih a.2 (split n a.1 w).2))

/-- The routing network run backwards. -/
def unroute : (n : Nat) → Address n → Wires n → Wires n :=
  Nat.rec (fun _ w => w) (fun n ih (a : Prod Bool (Address n)) (w : Prod (Wires n) (Wires n)) =>
    unsplit n a.1 (Prod.mk (ih a.2 w.1) (ih a.2 w.2)))

/-- Running the routing network backwards undoes it on every workspace state. -/
theorem unroute_route (n : Nat) :
    ∀ (a : Address n) (w : Wires n), Eq (unroute n a (route n a w)) w :=
  Nat.rec (motive := fun n => ∀ (a : Address n) (w : Wires n), Eq (unroute n a (route n a w)) w)
    (fun _ _ => rfl)
    (fun n ih (a : Prod Bool (Address n)) (w : Prod (Wires n) (Wires n)) =>
      (congrArg (unsplit n a.1) (pair
        (x := Prod.mk (unroute n a.2 (route n a.2 (split n a.1 w).1))
          (unroute n a.2 (route n a.2 (split n a.1 w).2)))
        (ih a.2 (split n a.1 w).1) (ih a.2 (split n a.1 w).2))).trans
        (unsplit_split n a.1 w)) n

/-- The routing network undoes its own backward run on every workspace state. -/
theorem route_unroute (n : Nat) :
    ∀ (a : Address n) (w : Wires n), Eq (route n a (unroute n a w)) w :=
  Nat.rec (motive := fun n => ∀ (a : Address n) (w : Wires n), Eq (route n a (unroute n a w)) w)
    (fun _ _ => rfl)
    (fun n ih (a : Prod Bool (Address n)) (w : Prod (Wires n) (Wires n)) =>
      let v : Prod (Wires n) (Wires n) := Prod.mk (unroute n a.2 w.1) (unroute n a.2 w.2)
      (congrArg (fun s : Prod (Wires n) (Wires n) =>
          Prod.mk (route n a.2 s.1) (route n a.2 s.2)) (split_unsplit n a.1 v)).trans
        (pair (ih a.2 w.1) (ih a.2 w.2))) n

/-- The value `x` when the bit is clear and `y` when it is set. -/
def select {A : Type u} (x y : A) (b : Bool) : A := Bool.rec x y b

/-- The wire of a workspace that belongs to a leaf address. -/
def leaf : (n : Nat) → Wires n → Address n → Bool :=
  Nat.rec (fun w _ => w) (fun n ih (w : Prod (Wires n) (Wires n)) (a : Prod Bool (Address n)) =>
    ih (select w.1 w.2 a.1) a.2)

private theorem root_clean (n : Nat) (e : Bool) : Eq (root n (clean n e)) e :=
  Nat.rec (motive := fun n => Eq (root n (clean n e)) e) rfl (fun _ ih => ih) n

private theorem flipRoot_clean (n : Nat) (b e : Bool) :
    Eq (flipRoot n b (clean n e)) (clean n (controlledNot b e)) :=
  Nat.rec (motive := fun n => Eq (flipRoot n b (clean n e)) (clean n (controlledNot b e))) rfl
    (fun n ih => congrArg (fun w : Wires n => Prod.mk w (clean n .false)) ih) n

private theorem split_clean (n : Nat) (b e : Bool) :
    Eq (split n b (clean n.succ e))
      (Prod.mk (clean n (select e .false b)) (clean n (select .false e b))) :=
  have right : Eq (split n b (clean n.succ e)).2 (clean n (select .false e b)) :=
    (congrArg (fun c => flipRoot n (b.and c) (clean n .false)) (root_clean n e)).trans
      ((flipRoot_clean n (b.and e) .false).trans (congrArg (clean n)
        (Bool.rec (motive := fun b => Eq (controlledNot (b.and e) .false) (select .false e b)) rfl
          (Bool.rec (motive := fun e => Eq (controlledNot (Bool.true.and e) .false) e) rfl rfl e)
          b)))
  have left : Eq (split n b (clean n.succ e)).1 (clean n (select e .false b)) :=
    (congrArg (fun r => flipRoot n (root n r) (clean n e)) right).trans
      ((congrArg (fun c => flipRoot n c (clean n e)) (root_clean n (select .false e b))).trans
        ((flipRoot_clean n (select .false e b) e).trans (congrArg (clean n)
          (Bool.rec
            (motive := fun b => Eq (controlledNot (select .false e b) e) (select e .false b)) rfl
            (Bool.rec (motive := fun e => Eq (controlledNot e e) .false) rfl rfl e) b))))
  pair left right

private theorem route_clean_succ (n : Nat) (a : Prod Bool (Address n)) (e : Bool) :
    Eq (route n.succ a (clean n.succ e))
      (Prod.mk (route n a.2 (clean n (select e .false a.1)))
        (route n a.2 (clean n (select .false e a.1)))) :=
  congrArg (fun s : Prod (Wires n) (Wires n) => Prod.mk (route n a.2 s.1) (route n a.2 s.2))
    (split_clean n a.1 e)

private theorem route_clean_idle (n : Nat) :
    ∀ a i : Address n, Eq (leaf n (route n a (clean n .false)) i) .false :=
  Nat.rec (motive := fun n => ∀ a i : Address n, Eq (leaf n (route n a (clean n .false)) i) .false)
    (fun _ _ => rfl)
    (fun n ih (a : Prod Bool (Address n)) (i : Prod Bool (Address n)) =>
      let idle := fun b : Bool => (Bool.rec
        (motive := fun b => Eq (select Bool.false .false b) .false) rfl rfl b :
          Eq (select Bool.false .false b) .false)
      let half := fun s : Wires n =>
        Eq (leaf n s i.2) .false
      let halves := Eq.subst (motive := fun e => half (route n a.2 (clean n e)))
        (idle a.1).symm (ih a.2 i.2)
      (congrArg (fun w => leaf n.succ w i) (route_clean_succ n a .false)).trans
        (Bool.rec (motive := fun c => Eq (leaf n (select
          (route n a.2 (clean n (select Bool.false .false a.1)))
          (route n a.2 (clean n (select Bool.false .false a.1))) c) i.2) .false)
          halves halves i.1)) n

/-- From a clean workspace the addressed leaf receives the enable bit and every other
leaf stays clear. -/
theorem route_clean_leaf (n : Nat) : ∀ (a : Address n) (e : Bool),
    And (Eq (leaf n (route n a (clean n e)) a) e)
      (∀ i : Address n, Not (Eq i a) → Eq (leaf n (route n a (clean n e)) i) .false) :=
  Nat.rec (motive := fun n => ∀ (a : Address n) (e : Bool),
      And (Eq (leaf n (route n a (clean n e)) a) e)
        (∀ i : Address n, Not (Eq i a) → Eq (leaf n (route n a (clean n e)) i) .false))
    (fun _ _ => And.intro rfl (fun _ h => False.elim (h rfl)))
    (fun n ih (a : Prod Bool (Address n)) e =>
      let halves := fun b : Bool => (Prod.mk (route n a.2 (clean n (select e .false b)))
        (route n a.2 (clean n (select .false e b))) : Prod (Wires n) (Wires n))
      let read := fun (b : Bool) (i : Prod Bool (Address n)) =>
        leaf n (select (halves b).1 (halves b).2 i.1) i.2
      let readAt := fun i : Prod Bool (Address n) =>
        (congrArg (fun w => leaf n.succ w i) (route_clean_succ n a e) :
          Eq (leaf n.succ (route n.succ a (clean n.succ e)) i) (read a.1 i))
      And.intro
        ((readAt a).trans (Bool.rec (motive := fun b => Eq (read b (Prod.mk b a.2)) e)
          (ih a.2 e).left (ih a.2 e).left a.1))
        (fun (i : Prod Bool (Address n)) h => (readAt i).trans
          ((Bool.rec (motive := fun b => ∀ c, Not (Eq (Prod.mk c i.2) (Prod.mk b a.2)) →
              Eq (read b (Prod.mk c i.2)) .false)
            (Bool.rec
              (motive := fun c => Not (Eq (Prod.mk c i.2) (Prod.mk Bool.false a.2)) →
                Eq (read .false (Prod.mk c i.2)) .false)
              (fun h => (ih a.2 e).right i.2 (fun e => h (congrArg (Prod.mk Bool.false) e)))
              (fun _ => route_clean_idle n a.2 i.2))
            (Bool.rec
              (motive := fun c => Not (Eq (Prod.mk c i.2) (Prod.mk Bool.true a.2)) →
                Eq (read .true (Prod.mk c i.2)) .false)
              (fun _ => route_clean_idle n a.2 i.2)
              (fun h => (ih a.2 e).right i.2 (fun e => h (congrArg (Prod.mk Bool.true) e))))
            a.1) i.1 h))) n

section Query

variable {A : Type u} (G : AddGroup A)

/-- The sum of the entries whose leaves are set, in the order of the addresses. -/
def readAmount : (n : Nat) → (Address n → A) → Wires n → A :=
  Nat.rec (fun D w => select G.zero (D Unit.unit) w)
    (fun n ih (D : Prod Bool (Address n) → A) (w : Prod (Wires n) (Wires n)) =>
      G.add (ih (fun a => D (Prod.mk .false a)) w.1) (ih (fun a => D (Prod.mk .true a)) w.2))

/-- Add every entry whose leaf is set to the register, one leaf after the other. -/
def readLeaves : (n : Nat) → (Address n → A) → Wires n → A → A :=
  Nat.rec (fun D w r => select r (G.add r (D Unit.unit)) w)
    (fun n ih (D : Prod Bool (Address n) → A) (w : Prod (Wires n) (Wires n)) r =>
      ih (fun a => D (Prod.mk .true a)) w.2 (ih (fun a => D (Prod.mk .false a)) w.1 r))

/-- Subtract the entries whose leaves are set, in the opposite order. -/
def unreadLeaves : (n : Nat) → (Address n → A) → Wires n → A → A :=
  Nat.rec (fun D w r => select r (G.sub r (D Unit.unit)) w)
    (fun n ih (D : Prod Bool (Address n) → A) (w : Prod (Wires n) (Wires n)) r =>
      ih (fun a => D (Prod.mk .false a)) w.1 (ih (fun a => D (Prod.mk .true a)) w.2 r))

variable {G}

private theorem addZero (laws : G.Laws) (a : A) : Eq (G.add a G.zero) a :=
  let s := G.sub a G.zero
  have restore := AddGroup.subAddCancel laws a G.zero
  (congrArg (fun t => G.add t G.zero) restore.symm).trans
    ((laws.left s G.zero G.zero).trans
      ((congrArg (G.add s) (laws.right.left G.zero)).trans restore))

private theorem addSubCancel (laws : G.Laws) (a b : A) : Eq (G.sub (G.add a b) b) a :=
  (laws.left a b (G.neg b)).trans
    ((congrArg (G.add a) (AddGroup.addNegCancel laws b)).trans (addZero laws a))

/-- Reading the leaves one by one adds the read amount to the register. -/
theorem readLeaves_eq (laws : G.Laws) (n : Nat) : ∀ (D : Address n → A) (w : Wires n) (r : A),
    Eq (readLeaves G n D w r) (G.add r (readAmount G n D w)) :=
  Nat.rec (motive := fun n => ∀ (D : Address n → A) (w : Wires n) (r : A),
      Eq (readLeaves G n D w r) (G.add r (readAmount G n D w)))
    (fun D w r => Bool.rec (motive := fun w => Eq (select r (G.add r (D Unit.unit)) w)
        (G.add r (select G.zero (D Unit.unit) w))) (addZero laws r).symm rfl w)
    (fun n ih (D : Prod Bool (Address n) → A) (w : Prod (Wires n) (Wires n)) r =>
      let x := readAmount G n (fun a => D (Prod.mk .false a)) w.1
      let y := readAmount G n (fun a => D (Prod.mk .true a)) w.2
      (congrArg (readLeaves G n (fun a => D (Prod.mk .true a)) w.2) (ih _ w.1 r)).trans
        ((ih _ w.2 (G.add r x)).trans (laws.left r x y))) n

private theorem unread_read (laws : G.Laws) (n : Nat) :
    ∀ (D : Address n → A) (w : Wires n) (r : A),
    Eq (unreadLeaves G n D w (readLeaves G n D w r)) r :=
  Nat.rec (motive := fun n => ∀ (D : Address n → A) (w : Wires n) (r : A),
      Eq (unreadLeaves G n D w (readLeaves G n D w r)) r)
    (fun D w r => Bool.rec (motive := fun w => Eq (unreadLeaves G Nat.zero D w
      (readLeaves G Nat.zero D w r)) r) rfl (addSubCancel laws r (D Unit.unit)) w)
    (fun n ih (D : Prod Bool (Address n) → A) (w : Prod (Wires n) (Wires n)) r =>
      (congrArg (unreadLeaves G n (fun a => D (Prod.mk .false a)) w.1) (ih _ w.2 _)).trans
        (ih _ w.1 r)) n

/-- Reading backwards subtracts the read amount from the register. -/
theorem unreadLeaves_eq (laws : G.Laws) (n : Nat) (D : Address n → A) (w : Wires n) (r : A) :
    Eq (unreadLeaves G n D w r) (G.sub r (readAmount G n D w)) :=
  let m := readAmount G n D w
  (congrArg (unreadLeaves G n D w) ((AddGroup.subAddCancel laws r m).symm.trans
    (readLeaves_eq laws n D w (G.sub r m)).symm)).trans (unread_read laws n D w (G.sub r m))

private theorem readAmount_clean (laws : G.Laws) (n : Nat) :
    ∀ (D : Address n → A) (a : Address n) (e : Bool),
    Eq (readAmount G n D (route n a (clean n e))) (select G.zero (D a) e) :=
  Nat.rec (motive := fun n => ∀ (D : Address n → A) (a : Address n) (e : Bool),
      Eq (readAmount G n D (route n a (clean n e))) (select G.zero (D a) e))
    (fun _ _ _ => rfl)
    (fun n ih (D : Prod Bool (Address n) → A) (a : Prod Bool (Address n)) e =>
      let part := fun (b e : Bool) => select G.zero (D (Prod.mk b a.2)) e
      (congrArg (readAmount G n.succ D) (route_clean_succ n a e)).trans
        ((Eq.map₂ G.add (ih (fun i => D (Prod.mk .false i)) a.2 (select e .false a.1))
          (ih (fun i => D (Prod.mk .true i)) a.2 (select .false e a.1))).trans
          (Bool.rec (motive := fun b =>
            Eq (G.add (part .false (select e .false b)) (part .true (select .false e b)))
              (part b e))
            (addZero laws (part .false e)) (laws.right.left (part .true e)) a.1))) n

/-- A basis state of the query, with an address, workspace wires and a register. -/
structure State (A : Type u) (n : Nat) where
  address : Address n
  wires : Wires n
  register : A

private theorem State.ext {n : Nat} (a : Address n) {v w : Wires n} {r s : A}
    (h : Eq v w) (k : Eq r s) : Eq (State.mk a v r) (State.mk a w s) :=
  Eq.map₂ (State.mk a) h k

variable (G) in
/-- Route, add every enabled entry to the register, and route backwards. -/
def query {n : Nat} (D : Address n → A) (s : State A n) : State A n :=
  let w := route n s.address s.wires
  ⟨s.address, unroute n s.address w, readLeaves G n D w s.register⟩

variable (G) in
/-- Route, subtract every enabled entry in the opposite order, and route backwards. -/
def unquery {n : Nat} (D : Address n → A) (s : State A n) : State A n :=
  let w := route n s.address s.wires
  ⟨s.address, unroute n s.address w, unreadLeaves G n D w s.register⟩

/-- On every workspace state a query keeps the address and the wires and adds the
routed read amount to the register. -/
theorem query_apply (laws : G.Laws) {n : Nat} (D : Address n → A)
    (a : Address n) (w : Wires n) (r : A) :
    Eq (query G D ⟨a, w, r⟩) ⟨a, w, G.add r (readAmount G n D (route n a w))⟩ :=
  State.ext a (unroute_route n a w) (readLeaves_eq laws n D (route n a w) r)

/-- On every workspace state the inverse query subtracts the routed read amount. -/
theorem unquery_apply (laws : G.Laws) {n : Nat} (D : Address n → A)
    (a : Address n) (w : Wires n) (r : A) :
    Eq (unquery G D ⟨a, w, r⟩) ⟨a, w, G.sub r (readAmount G n D (route n a w))⟩ :=
  State.ext a (unroute_route n a w) (unreadLeaves_eq laws n D (route n a w) r)

/-- On a clean enabled workspace a query adds exactly the entry stored at the address. -/
theorem query_clean (laws : G.Laws) {n : Nat} (D : Address n → A) (a : Address n) (r : A) :
    Eq (query G D ⟨a, clean n .true, r⟩) ⟨a, clean n .true, G.add r (D a)⟩ :=
  (query_apply laws D a (clean n .true) r).trans
    (congrArg (fun m => State.mk a (clean n .true) (G.add r m)) (readAmount_clean laws n D a .true))

/-- On a clean enabled workspace the inverse query subtracts the stored entry. -/
theorem unquery_clean (laws : G.Laws) {n : Nat} (D : Address n → A) (a : Address n) (r : A) :
    Eq (unquery G D ⟨a, clean n .true, r⟩) ⟨a, clean n .true, G.sub r (D a)⟩ :=
  (unquery_apply laws D a (clean n .true) r).trans
    (congrArg (fun m => State.mk a (clean n .true) (G.sub r m)) (readAmount_clean laws n D a .true))

/-- On a clean workspace without an enable bit a query changes nothing. -/
theorem query_idle (laws : G.Laws) {n : Nat} (D : Address n → A) (a : Address n) (r : A) :
    Eq (query G D ⟨a, clean n .false, r⟩) ⟨a, clean n .false, r⟩ :=
  (query_apply laws D a (clean n .false) r).trans
    (congrArg (State.mk a (clean n .false)) ((congrArg (G.add r)
      (readAmount_clean laws n D a .false)).trans (addZero laws r)))

/-- The inverse query undoes the query on every basis state. -/
theorem unquery_query (laws : G.Laws) {n : Nat} (D : Address n → A) (s : State A n) :
    Eq (unquery G D (query G D s)) s :=
  let m := readAmount G n D (route n s.address s.wires)
  (congrArg (unquery G D) (query_apply laws D s.address s.wires s.register)).trans
    ((unquery_apply laws D s.address s.wires (G.add s.register m)).trans
      (congrArg (State.mk s.address s.wires) (addSubCancel laws s.register m)))

/-- The query undoes the inverse query on every basis state. -/
theorem query_unquery (laws : G.Laws) {n : Nat} (D : Address n → A) (s : State A n) :
    Eq (query G D (unquery G D s)) s :=
  let m := readAmount G n D (route n s.address s.wires)
  (congrArg (query G D) (unquery_apply laws D s.address s.wires s.register)).trans
    ((query_apply laws D s.address s.wires (G.sub s.register m)).trans
      (congrArg (State.mk s.address s.wires) (AddGroup.subAddCancel laws s.register m)))

variable {K : Type v}

variable (G) in
/-- The query acts on amplitude functions by pulling back along the inverse query. -/
def queryAmplitude {n : Nat} (D : Address n → A) (psi : State A n → K) : State A n → K :=
  fun s => psi (unquery G D s)

variable (G) in
/-- The inverse query acts on amplitude functions by pulling back along the query. -/
def unqueryAmplitude {n : Nat} (D : Address n → A) (psi : State A n → K) : State A n → K :=
  fun s => psi (query G D s)

/-- The action of the inverse query undoes the action of the query on amplitudes. -/
theorem unqueryAmplitude_queryAmplitude (laws : G.Laws) {n : Nat} (D : Address n → A)
    (psi : State A n → K) (s : State A n) :
    Eq (unqueryAmplitude G D (queryAmplitude G D psi) s) (psi s) :=
  congrArg psi (unquery_query laws D s)

/-- The action of the query undoes the action of the inverse query on amplitudes. -/
theorem queryAmplitude_unqueryAmplitude (laws : G.Laws) {n : Nat} (D : Address n → A)
    (psi : State A n → K) (s : State A n) :
    Eq (queryAmplitude G D (unqueryAmplitude G D psi) s) (psi s) :=
  congrArg psi (query_unquery laws D s)

/-- At every basis state the new amplitude is the old one with the read amount
subtracted from the register, at the same address and workspace. -/
theorem queryAmplitude_apply (laws : G.Laws) {n : Nat} (D : Address n → A)
    (psi : State A n → K) (a : Address n) (w : Wires n) (r : A) :
    Eq (queryAmplitude G D psi ⟨a, w, r⟩)
      (psi ⟨a, w, G.sub r (readAmount G n D (route n a w))⟩) :=
  congrArg psi (unquery_apply laws D a w r)

/-- On the clean enabled workspace the register argument of the amplitude shifts by the
entry stored at the address. -/
theorem queryAmplitude_clean (laws : G.Laws) {n : Nat} (D : Address n → A)
    (psi : State A n → K) (a : Address n) (r : A) :
    Eq (queryAmplitude G D psi ⟨a, clean n .true, r⟩) (psi ⟨a, clean n .true, G.sub r (D a)⟩) :=
  congrArg psi (unquery_clean laws D a r)

/-- An amplitude that vanishes off the clean enabled workspace still does after a query. -/
theorem queryAmplitude_support (laws : G.Laws) {n : Nat} (D : Address n → A)
    (psi : State A n → K) (z : K)
    (support : ∀ (a : Address n) (w : Wires n) (r : A),
      Not (Eq w (clean n .true)) → Eq (psi ⟨a, w, r⟩) z)
    (a : Address n) (w : Wires n) (r : A) (dirty : Not (Eq w (clean n .true))) :
    Eq (queryAmplitude G D psi ⟨a, w, r⟩) z :=
  (queryAmplitude_apply laws D psi a w r).trans (support a w _ dirty)

end Query
end Omega.Computability.ReversibleRouting
