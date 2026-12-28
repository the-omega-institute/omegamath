/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.NotAllEqual

/-!
Omega original.

A binary labelling of the incidence graph realizes a prescribed minority position at each
triple exactly when the corresponding incidence cochain is a coboundary. The freedom in a
realization is one simultaneous spin flip on each connected component.
-/

noncomputable section

@[expose] public section

namespace Omega.TripleIncidence

open Omega.ClosedWord Omega.NotAllEqual

/-- The vertex at each position of each ordered triple. Vertices may repeat. -/
abbrev System (n m : Nat) := Fin m → Axis → Fin n

/-- A bit on every incidence between a clause and one of its vertices. -/
abbrev Cochain (m : Nat) := Fin m → Axis → F2

variable {n m : Nat}

/-- The coboundary adds the bits at the two ends of each incidence. -/
def d (E : System n m) (x : Fin n → F2) (b : Fin m → F2) : Cochain m :=
  fun e i => (x (E e i)).add (b e)

/-- A cochain represents zero modulo coboundaries. -/
def trivial (E : System n m) (u : Cochain m) : Prop :=
  Exists (fun x => Exists (fun b => ∀ e i, Eq (d E x b e i) (u e i)))

/-- Read one entry of a triple. -/
def get (t : Triple) : Axis → F2 := Axis.rec t.fst t.snd.fst t.snd.snd

/-- The bit marking the distinguished position of a triple. -/
def unit (j i : Axis) : F2 := get (minority j .zero) i

/-- The Kronecker delta on a finite set. -/
def delta (e f : Fin m) : F2 := F2.ofBool (Nat.beq e.val f.val)

/-- The cochain supported on a single incidence. -/
def incidence (e : Fin m) (j : Axis) : Cochain m :=
  fun f i => (delta e f).mul (unit j i)

/-- Sum the three single-incidence cochains of a clause. -/
def star (e : Fin m) : Cochain m := fun f i =>
  ((incidence e .first f i).add (incidence e .second f i)).add (incidence e .third f i)

/-- A clause star is the coboundary of the bit supported on that clause. -/
theorem clauseStar (E : System n m) (e f : Fin m) (i : Axis) :
    Eq (d E (fun _ => .zero) (delta e) f i) (star e f i) :=
  have all (a : F2) : Eq a (((a.mul (unit .first i)).add (a.mul (unit .second i))).add
      (a.mul (unit .third i))) :=
    F2.rec rfl (Axis.rec rfl rfl rfl i) a
  all (delta e f)

/-- The three incidence classes at each clause sum to zero. -/
theorem classSumZero (E : System n m) (e : Fin m) : trivial E (star e) :=
  ⟨fun _ => .zero, delta e, clauseStar E e⟩

/-- Subtract the last entry to remove a simultaneous flip. -/
def syndrome (t : Triple) : Prod F2 F2 :=
  ⟨t.fst.add t.snd.snd, t.snd.fst.add t.snd.snd⟩

/-- The syndrome of a puncture is independent of the majority bit and nonzero. -/
theorem punctures (j : Axis) (b : F2) :
    And (Eq (syndrome (minority j b)) (syndrome (minority j .zero)))
      (Not (Eq (syndrome (minority j b)) ⟨.zero, .zero⟩)) :=
  have same : Eq (syndrome (minority j b)) (syndrome (minority j .zero)) :=
    F2.rec rfl (Axis.rec rfl rfl rfl j) b
  have ne : Not (Eq (syndrome (minority j .zero)) ⟨.zero, .zero⟩) :=
    Axis.rec (motive := fun i => Not (Eq (syndrome (minority i .zero)) ⟨.zero, .zero⟩))
      (fun h => F2.zero_ne_one (congrArg Prod.fst h.symm))
      (fun h => F2.zero_ne_one (congrArg Prod.snd h.symm))
      (fun h => F2.zero_ne_one (congrArg Prod.fst h.symm)) j
  ⟨same, fun h => ne (same.symm.trans h)⟩

/-- The nonzero syndrome determines which entry is the minority. -/
theorem punctures_injective {i j : Axis} {b c : F2}
    (h : Eq (syndrome (minority i b)) (syndrome (minority j c))) : Eq i j :=
  let read := fun p : Prod F2 F2 => (selector ⟨p.fst, p.snd, .zero⟩).fst
  have left (k : Axis) (a : F2) : Eq (read (syndrome (minority k a))) k :=
    (congrArg read (punctures k a).left).trans (Axis.rec rfl rfl rfl k)
  (left i b).symm.trans ((congrArg read h).trans (left j c))

/-- The three assigned bits of a clause. -/
def row (E : System n m) (x : Fin n → F2) (e : Fin m) : Triple :=
  ⟨x (E e .first), x (E e .second), x (E e .third)⟩

/-- Every clause has both bit values. -/
def valid (E : System n m) (x : Fin n → F2) : Prop :=
  ∀ e, Eq (nae (row E x e)) .one

/-- The cochain marking one prescribed position in each clause. -/
def mark (s : Fin m → Axis) : Cochain m := fun e => unit (s e)

/-- The minority position in each satisfying row. -/
def choice (E : System n m) (x : Fin n → F2) (e : Fin m) : Axis :=
  (selector (row E x e)).fst

/-- The majority bit in each satisfying row. -/
def majority (E : System n m) (x : Fin n → F2) (e : Fin m) : F2 :=
  (selector (row E x e)).snd

/-- Reading a row at a position gives the bit on the incident vertex. -/
theorem entry (E : System n m) (x : Fin n → F2) (e : Fin m) (i : Axis) :
    Eq (get (row E x e) i) (x (E e i)) :=
  Axis.rec rfl rfl rfl i

private theorem sign (j i : Axis) (b : F2) : Eq ((get (minority j b) i).add b) (unit j i) :=
  Axis.rec (Axis.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) (F2.rec rfl rfl b) i)
    (Axis.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) (F2.rec rfl rfl b) i)
    (Axis.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) (F2.rec rfl rfl b) i) j

/-- Labelling the clause nodes by majority bits produces the marked cochain. -/
theorem encode (E : System n m) (x : Fin n → F2) (h : valid E x) (e : Fin m) (i : Axis) :
    Eq (d E x (majority E x) e i) (mark (choice E x) e i) :=
  have a : Eq (minority (choice E x e) (majority E x e)) (row E x e) :=
    encodeMinority _ _ _ (h e)
  (congrArg (fun t => F2.add t (majority E x e))
    ((entry E x e i).symm.trans (congrArg (fun t => get t i) a.symm))).trans (sign _ _ _)

private theorem twice (a b : F2) : Eq ((a.add b).add b) a :=
  (F2.add_assoc a b b).trans ((congrArg a.add (F2.add_self b)).trans (a.add_zero))

private theorem cancel (x y b : F2) (h : Eq (x.add b) (y.add b)) : Eq x y :=
  (twice x b).symm.trans ((congrArg (fun z => F2.add z b) h).trans (twice y b))

/-- A marked coboundary decodes to a satisfying row with the prescribed minority position. -/
theorem decode (E : System n m) (x : Fin n → F2) (b : Fin m → F2)
    (s : Fin m → Axis) (h : ∀ e i, Eq (d E x b e i) (mark s e i)) (e : Fin m) :
    And (Eq (nae (row E x e)) .one) (Eq (selector (row E x e)) ⟨s e, b e⟩) :=
  have a (i : Axis) : Eq (get (row E x e) i) (get (minority (s e) (b e)) i) :=
    (entry E x e i).trans (cancel _ _ (b e) ((h e i).trans (sign _ _ _).symm))
  have t : Eq (row E x e) (minority (s e) (b e)) :=
    Eq.map₂ Prod.mk (a .first) (Eq.map₂ Prod.mk (a .second) (a .third))
  have p := decodeMinority (s e) (b e)
  ⟨(congrArg nae t).trans p.left, (congrArg selector t).trans p.right⟩

/-- The selector cochain is a coboundary exactly when a satisfying assignment realizes it. -/
theorem selectorTest (E : System n m) (s : Fin m → Axis) :
    Iff (trivial E (mark s))
      (Exists (fun x => And (valid E x) (∀ e, Eq (choice E x e) (s e)))) :=
  ⟨fun h => h.elim fun x hx => hx.elim fun b u =>
      ⟨x, fun e => (decode E x b s u e).left, fun e =>
        congrArg Prod.fst (decode E x b s u e).right⟩,
    fun h => h.elim fun x hx =>
      ⟨x, majority E x, fun e i => (encode E x hx.left e i).trans
        (congrArg (fun j => unit j i) (hx.right e))⟩⟩

private theorem swap (a b c : F2) : Eq ((a.add b).add c) ((a.add c).add b) :=
  (F2.add_assoc a b c).trans ((congrArg a.add (F2.add_comm b c)).trans (F2.add_assoc a c b).symm)

/-- Equality of two coboundaries means that both endpoints change by the same bit. -/
theorem fibre (E : System n m) (x y : Fin n → F2) (b c : Fin m → F2) (e : Fin m) (i : Axis) :
    Iff (Eq (d E x b e i) (d E y c e i))
      (Eq ((x (E e i)).add (y (E e i))) ((b e).add (c e))) :=
  have rotate (a r s u : F2) (h : Eq (a.add r) (s.add u)) : Eq (a.add s) (r.add u) :=
    cancel _ _ r ((swap a s r).trans ((congrArg (fun z => F2.add z s) h).trans
      ((swap s u s).trans ((congrArg (fun z => F2.add z u) (F2.add_self s)).trans
        ((congrArg (fun z => F2.add z u) (F2.add_self r).symm).trans (swap r r u))))))
  ⟨rotate _ _ _ _, rotate _ _ _ _⟩

/-- Connectedness in the bipartite incidence graph, including isolated vertices. -/
inductive Linked (E : System n m) : Sum (Fin n) (Fin m) → Sum (Fin n) (Fin m) → Prop where
  | edge (e : Fin m) (i : Axis) : Linked E (.inl (E e i)) (.inr e)
  | refl (v) : Linked E v v
  | symm {v w} : Linked E v w → Linked E w v
  | trans {u v w} : Linked E u v → Linked E v w → Linked E u w

/-- The change of a pair of labellings on either side of the incidence graph. -/
def changeBit (x y : Fin n → F2) (b c : Fin m → F2) : Sum (Fin n) (Fin m) → F2 :=
  Sum.rec (motive := fun _ => F2) (fun v => (x v).add (y v)) (fun e => (b e).add (c e))

/-- Two labellings give the same cochain exactly when their change is constant per component. -/
theorem component_fibre (E : System n m) (x y : Fin n → F2) (b c : Fin m → F2) :
    Iff (∀ e i, Eq (d E x b e i) (d E y c e i))
      (∀ v w, Linked E v w → Eq (changeBit x y b c v) (changeBit x y b c w)) :=
  ⟨fun h _ _ p => Linked.rec
      (motive := fun v w _ => Eq (changeBit x y b c v) (changeBit x y b c w))
      (fun e i => (fibre E x y b c e i).mp (h e i)) (fun _ => rfl)
      (fun _ => Eq.symm) (fun _ _ => Eq.trans) p,
    fun h e i => (fibre E x y b c e i).mpr (h _ _ (.edge e i))⟩

/-- Global spin flip leaves every coboundary unchanged. -/
theorem spin (E : System n m) (x : Fin n → F2) (b : Fin m → F2) (e : Fin m) (i : Axis) :
    Eq (d E (fun v => flipBit (x v)) (fun j => flipBit (b j)) e i) (d E x b e i) :=
  (F2.add_assoc (flipBit (x (E e i))) (b e) .one).symm.trans
    ((congrArg (fun t => F2.add t .one) (swap (x (E e i)) .one (b e))).trans
      (twice _ .one))

/-- Sum the first entries of a sequence of edge bits along a path. -/
def pathSum (u : Nat → F2) (l : Nat) : F2 :=
  Nat.rec .zero (fun j a => a.add (u j)) l

/-- Add the bits at consecutive vertices to each edge bit. -/
def gauge (u g : Nat → F2) (j : Nat) : F2 := ((u j).add (g j)).add (g j.succ)

/-- Interior gauge bits cancel, leaving only the bits at the ends of the path. -/
theorem telescope (u g : Nat → F2) (l : Nat) :
    Eq (pathSum (gauge u g) l) (((pathSum u l).add (g 0)).add (g l)) :=
  Nat.rec (motive := fun l =>
      Eq (pathSum (gauge u g) l) (((pathSum u l).add (g 0)).add (g l)))
    (twice .zero (g 0)).symm
    (fun j ih =>
      let a := (pathSum u j).add (g 0)
      have inner : Eq ((a.add (g j)).add ((u j).add (g j))) (((pathSum u j).add (u j)).add (g 0)) :=
        (F2.add_assoc _ _ _).symm.trans
          ((congrArg (fun t => F2.add t (g j)) (swap a (g j) (u j))).trans
            ((twice (a.add (u j)) (g j)).trans (swap (pathSum u j) (g 0) (u j))))
      (congrArg (fun t => F2.add t (gauge u g j)) ih).trans
        ((F2.add_assoc _ _ _).symm.trans (congrArg (fun t => F2.add t (g j.succ)) inner))) l

/-- The Wilson loop of a closed path is unchanged by a gauge transformation. -/
theorem wilson (u g : Nat → F2) (l : Nat) (h : Eq (g l) (g 0)) :
    Eq (pathSum (gauge u g) l) (pathSum u l) :=
  (telescope u g l).trans ((congrArg ((pathSum u l).add (g 0)).add h).trans (twice _ _))

end Omega.TripleIncidence
