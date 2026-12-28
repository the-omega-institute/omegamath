/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.GreatestGap
import OmegaMath.Data.Pigeonhole
import all OmegaInit.Core
import all OmegaInit.Prelude
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

A finite computation of the observation bound and the first excess at which it is attained.
Each sweep relaxes every arc. A repeated phase cannot improve a walk with natural costs, so one
sweep per phase suffices, even with zero edges. The counted-walk criterion then bounds the search
for the first excess by the observation bound itself.
-/

@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega

section Relaxation
variable {V : Type} (same : ∀ a b : V, Decidable (Eq a b))

private abbrev Arc (V : Type) := Prod V (Prod V Nat)
private abbrev Labels (V : Type) := V → Option Nat

/-- A missing label represents infinity. -/
private def best (old offer : Option Nat) : Option Nat :=
  Option.casesOn (motive := fun _ => Option Nat) old offer (fun a =>
    Option.casesOn (motive := fun _ => Option Nat) offer old (fun b => .some (Nat.min a b)))

private def Within (o : Option Nat) (limit : Nat) : Prop :=
  Option.rec (motive := fun _ => Prop) False (fun n => Nat.le n limit) o

private theorem best_cases (a b : Option Nat) : And (Or (Eq (best a b) a) (Eq (best a b) b))
    (∀ k, And (Within a k → Within (best a b) k) (Within b k → Within (best a b) k)) :=
  let law := fun a b => And (Or (Eq (best a b) a) (Eq (best a b) b))
    (∀ k, And (Within a k → Within (best a b) k) (Within b k → Within (best a b) k))
  Option.rec (motive := fun x => law x b)
    ⟨.inr rfl, fun _ => ⟨False.elim, id⟩⟩
    (fun x => Option.rec (motive := fun y => law (.some x) y)
      ⟨.inl rfl, fun _ => ⟨id, False.elim⟩⟩
      (fun y => ⟨(Nat.le_total x y).elim
        (fun h => .inl (congrArg Option.some (Nat.min_eq_left h)))
        (fun h => .inr (congrArg Option.some (Nat.min_eq_right h))),
        fun _ => ⟨Nat.le_trans (Nat.min_le_left x y), Nat.le_trans (Nat.min_le_right x y)⟩⟩) b) a

/-- Store a computed label once, before creating the next lookup function. -/
private structure Table (V : Type) where
  value : Option Nat
  lookup : Option Nat → Labels V

private def Table.get (t : Table V) : Labels V := t.lookup t.value

private def relaxTable (arc : Arc V) (t : Table V) : Table V :=
  let d := t.get
  let y := arc.snd.fst
  ⟨best (d y) (Option.map (fun n => n.add arc.snd.snd) (d arc.fst)),
    fun val v => @dite _ (Eq v y) (same v y) (fun _ => val) (fun _ => d v)⟩

private def relax (arc : Arc V) (d : Labels V) : Labels V :=
  (relaxTable same arc ⟨.none, fun _ => d⟩).get

-- Process the tail first so each arc sees exactly the labels from its successors.
private def sweepTable (d : Labels V) (arcs : List (Arc V)) : Table V :=
  arcs.reverse.foldl (fun t a => relaxTable same a t) ⟨.none, fun _ => d⟩

private def sweep (arcs : List (Arc V)) (d : Labels V) : Labels V :=
  (sweepTable same d arcs).get

private theorem sweep_cons (a : Arc V) (rest : List (Arc V)) (d : Labels V) :
    Eq (sweep same (.cons a rest) d) (relax same a (sweep same rest d)) :=
  let step := fun t a => relaxTable same a t
  let base : Table V := ⟨.none, fun _ => d⟩
  congrArg Table.get ((congrArg (List.foldl step base)
    (List.reverse_cons (a := a) (as := rest))).trans List.foldl_append)

private def initial (start : V) : Labels V :=
  fun v => @ite _ (Eq v start) (same v start) (.some 0) .none

private def labels (arcs : List (Arc V)) (start : V) (steps : Nat) : Labels V :=
  (Nat.repeat (fun t : Table V => sweepTable same t.get arcs) steps
    ⟨.none, fun _ => initial same start⟩).get

variable {edge : V → V → Nat → Prop} {start : V}

private def Valid (edge : V → V → Nat → Prop) (start : V) (d : Labels V) : Prop :=
  ∀ v, Option.rec (motive := fun _ => Prop) True (fun n => WeightedWalk edge start n v) (d v)

private theorem relax_valid {d : Labels V} (ok : Valid edge start d) {x y : V} {w : Nat}
    (link : edge x y w) : Valid edge start (relax same ⟨x,y,w⟩ d) :=
  let fits := fun v => Option.rec (motive := fun _ => Prop) True
    (fun n => WeightedWalk edge start n v)
  let offer := Option.map (fun n : Nat => n.add w) (d x)
  have good : fits y offer :=
    Option.rec (motive := fun o => fits x o → fits y (Option.map (fun n => n.add w) o))
      (fun _ => True.intro) (fun _ path => WeightedWalk.snoc path link) (d x) (ok x)
  have atY : fits y (best (d y) offer) := (best_cases (d y) offer).left.elim
    (fun h => Eq.subst (motive := fits y) h.symm (ok y))
    (fun h => Eq.subst (motive := fits y) h.symm good)
  fun v => (@Decidable.em _ (same v y)).elim
    (fun e => Eq.subst (motive := fun v => fits v (relax same ⟨x,y,w⟩ d v)) e.symm
      (Eq.subst (motive := fits y) (dite_eq_left (Eq.refl y)).symm atY))
    (fun ne => Eq.subst (motive := fits v) (dite_eq_right ne).symm (ok v))

private theorem labels_valid {arcs : List (Arc V)}
    (sound : ∀ a, List.Mem a arcs → edge a.fst a.snd.fst a.snd.snd) (steps : Nat) :
    Valid edge start (labels same arcs start steps) :=
  have base : Valid edge start (initial same start) := fun v =>
    let fits := Option.rec (motive := fun _ => Prop) True (fun n => WeightedWalk edge start n v)
    (@Decidable.em _ (same v start)).elim
      (fun e => Eq.subst (motive := fits) (ite_eq_left e).symm
        (Eq.subst (motive := WeightedWalk edge start 0) e.symm WeightedWalk.nil))
      (fun ne => Eq.subst (motive := fits) (ite_eq_right ne).symm True.intro)
  have step : ∀ d, Valid edge start d → Valid edge start (sweep same arcs d) := fun d ok =>
    List.rec (motive := fun xs : List (Arc V) => (∀ a, List.Mem a xs → edge a.fst a.snd.fst a.snd.snd) →
        Valid edge start (sweep same xs d)) (fun _ => ok)
      (fun a rest ih h => Eq.subst (motive := Valid edge start) (sweep_cons same a rest d).symm
        (relax_valid same (ih (fun b hb => h b (List.Mem.tail a hb)))
          (h a (List.Mem.head rest)))) arcs sound
  Nat.rec (motive := fun i => Valid edge start (labels same arcs start i)) base
    (fun _ ih => step _ ih) steps

private theorem relax_keep (a : Arc V) (d : Labels V) (v : V) (n : Nat) (h : Within (d v) n) :
    Within (relax same a d v) n :=
  (@Decidable.em _ (same v a.snd.fst)).elim
    (fun e =>
      have atY : Within (d a.snd.fst) n := Eq.subst (motive := fun z => Within (d z) n) e h
      Eq.subst (motive := fun o => Within o n) (dite_eq_left e).symm
        (((best_cases _ _).right n).left atY))
    (fun ne => Eq.subst (motive := fun o => Within o n) (dite_eq_right ne).symm h)

private theorem sweep_keep (arcs : List (Arc V)) (d : Labels V) {v : V} {n : Nat}
    (h : Within (d v) n) : Within (sweep same arcs d v) n :=
  List.rec (motive := fun xs => Within (sweep same xs d v) n) h
    (fun a rest ih => Eq.subst (motive := fun f => Within (f v) n)
      (sweep_cons same a rest d).symm (relax_keep same a (sweep same rest d) v n ih)) arcs

private theorem sweep_step {arcs : List (Arc V)} (d : Labels V) {x y : V} {n w : Nat}
    (member : List.Mem (Prod.mk x (Prod.mk y w)) arcs) (h : Within (d x) n) :
    Within (sweep same arcs d y) (n.add w) :=
  List.Mem.rec (motive := fun xs _ => Within (sweep same xs d y) (n.add w))
    (fun rest =>
      let prev := sweep same rest d
      have offer : Within (Option.map (fun a : Nat => a.add w) (prev x)) (n.add w) :=
        Option.rec (motive := fun o => Within o n →
            Within (Option.map (fun a : Nat => a.add w) o) (n.add w))
          False.elim (fun _ le => Nat.add_le_add_right le w) (prev x) (sweep_keep same rest d h)
      have atY : Eq (relax same ⟨x,y,w⟩ prev y)
          (best (prev y) (Option.map (fun a : Nat => a.add w) (prev x))) :=
        dite_eq_left (Eq.refl y)
      Eq.subst (motive := fun o => Within o (n.add w))
        (((congrArg (fun f => f y) (sweep_cons same ⟨x,y,w⟩ rest d)).trans atY).symm)
        (((best_cases (prev y) _).right _).right offer))
    (fun a {rest} _ ih => Eq.subst (motive := fun f => Within (f y) (n.add w))
      (sweep_cons same a rest d).symm (relax_keep same a (sweep same rest d) y (n.add w) ih)) member

include same in
private theorem member_cases (v : V) (xs : List V) :
    Or (List.Mem v xs) (Not (List.Mem v xs)) :=
  List.rec (motive := fun xs => Or (List.Mem v xs) (Not (List.Mem v xs)))
    (.inr List.not_mem_nil)
    (fun a _ ih => (@Decidable.em _ (same v a)).elim
      (fun eq => .inl (List.mem_cons.mpr (.inl eq)))
      (fun ne => ih.elim (fun h => .inl (.tail a h))
        (fun miss => .inr (fun h => (List.mem_cons.mp h).elim ne miss)))) xs

private theorem within_more {o : Option Nat} {n m : Nat} (h : Within o n) (le : Nat.le n m) :
    Within o m :=
  Option.rec (motive := fun o => Within o n → Within o m) False.elim
    (fun _ h => Nat.le_trans h le) o h

/-- Each new endpoint adds at most one sweep. If it is already on the list, its earlier
label is no larger than the cost of the extended walk, so we can keep the list. -/
private theorem walk_within (vertices : List V) (cover : ∀ v, List.Mem v vertices)
    {arcs : List (Arc V)}
    (complete : ∀ x y w, edge x y w → List.Mem (Prod.mk x (Prod.mk y w)) arcs)
    {n : Nat} {finish : V} (path : WeightedWalk edge start n finish) :
    Within (labels same arcs start vertices.length finish) n :=
  let d := labels same arcs start
  let seen := fun n x => Exists (fun xs : List V => And (Pigeonhole.PairwiseNot Eq xs)
    (And (List.Mem x xs) (∀ v, List.Mem v xs → Within (d xs.length v) n)))
  have init : Within (d 0 start) 0 :=
    Eq.subst (motive := fun o => Within o 0)
      (show Eq (initial same start start) (.some 0) from ite_eq_left rfl).symm (Nat.le_refl 0)
  have reached : seen n finish :=
    WeightedWalk.rec (motive := fun cost v _ => seen cost v)
      ⟨.cons start .nil, ⟨fun _ h => False.elim (List.not_mem_nil h), True.intro⟩, .head _,
        fun _ hv => Eq.subst (motive := fun v => Within (d 1 v) 0)
          (List.mem_singleton.mp hv).symm (sweep_keep same arcs (d 0) init)⟩
      (fun {m x y w} _ link ih => ih.elim fun xs h =>
        have old : ∀ v, List.Mem v xs → Within (d xs.length v) (m.add w) :=
          fun v hv => within_more (h.right.right v hv) (Nat.le_add_right m w)
        (member_cases same y xs).elim
          (fun hy => ⟨xs, h.left, hy, old⟩)
          (fun fresh => ⟨.cons y xs,
            ⟨fun _ hb e => fresh (Eq.subst (motive := fun t => List.Mem t xs) e.symm hb), h.left⟩,
            .head _, fun v hv => (List.mem_cons.mp hv).elim
              (fun e => Eq.subst (motive := fun t => Within (d xs.length.succ t) (m.add w)) e.symm
                (sweep_step same (d xs.length) (complete x y w link) (h.right.right x h.right.left)))
              (fun hv => sweep_keep same arcs (d xs.length) (old v hv))⟩)) path
  reached.elim fun xs h =>
    have bound : Nat.le xs.length vertices.length := Pigeonhole.length_le_of_pairwiseNot
      (fun _ _ _ a b => a.trans b.symm) h.left (fun v _ => ⟨v, cover v, rfl⟩)
    Nat.le.rec (motive := fun i _ => Within (d i finish) n) (h.right.right finish h.right.left)
      (fun {i} _ ih => sweep_keep same arcs (d i) ih) bound

private def ListsEdges (arcs : List (Arc V)) (edge : V → V → Nat → Prop) : Prop :=
  ∀ x y w, Iff (List.Mem (Prod.mk x (Prod.mk y w)) arcs) (edge x y w)

private theorem labels_exact (vertices : List V) (cover : ∀ v, List.Mem v vertices)
    {arcs : List (Arc V)} (listed : ListsEdges arcs edge) {n : Nat} {finish : V}
    (path : WeightedWalk edge start n finish)
    (least : ∀ m, WeightedWalk edge start m finish → Nat.le n m) :
    Eq (labels same arcs start vertices.length finish) (.some n) :=
  let d := labels same arcs start vertices.length
  have upper : Within (d finish) n :=
    walk_within same vertices cover (fun x y w => (listed x y w).mpr) path
  have valid : Valid edge start d := labels_valid same
    (fun a h => (listed a.fst a.snd.fst a.snd.snd).mp h) vertices.length
  Option.rec (motive := fun o => Within o n →
      Option.rec (motive := fun _ => Prop) True (fun m => WeightedWalk edge start m finish) o →
      Eq o (.some n))
    False.elim (fun m le walk => congrArg Option.some (Nat.le_antisymm le (least m walk)))
    (d finish) upper (valid finish)

end Relaxation

-- Both the observation window and the threshold search need the current index.
private def indexed {α : Type} (step : Nat → α → α) (init : α) (n : Nat) : α :=
  (Nat.repeat (fun s : Prod Nat α => Prod.mk s.fst.succ (step s.fst s.snd)) n ⟨0, init⟩).snd

private theorem indexed_succ {α : Type} (step : Nat → α → α) (init : α) (k : Nat) :
    Eq (indexed step init k.succ) (step k (indexed step init k)) :=
  let state := fun n => Nat.repeat
    (fun s : Prod Nat α => Prod.mk s.fst.succ (step s.fst s.snd)) n ⟨0, init⟩
  have position : Eq (state k).fst k :=
    Nat.rec (motive := fun i => Eq (state i).fst i) rfl (fun _ ih => congrArg Nat.succ ih) k
  congrArg (fun i => step i (state k).snd) position

private def ticks (n : Nat) : List Nat := indexed List.cons .nil n

private theorem ticks_eq (n : Nat) : Eq (ticks n) (Pigeonhole.below n) :=
  Nat.rec (motive := fun i => Eq (ticks i) (Pigeonhole.below i)) rfl
    (fun k ih => (indexed_succ List.cons .nil k).trans (congrArg (List.cons k) ih)) n

private theorem mem_ticks {k n : Nat} : Iff (List.Mem k (ticks n)) (Nat.lt k n) :=
  Eq.subst (motive := fun xs => Iff (List.Mem k xs) (Nat.lt k n)) (ticks_eq n).symm
    Pigeonhole.mem_below

private def family {V : Type} (n : Nat) (s t : Nat → V) (w : Nat → Nat) : List (Arc V) :=
  List.map (fun k => Prod.mk (s k) (Prod.mk (t k) (w k))) (ticks n)

private theorem family_iff {V : Type} {n : Nat} {s t : Nat → V} {w : Nat → Nat}
    {x y : V} {z : Nat} :
    Iff (List.Mem (Prod.mk x (Prod.mk y z)) (family n s t w))
      (Exists (fun k => And (Nat.lt k n)
        (And (Eq x (s k)) (And (Eq y (t k)) (Eq z (w k)))))) :=
  Iff.intro
    (fun h => (List.mem_map.mp h).elim fun k e =>
      ⟨k, mem_ticks.mp e.left, congrArg Prod.fst e.right.symm,
        congrArg (fun a => a.snd.fst) e.right.symm, congrArg (fun a => a.snd.snd) e.right.symm⟩)
    (fun h => h.elim fun k e => List.mem_map.mpr ⟨k, mem_ticks.mpr e.left,
      (Eq.map₂ Prod.mk e.right.left (Eq.map₂ Prod.mk e.right.right.left e.right.right.right)).symm⟩)

section Phases
variable {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
  (observed : Nat → Nat)

private def observations : List (Arc (Phase p q)) :=
  let window := (p.add q).sub (Nat.gcd p q)
  let l := leftAt p q hp
  let r := rightAt p q hq
  (family window l r observed).append ((family window r l observed).append
    (.cons ⟨l 0, r 0, 0⟩ (.cons ⟨r 0, l 0, 0⟩ .nil)))

private theorem observations_listed :
    ListsEdges (observations hp hq observed) (ObservationOnlyEdge p q hp hq observed) :=
  fun x y w =>
    let l := leftAt p q hp
    let r := rightAt p q hq
    let window := (p.add q).sub (Nat.gcd p q)
    let forward := family window l r observed
    let backward := family window r l observed
    let pair := Prod.mk x (Prod.mk y w)
    let links : List (Arc (Phase p q)) := .cons ⟨l 0,r 0,0⟩ (.cons ⟨r 0,l 0,0⟩ .nil)
    let move := fun {a b : Phase p q} (e : Eq pair ⟨a,b,0⟩) =>
      And.intro (congrArg Prod.fst e) (And.intro (congrArg (fun z => z.snd.fst) e)
        (congrArg (fun z => z.snd.snd) e))
    Iff.intro
      (fun h => (List.mem_append.mp h).elim
        (fun f => (family_iff.mp f).elim fun k g =>
          .inl ⟨k, g.left, g.right.right.right, .inl ⟨g.right.left, g.right.right.left⟩⟩)
        (fun rest => (List.mem_append.mp rest).elim
          (fun b => (family_iff.mp b).elim fun k g =>
            .inl ⟨k, g.left, g.right.right.right, .inr ⟨g.right.right.left, g.right.left⟩⟩)
          (fun other => .inr ((List.mem_cons.mp other).elim
            (fun f => .inl (move f)) (fun b => .inr (move (List.mem_singleton.mp b)))))))
      (fun h =>
        have add : List.Mem pair links → List.Mem pair (observations hp hq observed) :=
          fun e => List.mem_append_right forward (List.mem_append_right backward e)
        h.elim
          (fun f => f.elim fun k g => g.right.right.elim
            (fun e => List.mem_append_left _ (family_iff.mpr ⟨k, g.left, e.left, e.right, g.right.left⟩))
            (fun e => List.mem_append_right _ (List.mem_append_left _
              (family_iff.mpr ⟨k, g.left, e.right, e.left, g.right.left⟩))))
          (fun f => add (List.mem_cons.mpr (f.elim
            (fun e => .inl (Eq.map₂ Prod.mk e.left (Eq.map₂ Prod.mk e.right.left e.right.right)))
            (fun e => .inr (List.mem_singleton.mpr (Eq.map₂ Prod.mk e.left
              (Eq.map₂ Prod.mk e.right.left e.right.right))))))))

private def withSteps (slack : Nat → Nat) : List (Arc (Phase p q)) :=
  let l := leftAt p q hp
  let r := rightAt p q hq
  (observations hp hq observed).append
    ((family p (fun k => l k.succ) l slack).append (family q (fun k => r k.succ) r slack))

private theorem steps_listed (slack : Nat → Nat) :
    ListsEdges (withSteps hp hq observed slack) (RateLimitedEdge p q hp hq observed slack slack) :=
  fun x y w =>
    let base := observations_listed hp hq observed x y w
    Iff.intro
      (fun h => (List.mem_append.mp h).elim
        (fun obs => (base.mp obs).elim Or.inl
          (fun e => .inr (e.elim Or.inl (fun g => .inr (.inl g)))))
        (fun step => .inr (.inr (.inr ((List.mem_append.mp step).elim
          (fun l => .inl (family_iff.mp l)) (fun r => .inr (family_iff.mp r)))))))
      (fun h =>
        have add : ObservationOnlyEdge p q hp hq observed x y w →
            List.Mem (Prod.mk x (Prod.mk y w)) (withSteps hp hq observed slack) :=
          fun g => List.mem_append_left _ (base.mpr g)
        h.elim (fun obs => add (.inl obs))
          (fun g => g.elim (fun out => add (.inr (.inl out)))
            (fun g => g.elim (fun back => add (.inr (.inr back)))
              (fun step => List.mem_append_right _ (List.mem_append.mpr
                (step.elim (fun l => .inl (family_iff.mpr l)) (fun r => .inr (family_iff.mpr r))))))))

private theorem phaseCount (p q : Nat) : Eq (allPhases p q).length (p.add q) :=
  List.length_append.trans (Eq.map₂ Nat.add
    ((List.length_map Sum.inl).trans (FiniteOrbit.length_finAll p))
    ((List.length_map Sum.inr).trans (FiniteOrbit.length_finAll q)))

private def distance (arcs : List (Arc (Phase p q))) (tick : Nat) : Option Nat :=
  labels samePhase arcs (rightAt p q hq tick) (p.add q) (leftAt p q hp tick)

/-- The least cost from right to left at a prescribed mean numerator d + extra. -/
@[no_expose] def fixedRateDistance (d extra tick : Nat) : Option Nat :=
  distance hp hq (withSteps hp hq observed (fixedRateSlack d (d.add extra))) tick

theorem fixedRateDistance_exact (d extra tick : Nat) :
    Exists (fun m => And (Eq (fixedRateDistance hp hq observed d extra tick) (.some m))
      (And (WeightedWalk (RateLimitedEdge p q hp hq observed
          (fixedRateSlack d (d.add extra)) (fixedRateSlack d (d.add extra)))
          (rightAt p q hq tick) m (leftAt p q hp tick))
        (∀ n, WeightedWalk (RateLimitedEdge p q hp hq observed
          (fixedRateSlack d (d.add extra)) (fixedRateSlack d (d.add extra)))
          (rightAt p q hq tick) n (leftAt p q hp tick) → Nat.le m n))) :=
  (observationOnly_connected hp hq observed tick).elim (fun _ path =>
    have upper := observationOnly_lift hp hq observed
      (fixedRateSlack d (d.add extra)) (fixedRateSlack d (d.add extra)) path
    (exists_least_walk samePhase (allPhases p q) mem_allPhases
      (rateLimited_improve hp hq observed
        (fixedRateSlack d (d.add extra)) (fixedRateSlack d (d.add extra))) upper).elim
      (fun dist best =>
        have exact := labels_exact samePhase (allPhases p q) mem_allPhases
          (steps_listed hp hq observed
            (fixedRateSlack d (d.add extra))) best.right.right.left
          best.right.right.right
        Exists.intro (dist (leftAt p q hp tick))
          (And.intro ((congrArg (fun n => labels samePhase (withSteps hp hq observed
            (fixedRateSlack d (d.add extra))) (rightAt p q hq tick) n (leftAt p q hp tick))
            (phaseCount p q).symm).trans exact)
            (And.intro best.right.right.left best.right.right.right))))

private def first (test : Nat → Nat) (bound : Nat) : Nat → Nat :=
  indexed (fun k prior => @ite _ (Nat.le bound (test k)) (Nat.decLe _ _) prior k.succ) 0

private theorem first_eq {test : Nat → Nat} {bound threshold : Nat}
    (spec : ∀ k, Iff (Nat.le threshold k) (Nat.le bound (test k)))
    (h : Nat.le threshold bound) : Eq (first test bound bound) threshold :=
  have aux : ∀ n, Eq (first test bound n) (Nat.min threshold n) :=
    Nat.rec (motive := fun n => Eq (first test bound n) (Nat.min threshold n))
      (Nat.min_zero threshold).symm
      (fun k ih => (indexed_succ
        (fun i prior => @ite _ (Nat.le bound (test i)) (Nat.decLe _ _) prior i.succ) 0 k).trans
        ((Nat.lt_or_ge k threshold).elim
        (fun small =>
          (ite_eq_right (fun yes => Nat.not_le_of_lt small ((spec k).mpr yes))).trans
            (Nat.min_eq_right small).symm)
        (fun le =>
          (ite_eq_left ((spec k).mp le)).trans
            (ih.trans ((Nat.min_eq_left le).trans
              (Nat.min_eq_left (Nat.le.step le)).symm)))))
  (aux bound).trans (Nat.min_eq_left h)

/-- Return the least observation cost and the first excess numerator attaining it.
The periods must be positive. Correctness of the excess requires a positive common divisor. -/
@[no_expose] def observationRationalThreshold (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    (d : Nat) (observed : Nat → Nat) (tick : Nat) : Option (Prod Nat Nat) :=
  Option.map (fun bound => Prod.mk bound
    (first (fun extra => (fixedRateDistance hp hq observed d extra tick).getD 0) bound bound))
    (distance hp hq (observations hp hq observed) tick)

end Phases

/-- The program returns the least observation cost and the exact threshold. The last
equivalence also describes the same test entirely in terms of counted walks. -/
theorem observationRationalThreshold_exact
    (p q : Nat) (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) (d : Nat)
    (hd : Nat.lt Nat.zero d) (pDiv : Arithmetic.Dvd d p) (qDiv : Arithmetic.Dvd d q)
    (observed : Nat → Nat) (tick : Nat) :
    let start := rightAt p q hq tick
    let finish := leftAt p q hp tick
    let only := ObservationOnlyEdge p q hp hq observed
    let blocks := (Nat.gcd p q).div d
    Exists (fun bound => Exists (fun threshold =>
      And (Eq (observationRationalThreshold p q hp hq d observed tick) (.some ⟨bound, threshold⟩))
      (And (WeightedWalk only start bound finish)
      (And (∀ n, WeightedWalk only start n finish → Nat.le bound n)
      (And (∀ extra, Nat.le bound (blocks.mul extra) → Nat.le threshold extra)
        (∀ extra,
          let edge := RateLimitedEdge p q hp hq observed (fixedRateSlack d (d.add extra))
            (fixedRateSlack d (d.add extra))
          And (Iff (Nat.le threshold extra) (And (WeightedWalk edge start bound finish)
              (∀ n, WeightedWalk edge start n finish → Nat.le bound n)))
            (Iff (Nat.le threshold extra) (∀ rounds cost, CountedWalk only (RingEdge p q hp hq)
              start ((Nat.gcd p q).mul rounds) cost finish →
                Nat.le bound (cost.add ((blocks.mul rounds).mul extra)))))))))) :=
  (fixed_rate_clock_gap_threshold_exact p q hp hq d hd pDiv qDiv observed tick).elim fun bound h =>
    h.elim fun threshold spec =>
      have found := labels_exact samePhase (allPhases p q) mem_allPhases
        (observations_listed hp hq observed) spec.left spec.right.left
      have found := (congrArg (fun n => labels samePhase (observations hp hq observed)
        (rightAt p q hq tick) n (leftAt p q hp tick)) (phaseCount p q).symm).trans found
      have positive : Nat.lt Nat.zero ((Nat.gcd p q).div d) :=
        Nat.pos_of_ne_zero (fun none => Nat.ne_of_gt (Nat.gcd_pos_of_pos_left q hp)
          ((Nat.div_mul_cancel (Nat.dvd_gcd pDiv qDiv)).symm.trans
            ((congrArg (fun n : Nat => n.mul d) none).trans (Nat.zero_mul d))))
      have limit := spec.right.right.left bound (Nat.le_mul_of_pos_left bound positive)
      let test := fun e => (fixedRateDistance hp hq observed d e tick).getD 0
      have ok : ∀ e, Iff (Nat.le threshold e) (Nat.le bound (test e)) := fun e =>
        (fixedRateDistance_exact hp hq observed d e tick).elim fun m shortest =>
          have heq : Eq (test e) m := congrArg (fun o : Option Nat => o.getD 0) shortest.left
          ((spec.right.right.right e).left).trans (Iff.intro
            (fun best => Eq.subst (motive := Nat.le bound) heq.symm
              (best.right _ shortest.right.left))
            (fun le => And.intro (observationOnly_lift hp hq observed _ _ spec.left)
              (fun n path => Nat.le_trans (Eq.subst (motive := Nat.le bound) heq le)
                (shortest.right.right n path))))
      ⟨bound, threshold, (congrArg (Option.map (fun b => Prod.mk b (first test b b))) found).trans
        (congrArg (fun t => Option.some (Prod.mk bound t)) (first_eq ok limit)), spec⟩

end Omega.Computability.ArchivePeriod
