/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchivePeriod.OneAction
import all OmegaMath.Computability.ArchiveClockUniformRadius
import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The next state does not depend on the action, while the reading may depend on both. Two starts
share an archive exactly when the readings agree along the word of actions, so a pair of starts is
judged by the extreme cost differences of the matching words. After a common return of both
orbits only the words shorter than the return time matter.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega
open Omega.FiniteOrbit (orbit orbit_add)

universe u v w
variable {S : Type u} {A : Type v} {R : Type w}

/-! ### Words, readings and costs -/

/-- Accumulated cost of a word of actions. -/
def costAlong (next : S → S) (cost : S → A → Int) (word : List A) : S → Int :=
  List.rec (motive := fun _ => S → Int) (fun _ => Int.zero)
    (fun action _ rest state => (cost state action).add (rest (next state))) word

/-- A machine whose next state does not depend on the action. -/
def matchingStep (next : S → S) (reading : S → A → R) (state : S) (action : A) :
    Option (PProd S R) := Option.some ⟨next state, reading state action⟩

/-- The archive of a word of actions from the given state. -/
def recordAlong (next : S → S) (reading : S → A → R) (word : List A) : S → List (PProd A R) :=
  List.rec (motive := fun _ => S → List (PProd A R)) (fun _ => List.nil)
    (fun action _ rest state =>
      List.cons ⟨action, reading state action⟩ (rest (next state))) word

/-- Both states give the same readings along the word. -/
def compatible (next : S → S) (reading : S → A → R) (word : List A) : S → S → Prop :=
  List.rec (motive := fun _ => S → S → Prop) (fun _ _ => True)
    (fun action _ rest left right => And (Eq (reading right action) (reading left action))
      (rest (next left) (next right))) word

/-- Readings are compared by their decision procedure. -/
def equalReading [DecidableEq R] (a b : R) : Bool := Decidable.decide (Eq a b)

/-- Difference of the two costs of an action. -/
def chargeDifference (cost : S → A → Int) (left right : S) (action : A) : Int :=
  (cost left action).sub (cost right action)

/-- Difference of the two costs of a word. -/
def wordGap (next : S → S) (cost : S → A → Int) (word : List A) (left right : S) : Int :=
  (costAlong next cost word left).sub (costAlong next cost word right)

private theorem add_sub_add (a b x y : Int) :
    Eq ((a.add x).sub (b.add y)) ((a.sub b).add (x.sub y)) :=
  (congrArg (a.add x).add (Int.neg_add (a := b) (b := y))).trans
    (Int.add_add_add_comm a x b.neg y.neg)

private theorem costAlong_append (next : S → S) (cost : S → A → Int) (first rest : List A) :
    ∀ start, Eq (costAlong next cost (first.append rest) start)
      ((costAlong next cost first start).add
        (costAlong next cost rest (orbit next start first.length))) :=
  List.rec (motive := fun first => ∀ start,
      Eq (costAlong next cost (first.append rest) start)
        ((costAlong next cost first start).add
          (costAlong next cost rest (orbit next start first.length))))
    (fun _ => (Int.zero_add _).symm)
    (fun a more ih start => (congrArg (cost start a).add ((ih (next start)).trans
        (congrArg (fun s => (costAlong next cost more (next start)).add
          (costAlong next cost rest s)) (orbit_shift next start more.length)))).trans
      (Int.add_assoc _ _ _).symm) first

/-- A word can be judged piece by piece. -/
theorem wordGap_append (next : S → S) (cost : S → A → Int) (first rest : List A)
    (left right : S) : Eq (wordGap next cost (first.append rest) left right)
      ((wordGap next cost first left right).add (wordGap next cost rest
        (orbit next left first.length) (orbit next right first.length))) :=
  (Eq.map₂ Int.sub (costAlong_append next cost first rest left)
    (costAlong_append next cost first rest right)).trans (add_sub_add _ _ _ _)

/-- Readings agree along a word exactly when they agree along both pieces. -/
theorem compatible_append_iff (next : S → S) (reading : S → A → R) (first rest : List A) :
    ∀ left right, Iff (compatible next reading (first.append rest) left right)
      (And (compatible next reading first left right) (compatible next reading rest
        (orbit next left first.length) (orbit next right first.length))) :=
  List.rec (motive := fun first => ∀ left right,
      Iff (compatible next reading (first.append rest) left right)
        (And (compatible next reading first left right) (compatible next reading rest
          (orbit next left first.length) (orbit next right first.length))))
    (fun _ _ => Iff.intro (fun h => And.intro True.intro h) (fun h => h.right))
    (fun _ more ih left right =>
      have moved : Eq (compatible next reading rest (orbit next (next left) more.length)
            (orbit next (next right) more.length))
          (compatible next reading rest (orbit next left more.length.succ)
            (orbit next right more.length.succ)) :=
        Eq.map₂ (compatible next reading rest) (orbit_shift next left more.length)
          (orbit_shift next right more.length)
      Iff.intro
        (fun h =>
          have parts := (ih (next left) (next right)).mp h.right
          And.intro (And.intro h.left parts.left) (Eq.mp moved parts.right))
        (fun h => And.intro h.left.left ((ih (next left) (next right)).mpr
          (And.intro h.left.right (Eq.mpr moved h.right))))) first

private theorem compatible_self (next : S → S) (reading : S → A → R) (word : List A) :
    ∀ state, compatible next reading word state state :=
  List.rec (motive := fun word => ∀ state, compatible next reading word state state)
    (fun _ => True.intro) (fun _ _ ih state => And.intro rfl (ih (next state))) word

/-! ### Replays and matching words -/

section Replay
variable [DecidableEq R] (next : S → S) (reading : S → A → R) (cost : S → A → Int)

private theorem replay_record (word : List A) : ∀ left right,
    compatible next reading word left right →
    Eq (replayArchiveClock (matchingStep next reading) cost equalReading
        (recordAlong next reading word left) right)
      (Option.some (costAlong next cost word right)) :=
  List.rec (motive := fun word => ∀ left right, compatible next reading word left right →
      Eq (replayArchiveClock (matchingStep next reading) cost equalReading
          (recordAlong next reading word left) right)
        (Option.some (costAlong next cost word right)))
    (fun _ _ _ => rfl)
    (fun action _ ih left right h =>
      Eq.map₂ (fun (b : Bool) (o : Option Int) => Bool.rec (motive := fun _ => Option Int)
          Option.none (Option.map (cost right action).add o) b)
        (decide_eq_true h.left) (ih (next left) (next right) h.right)) word

private theorem none_ne_some {B : Type u} {b : B} (h : Eq Option.none (Option.some b)) : False :=
  Eq.subst (motive := fun o : Option B => Option.rec (motive := fun _ => Prop) True
    (fun _ => False) o) h True.intro

private theorem replay_cons {entry : PProd A R} {rest : List (PProd A R)} {start : S}
    {total : Int} (h : Eq (replayArchiveClock (matchingStep next reading) cost equalReading
      (List.cons entry rest) start) (Option.some total)) :
    And (Eq (reading start entry.fst) entry.snd) (Exists (fun c =>
      And (Eq (replayArchiveClock (matchingStep next reading) cost equalReading rest (next start))
        (Option.some c)) (Eq ((cost start entry.fst).add c) total))) :=
  let run := replayArchiveClock (matchingStep next reading) cost equalReading rest (next start)
  have read : ∀ b : Bool, Eq (equalReading (reading start entry.fst) entry.snd) b →
      Eq (Bool.rec (motive := fun _ => Option Int) Option.none
        (Option.map (cost start entry.fst).add run) b) (Option.some total) →
      And (Eq (reading start entry.fst) entry.snd)
        (Eq (Option.map (cost start entry.fst).add run) (Option.some total)) := fun b =>
    Bool.rec (motive := fun b => Eq (equalReading (reading start entry.fst) entry.snd) b →
        Eq (Bool.rec (motive := fun _ => Option Int) Option.none
          (Option.map (cost start entry.fst).add run) b) (Option.some total) →
        And (Eq (reading start entry.fst) entry.snd)
          (Eq (Option.map (cost start entry.fst).add run) (Option.some total)))
      (fun _ bad => False.elim (none_ne_some bad))
      (fun same good => And.intro (of_decide_eq_true same) good) b
  have value : ∀ o : Option Int,
      Eq (Option.map (cost start entry.fst).add o) (Option.some total) →
      Exists (fun c => And (Eq o (Option.some c)) (Eq ((cost start entry.fst).add c) total)) :=
    fun o => Option.rec (motive := fun o =>
        Eq (Option.map (cost start entry.fst).add o) (Option.some total) →
        Exists (fun c => And (Eq o (Option.some c)) (Eq ((cost start entry.fst).add c) total)))
      (fun bad => False.elim (none_ne_some bad))
      (fun c good => Exists.intro c (And.intro rfl (Option.some.inj good))) o
  have found := read _ rfl h
  And.intro found.left (value run found.right)

private theorem replays_agree (archive : List (PProd A R)) : ∀ x y a b,
    Eq (replayArchiveClock (matchingStep next reading) cost equalReading archive x)
      (Option.some a) →
    Eq (replayArchiveClock (matchingStep next reading) cost equalReading archive y)
      (Option.some b) →
    let word := List.map PProd.fst archive
    And (compatible next reading word x y)
      (And (Eq (costAlong next cost word x) a) (Eq (costAlong next cost word y) b)) :=
  List.rec (motive := fun archive => ∀ x y a b,
      Eq (replayArchiveClock (matchingStep next reading) cost equalReading archive x)
        (Option.some a) →
      Eq (replayArchiveClock (matchingStep next reading) cost equalReading archive y)
        (Option.some b) →
      let word := List.map PProd.fst archive
      And (compatible next reading word x y)
        (And (Eq (costAlong next cost word x) a) (Eq (costAlong next cost word y) b)))
    (fun _ _ _ _ hx hy =>
      And.intro True.intro (And.intro (Option.some.inj hx) (Option.some.inj hy)))
    (fun entry _ ih x y _ _ hx hy =>
      have first := replay_cons next reading cost hx
      have second := replay_cons next reading cost hy
      first.right.elim (fun c hc => second.right.elim (fun d hd =>
        have rest := ih (next x) (next y) c d hc.left hd.left
        And.intro (And.intro (second.left.trans first.left.symm) rest.left)
          (And.intro ((congrArg (cost x entry.fst).add rest.right.left).trans hc.right)
            ((congrArg (cost y entry.fst).add rest.right.right).trans hd.right))))) archive

private theorem start_in_pair {left right state : S} : ∀ index,
    Eq (archiveStartAt (List.cons left (List.cons right List.nil)) index) (Option.some state) →
    Or (Eq left state) (Eq right state) := fun index =>
  Nat.rec (motive := fun index => Eq (archiveStartAt (List.cons left
      (List.cons right List.nil)) index) (Option.some state) →
      Or (Eq left state) (Eq right state))
    (fun h => Or.inl (Option.some.inj h))
    (fun index _ => Nat.rec (motive := fun index => Eq (archiveStartAt (List.cons left
        (List.cons right List.nil)) index.succ) (Option.some state) →
        Or (Eq left state) (Eq right state))
      (fun h => Or.inr (Option.some.inj h)) (fun _ _ h => False.elim (none_ne_some h)) index)
    index

/-- A decoder of radius `r` for two starts exists exactly when the cost difference of every word
with equal readings is at most twice the radius. -/
theorem decoder_iff_matching_word_bounds (left right : S) (r : Nat) :
    Iff (HasUniformArchiveDecoder (matchingStep next reading) cost equalReading
        (List.cons left (List.cons right List.nil)) r)
      (∀ word, compatible next reading word left right →
        let cap : Int := Int.ofNat (r.add r)
        And (cap.neg.le (wordGap next cost word left right))
          ((wordGap next cost word left right).le cap)) :=
  let cap : Int := Int.ofNat (r.add r)
  let bridge := decoder_iff_all_pair_gaps (matchingStep next reading) cost equalReading
    (List.cons left (List.cons right List.nil)) r
  have small : ∀ a : Int, (a.sub a).le cap := fun a =>
    Eq.subst (motive := fun z : Int => z.le cap) (Int.sub_self a).symm
      (Int.ofNat_le.mpr (Nat.zero_le _))
  Iff.intro
    (fun decoder word h => two_sided (bridge.mp decoder Nat.zero Nat.one left right rfl rfl
      (recordAlong next reading word left) _ _
      (replay_record next reading cost word left left (compatible_self next reading word left))
      (replay_record next reading cost word left right h)))
    (fun fits => bridge.mpr (fun i j x y hx hy archive a b runX runY =>
      have xy := replays_agree next reading cost archive x y a b runX runY
      have yx := replays_agree next reading cost archive y x b a runY runX
      have goal : And ((wordGap next cost (List.map PProd.fst archive) x y).le cap)
          ((wordGap next cost (List.map PProd.fst archive) y x).le cap) :=
        (start_in_pair i hx).elim
          (fun ex => (start_in_pair j hy).elim
            (fun ey => Eq.subst (motive := fun y => And ((wordGap next cost _ x y).le cap)
                ((wordGap next cost _ y x).le cap)) (ex.symm.trans ey)
              (And.intro (small _) (small _)))
            (fun ey => two_sided_back (Eq.subst (motive := fun x =>
                And (cap.neg.le (wordGap next cost _ x y)) ((wordGap next cost _ x y).le cap)) ex
              (Eq.subst (motive := fun y => And (cap.neg.le (wordGap next cost _ left y))
                ((wordGap next cost _ left y).le cap)) ey (fits _
                  (Eq.subst (motive := compatible next reading _ left) ey.symm
                    (Eq.subst (motive := fun x => compatible next reading _ x y) ex.symm
                      xy.left)))))))
          (fun ex => (start_in_pair j hy).elim
            (fun ey => (two_sided_back (Eq.subst (motive := fun y =>
                And (cap.neg.le (wordGap next cost _ y x)) ((wordGap next cost _ y x).le cap)) ey
              (Eq.subst (motive := fun x => And (cap.neg.le (wordGap next cost _ left x))
                ((wordGap next cost _ left x).le cap)) ex (fits _
                  (Eq.subst (motive := compatible next reading _ left) ex.symm
                    (Eq.subst (motive := fun y => compatible next reading _ y x) ey.symm
                      yx.left)))))).symm)
            (fun ey => Eq.subst (motive := fun y => And ((wordGap next cost _ x y).le cap)
                ((wordGap next cost _ y x).le cap)) (ex.symm.trans ey)
              (And.intro (small _) (small _))))
      Eq.subst (motive := fun a : Int => And ((a.sub b).le cap) ((b.sub a).le cap)) xy.right.left
        (Eq.subst (motive := fun b : Int => And (((costAlong next cost _ x).sub b).le cap)
          ((b.sub (costAlong next cost _ x)).le cap)) xy.right.right goal)))

end Replay

/-! ### Extreme differences of matching words -/

/-- For every pair of states the choice function reports that no action has equal readings, or it
returns actions with equal readings and the least and the greatest cost difference. -/
def CertifiesChoices (reading : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) : Prop :=
  ∀ left right, Option.rec (motive := fun _ => Prop)
    (∀ action, Not (Eq (reading right action) (reading left action)))
    (fun extrema => And (Eq (reading right extrema.fst) (reading left extrema.fst))
      (And (Eq (reading right extrema.snd) (reading left extrema.snd))
        (∀ action, Eq (reading right action) (reading left action) →
          And ((chargeDifference cost left right extrema.fst).le
              (chargeDifference cost left right action))
            ((chargeDifference cost left right action).le
              (chargeDifference cost left right extrema.snd)))))
    (choose left right)

/-- The least and the greatest cost difference of the words of a given length with equal
readings, computed one pair of states at a time. -/
def matchingExtrema (next : S → S) (cost : S → A → Int) (choose : S → S → Option (PProd A A))
    (ticks : Nat) : S → S → Option (PProd Int Int) :=
  Nat.rec (motive := fun _ => S → S → Option (PProd Int Int))
    (fun _ _ => Option.some ⟨Int.zero, Int.zero⟩)
    (fun _ rest left right => (choose left right).bind (fun first =>
      (rest (next left) (next right)).bind (fun tail => Option.some
        ⟨(chargeDifference cost left right first.fst).add tail.fst,
          (chargeDifference cost left right first.snd).add tail.snd⟩))) ticks

/-- What the computed extremes state about the words of a given length. -/
def ExtremaSpec (next : S → S) (reading : S → A → R) (cost : S → A → Int) (ticks : Nat)
    (left right : S) (result : Option (PProd Int Int)) : Prop :=
  Option.rec (motive := fun _ => Prop)
    (∀ word : List A, Eq word.length ticks → Not (compatible next reading word left right))
    (fun extrema => And
      (∀ word, Eq word.length ticks → compatible next reading word left right →
        And (extrema.fst.le (wordGap next cost word left right))
          ((wordGap next cost word left right).le extrema.snd))
      (And (Exists (fun word => And (Eq word.length ticks)
          (And (compatible next reading word left right)
            (Eq (wordGap next cost word left right) extrema.fst))))
        (Exists (fun word => And (Eq word.length ticks)
          (And (compatible next reading word left right)
            (Eq (wordGap next cost word left right) extrema.snd)))))) result

private theorem by_cons {A : Type v} {P : List A → Prop} {n : Nat}
    (h : ∀ a rest, Eq rest.length n → P (List.cons a rest)) :
    ∀ word : List A, Eq word.length n.succ → P word :=
  List.rec (motive := fun word => Eq word.length n.succ → P word)
    (fun bad => False.elim (Nat.noConfusion bad))
    (fun a rest _ size => h a rest (congrArg Nat.pred size))

private theorem by_nil {A : Type v} {P : List A → Prop} (h : P List.nil) :
    ∀ word : List A, Eq word.length Nat.zero → P word :=
  List.rec (motive := fun word => Eq word.length Nat.zero → P word) (fun _ => h)
    (fun _ _ _ bad => False.elim (Nat.noConfusion bad))

/-- The computed extremes are the exact extremes. -/
theorem matchingExtrema_correct (next : S → S) (reading : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices reading cost choose)
    (ticks : Nat) : ∀ left right, ExtremaSpec next reading cost ticks left right
      (matchingExtrema next cost choose ticks left right) :=
  Nat.rec (motive := fun ticks => ∀ left right, ExtremaSpec next reading cost ticks left right
      (matchingExtrema next cost choose ticks left right))
    (fun left right =>
      have only := Exists.intro (p := fun word : List A => And (Eq word.length Nat.zero)
          (And (compatible next reading word left right)
            (Eq (wordGap next cost word left right) Int.zero)))
        List.nil (And.intro rfl (And.intro True.intro rfl))
      And.intro (by_nil (fun _ => And.intro (Int.le_refl Int.zero) (Int.le_refl Int.zero)))
        (And.intro only only))
    (fun ticks ih left right =>
      let Spec := ExtremaSpec next reading cost ticks.succ left right
      let glue := fun (first : PProd A A) (tail : PProd Int Int) => PProd.mk
        ((chargeDifference cost left right first.fst).add tail.fst)
        ((chargeDifference cost left right first.snd).add tail.snd)
      have both : ∀ o, Option.rec (motive := fun _ => Prop)
          (∀ action, Not (Eq (reading right action) (reading left action)))
          (fun extrema => And (Eq (reading right extrema.fst) (reading left extrema.fst))
            (And (Eq (reading right extrema.snd) (reading left extrema.snd))
              (∀ action, Eq (reading right action) (reading left action) →
                And ((chargeDifference cost left right extrema.fst).le
                    (chargeDifference cost left right action))
                  ((chargeDifference cost left right action).le
                    (chargeDifference cost left right extrema.snd))))) o →
          ∀ t, ExtremaSpec next reading cost ticks (next left) (next right) t →
          Spec (o.bind (fun first => t.bind (fun tail => Option.some (glue first tail)))) :=
        fun o => Option.rec (motive := fun o => Option.rec (motive := fun _ => Prop)
            (∀ action, Not (Eq (reading right action) (reading left action)))
            (fun extrema => And (Eq (reading right extrema.fst) (reading left extrema.fst))
              (And (Eq (reading right extrema.snd) (reading left extrema.snd))
                (∀ action, Eq (reading right action) (reading left action) →
                  And ((chargeDifference cost left right extrema.fst).le
                      (chargeDifference cost left right action))
                    ((chargeDifference cost left right action).le
                      (chargeDifference cost left right extrema.snd))))) o →
            ∀ t, ExtremaSpec next reading cost ticks (next left) (next right) t →
            Spec (o.bind (fun first => t.bind (fun tail => Option.some (glue first tail)))))
          (fun blocked _ _ => by_cons (fun a _ _ h => blocked a h.left))
          (fun first hfirst t => Option.rec (motive := fun t =>
              ExtremaSpec next reading cost ticks (next left) (next right) t →
              Spec (t.bind (fun tail => Option.some (glue first tail))))
            (fun blocked => by_cons (fun _ rest size h => blocked rest size h.right))
            (fun _ htail =>
              have split : ∀ a rest, Eq (wordGap next cost (List.cons a rest) left right)
                  ((chargeDifference cost left right a).add
                    (wordGap next cost rest (next left) (next right))) := fun _ _ =>
                add_sub_add _ _ _ _
              And.intro
                (by_cons (fun a rest size h =>
                  have one := hfirst.right.right a h.left
                  have more := htail.left rest size h.right
                  And.intro
                    (Eq.subst (motive := Int.le _) (split a rest).symm
                      (Int.add_le_add one.left more.left))
                    (Eq.subst (motive := fun z : Int => z.le _) (split a rest).symm
                      (Int.add_le_add one.right more.right))))
                (And.intro
                  (htail.right.left.elim (fun word hw =>
                    Exists.intro (List.cons first.fst word) (And.intro (congrArg Nat.succ hw.left)
                      (And.intro (And.intro hfirst.left hw.right.left)
                        ((split first.fst word).trans (congrArg
                          (chargeDifference cost left right first.fst).add hw.right.right))))))
                  (htail.right.right.elim (fun word hw =>
                    Exists.intro (List.cons first.snd word) (And.intro (congrArg Nat.succ hw.left)
                      (And.intro (And.intro hfirst.right.left hw.right.left)
                        ((split first.snd word).trans (congrArg
                          (chargeDifference cost left right first.snd).add
                          hw.right.right)))))))) t) o
      both (choose left right) (certified left right) _ (ih (next left) (next right))) ticks

/-- The computed extremes lie between `-width` and `width`. -/
def fitsExtrema (width : Int) (result : Option (PProd Int Int)) : Prop :=
  Option.rec (motive := fun _ => Prop) True
    (fun extrema => And (width.neg.le extrema.fst) (extrema.snd.le width)) result

/-- The extremes fit exactly when every word of this length with equal readings does. -/
theorem fits_extrema_iff_word_bounds (next : S → S) (reading : S → A → R) (cost : S → A → Int)
    (choose : S → S → Option (PProd A A)) (certified : CertifiesChoices reading cost choose)
    (left right : S) (ticks : Nat) (width : Int) :
    Iff (fitsExtrema width (matchingExtrema next cost choose ticks left right))
      (∀ word : List A, Eq word.length ticks → compatible next reading word left right →
        And (width.neg.le (wordGap next cost word left right))
          ((wordGap next cost word left right).le width)) :=
  Option.rec (motive := fun o => ExtremaSpec next reading cost ticks left right o →
      Iff (fitsExtrema width o)
        (∀ word : List A, Eq word.length ticks → compatible next reading word left right →
          And (width.neg.le (wordGap next cost word left right))
            ((wordGap next cost word left right).le width)))
    (fun blocked => Iff.intro (fun _ word size h => False.elim (blocked word size h))
      (fun _ => True.intro))
    (fun _ spec => Iff.intro
      (fun fits word size h =>
        have bounds := spec.left word size h
        And.intro (Int.le_trans fits.left bounds.left) (Int.le_trans bounds.right fits.right))
      (fun every => And.intro
        (spec.right.left.elim (fun word h => Eq.subst (motive := width.neg.le) h.right.right
          (every word h.left h.right.left).left))
        (spec.right.right.elim (fun word h => Eq.subst (motive := fun z : Int => z.le width)
          h.right.right (every word h.left h.right.left).right))))
    (matchingExtrema next cost choose ticks left right)
    (matchingExtrema_correct next reading cost choose certified ticks left right)

/-! ### Words after a common return -/

/-- The word repeated a number of times. -/
def repeatWord (word : List A) (times : Nat) : List A :=
  Nat.rec (motive := fun _ => List A) List.nil (fun _ rest => word.append rest) times

private theorem split_word (n : Nat) : ∀ word : List A, Nat.le n word.length →
    Exists (fun first : List A => Exists (fun rest : List A => And (Eq word (first.append rest))
      (Eq first.length n))) :=
  Nat.rec (motive := fun n => ∀ word : List A, Nat.le n word.length →
      Exists (fun first : List A => Exists (fun rest : List A => And (Eq word (first.append rest))
        (Eq first.length n))))
    (fun word _ => Exists.intro List.nil (Exists.intro word (And.intro rfl rfl)))
    (fun n ih => List.rec (motive := fun word => Nat.le n.succ word.length →
        Exists (fun first : List A => Exists (fun rest : List A => And (Eq word (first.append rest))
          (Eq first.length n.succ))))
      (fun bad => False.elim (Nat.not_succ_le_zero n bad))
      (fun a rest _ long => (ih rest (Nat.le_of_succ_le_succ long)).elim (fun first h =>
        h.elim (fun more h => Exists.intro (List.cons a first) (Exists.intro more
          (And.intro (congrArg (List.cons a) h.left) (congrArg Nat.succ h.right))))))) n

section Return
variable (next : S → S) (reading : S → A → R) (cost : S → A → Int) {left right : S}

/-- When both orbits return after a word whose readings agree, the readings agree along all
repetitions of the word, and its cost difference is added every time. -/
theorem repeatWord_gap {word : List A} (backLeft : Eq (orbit next left word.length) left)
    (backRight : Eq (orbit next right word.length) right)
    (h : compatible next reading word left right) (times : Nat) :
    And (compatible next reading (repeatWord word times) left right)
      (Eq (wordGap next cost (repeatWord word times.succ) left right)
        ((wordGap next cost (repeatWord word times) left right).add
          (wordGap next cost word left right))) :=
  And.intro
    (Nat.rec (motive := fun times => compatible next reading (repeatWord word times) left right)
      True.intro (fun k ih =>
        (compatible_append_iff next reading word (repeatWord word k) left right).mpr
          (And.intro h (Eq.mpr (Eq.map₂ (compatible next reading (repeatWord word k))
            backLeft backRight) ih))) times)
    ((wordGap_append next cost word (repeatWord word times) left right).trans
      ((congrArg (wordGap next cost word left right).add
        (Eq.map₂ (wordGap next cost (repeatWord word times)) backLeft backRight)).trans
          (Int.add_comm _ _)))

/-- If every word of the length of a common return with equal readings has the cost difference
zero, then the cost difference of any word with equal readings occurs for a shorter word. -/
theorem compatible_gap_reduces {period : Nat} (positive : Nat.lt Nat.zero period)
    (backLeft : Eq (orbit next left period) left) (backRight : Eq (orbit next right period) right)
    (cancels : ∀ word : List A, Eq word.length period → compatible next reading word left right →
      Eq (wordGap next cost word left right) Int.zero)
    (word : List A) (h : compatible next reading word left right) :
    Exists (fun short : List A => And (Nat.lt short.length period)
      (And (compatible next reading short left right)
        (Eq (wordGap next cost word left right) (wordGap next cost short left right)))) :=
  Arithmetic.strongInduction (P := fun size => ∀ word : List A, Eq word.length size →
      compatible next reading word left right →
      Exists (fun short : List A => And (Nat.lt short.length period)
        (And (compatible next reading short left right)
          (Eq (wordGap next cost word left right) (wordGap next cost short left right)))))
    (fun _ ih word size h => (Nat.lt_or_ge word.length period).elim
      (fun short => Exists.intro word (And.intro short (And.intro h rfl)))
      (fun long => (split_word period word long).elim (fun first hs => hs.elim (fun rest hs =>
        have parts := (compatible_append_iff next reading first rest left right).mp
          (Eq.subst (motive := fun word => compatible next reading word left right) hs.left h)
        have endLeft : Eq (orbit next left first.length) left :=
          (congrArg (orbit next left) hs.right).trans backLeft
        have endRight : Eq (orbit next right first.length) right :=
          (congrArg (orbit next right) hs.right).trans backRight
        have less : Nat.lt rest.length word.length :=
          Eq.subst (motive := fun word : List A => Nat.lt rest.length word.length) hs.left.symm
            (Eq.subst (motive := Nat.lt rest.length)
              (List.length_append (as := first) (bs := rest)).symm
              (Nat.lt_add_of_pos_left (Eq.subst (motive := Nat.lt Nat.zero) hs.right.symm
                positive)))
        have reduced : Eq (wordGap next cost word left right)
            (wordGap next cost rest left right) :=
          (congrArg (fun word => wordGap next cost word left right) hs.left).trans
            ((wordGap_append next cost first rest left right).trans
              ((Eq.map₂ Int.add (cancels first hs.right parts.left)
                (Eq.map₂ (wordGap next cost rest) endLeft endRight)).trans (Int.zero_add _)))
        (ih rest.length (Eq.subst (motive := Nat.lt rest.length) size less) rest rfl
          (Eq.mp (Eq.map₂ (compatible next reading rest) endLeft endRight) parts.right)).elim
            (fun short found => Exists.intro short (And.intro found.left
              (And.intro found.right.left (reduced.trans found.right.right))))))))
    word.length word rfl h

/-- When both orbits return after `period` steps, a decoder of radius `r` exists exactly when
matching words of this length have equal costs and shorter ones differ by at most `2 * r`. -/
theorem decoder_iff_period_word_bounds [DecidableEq R] {period : Nat} (r : Nat)
    (positive : Nat.lt Nat.zero period) (backLeft : Eq (orbit next left period) left)
    (backRight : Eq (orbit next right period) right) :
    Iff (HasUniformArchiveDecoder (matchingStep next reading) cost equalReading
        (List.cons left (List.cons right List.nil)) r)
      (And (∀ word : List A, Eq word.length period → compatible next reading word left right →
          Eq (wordGap next cost word left right) Int.zero)
        (∀ word : List A, Nat.lt word.length period → compatible next reading word left right →
          let cap : Int := Int.ofNat (r.add r)
          And (cap.neg.le (wordGap next cost word left right))
            ((wordGap next cost word left right).le cap))) :=
  let bridge := decoder_iff_matching_word_bounds next reading cost left right r
  Iff.intro
    (fun decoder =>
      have fits := bridge.mp decoder
      And.intro
        (fun word size h =>
          have again := repeatWord_gap next reading cost
            ((congrArg (orbit next left) size).trans backLeft)
            ((congrArg (orbit next right) size).trans backRight) h
          Arithmetic.increment_eq_zero_of_bounded
            (g := fun k => wordGap next cost (repeatWord word k) left right)
            (fun k => (again k).right) (fun k => (fits _ (again k).left).left)
            (fun k => (fits _ (again k).left).right))
        (fun word _ => fits word))
    (fun checked => bridge.mpr (fun word h =>
      let cap : Int := Int.ofNat (r.add r)
      (compatible_gap_reduces next reading cost positive backLeft backRight checked.left
        word h).elim (fun short found =>
          Eq.subst (motive := fun z : Int => And (cap.neg.le z) (z.le cap))
            found.right.right.symm (checked.right short found.left found.right.left))))

/-- **Finite criterion after a common return.** When both orbits return after `period` steps, a
decoder of radius `r` exists exactly when both extremes for the length `period` vanish and the
extremes for shorter lengths lie between `-2 * r` and `2 * r`. -/
theorem decoder_iff_period_extrema [DecidableEq R] (choose : S → S → Option (PProd A A))
    (certified : CertifiesChoices reading cost choose) (left right : S) (period r : Nat)
    (positive : Nat.lt Nat.zero period) (backLeft : Eq (orbit next left period) left)
    (backRight : Eq (orbit next right period) right) :
    Iff (HasUniformArchiveDecoder (matchingStep next reading) cost equalReading
        (List.cons left (List.cons right List.nil)) r)
      (And (fitsExtrema Int.zero (matchingExtrema next cost choose period left right))
        (∀ ticks, Nat.lt ticks period → fitsExtrema (Int.ofNat (r.add r))
          (matchingExtrema next cost choose ticks left right))) :=
  let bounds := fits_extrema_iff_word_bounds next reading cost choose certified left right
  (decoder_iff_period_word_bounds next reading cost r positive backLeft backRight).trans
    (Iff.intro
      (fun h => And.intro
        ((bounds period Int.zero).mpr (fun word size valid =>
          have zero := h.left word size valid
          And.intro (Int.le_of_eq zero.symm) (Int.le_of_eq zero)))
        (fun ticks short => (bounds ticks (Int.ofNat (r.add r))).mpr (fun word size valid =>
          h.right word (Eq.subst (motive := fun n => Nat.lt n period) size.symm short) valid)))
      (fun h => And.intro
        (fun word size valid =>
          have zero := (bounds period Int.zero).mp h.left word size valid
          Int.le_antisymm zero.right zero.left)
        (fun word short valid => (bounds word.length (Int.ofNat (r.add r))).mp
          (h.right word.length short) word rfl valid)))

end Return

end Omega.Computability.ArchivePeriod
