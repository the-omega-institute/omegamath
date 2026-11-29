module
prelude
public import OmegaMath.Computability.ArchiveClockLasso

/-! Omega original.

Exhaustive bounded archive lasso enumeration and its finite replay-gap decision.
-/

public section
namespace Omega.Computability
open Omega

universe u v w

private def Listed {T : Type u} (x : T) (items : List T) : Prop :=
  List.rec (motive := fun _ => Prop) False (fun item _ rest => Or (Eq x item) rest) items

private theorem in_append {T : Type u} (x : T) (left right : List T) :
    Iff (Listed x (left.append right)) (Or (Listed x left) (Listed x right)) :=
  List.rec (motive := fun xs => Iff (Listed x (xs.append right)) (Or (Listed x xs) (Listed x right)))
    (Iff.intro Or.inr (fun h => h.elim False.elim (fun present => present)))
    (fun _ _ ih => Iff.intro
      (fun h => h.elim (fun first => Or.inl (Or.inl first))
        (fun rest => (ih.mp rest).elim (fun l => Or.inl (Or.inr l)) Or.inr))
      (fun h => h.elim (fun l => l.elim Or.inl (fun rest => Or.inr (ih.mpr (Or.inl rest))))
        (fun r => Or.inr (ih.mpr (Or.inr r))))) left

private noncomputable def listMap {S : Type u} {T : Type v} (f : S → T) (source : List S) : List T :=
  List.rec .nil (fun head _ tail => .cons (f head) tail) source

private theorem in_map {S : Type u} {T : Type v} (f : S → T) (source : List S) (value : T) :
    Iff (Listed value (listMap f source)) (Exists (fun x => And (Listed x source) (Eq value (f x)))) :=
  let right items := Exists (fun x => And (Listed x items) (Eq value (f x)))
  List.rec (motive := fun items => Iff (Listed value (listMap f items)) (right items))
    (Iff.intro False.elim (fun r => r.elim fun _ h => h.left))
    (fun head _ ih => Iff.intro
      (fun h => h.elim (fun yes => Exists.intro head (And.intro (Or.inl rfl) yes))
        (fun later => (ih.mp later).elim fun x hx => Exists.intro x (And.intro (Or.inr hx.left) hx.right)))
      (fun h => h.elim fun x hx => hx.left.elim
        (fun yes => Or.inl (hx.right.trans (congrArg f yes)))
        (fun later => Or.inr (ih.mpr (Exists.intro x (And.intro later hx.right)))))) source

private noncomputable def listFlatMap {S : Type u} {T : Type v} (f : S → List T) (source : List S) : List T :=
  List.rec .nil (fun head _ tail => (f head).append tail) source

private theorem in_flatMap {S : Type u} {T : Type v} (f : S → List T) (source : List S) (value : T) :
    Iff (Listed value (listFlatMap f source)) (Exists (fun x => And (Listed x source) (Listed value (f x)))) :=
  let right items := Exists (fun x => And (Listed x items) (Listed value (f x)))
  List.rec (motive := fun items => Iff (Listed value (listFlatMap f items)) (right items))
    (Iff.intro False.elim (fun r => r.elim fun _ h => h.left))
    (fun head tail ih =>
      let law := in_append value (f head) (listFlatMap f tail)
      Iff.intro
        (fun h => (law.mp h).elim (fun here => Exists.intro head (And.intro (Or.inl rfl) here))
          (fun later => (ih.mp later).elim fun x hx => Exists.intro x (And.intro (Or.inr hx.left) hx.right)))
        (fun h => h.elim fun x hx => law.mpr (hx.left.elim
          (fun same => Or.inl (Eq.subst (motive := fun i => Listed value (f i)) same hx.right))
          (fun later => Or.inr (ih.mpr (Exists.intro x (And.intro later hx.right))))))) source

private theorem listed_iff_index {T : Type u} (x : T) (items : List T) :
    Iff (Listed x items) (Exists (fun i => Eq (archiveStartAt items i) (.some x))) :=
  let found (xs : List T) := Exists (fun i => Eq (archiveStartAt xs i) (.some x))
  List.rec (motive := fun xs => Iff (Listed x xs) (found xs))
    (Iff.intro False.elim (fun pull => pull.elim fun _ no => Eq.subst
      (motive := fun o : Option T => Option.casesOn (motive := fun _ => Prop) o True (fun _ => False)) no True.intro))
    (fun head tail ih => Iff.intro
      (fun h => h.elim (fun here => Exists.intro Nat.zero (congrArg Option.some here.symm))
        (fun other => (ih.mp other).elim fun i hi => Exists.intro i.succ hi))
      (fun h => h.elim fun i hi =>
        Nat.rec (motive := fun k => Eq (archiveStartAt (.cons head tail) k) (.some x) → Listed x (.cons head tail))
          (fun here => Or.inl (congrArg (fun (o : Option T) => o.getD head) here.symm))
          (fun k _ rest => Or.inr (ih.mpr (Exists.intro k rest))) i hi)) items

private def AllListed {T : Type u} (alphabet word : List T) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun letter _ tail => And (Listed letter alphabet) tail) word

private noncomputable def boundedWords {T : Type u} (alphabet : List T) (budget : Nat) : List (List T) :=
  Nat.rec (.cons .nil .nil) (fun _ words =>
    .cons .nil (listFlatMap (fun letter => listMap (List.cons letter) words) alphabet)) budget

private theorem word_occurs_iff {T : Type u} (alphabet : List T) (budget : Nat) (word : List T) :
    Iff (Listed word (boundedWords alphabet budget)) (And (Nat.le word.length budget) (AllListed alphabet word)) :=
  let goal (n : Nat) := ∀ word : List T,
    Iff (Listed word (boundedWords alphabet n)) (And (Nat.le word.length n) (AllListed alphabet word))
  Nat.rec (motive := goal)
    (fun word => List.casesOn (motive := fun w => Iff (Listed w (boundedWords alphabet Nat.zero))
      (And (Nat.le w.length Nat.zero) (AllListed alphabet w))) word
      (Iff.intro (fun _ => And.intro (Nat.zero_le _) True.intro) (fun _ => Or.inl rfl))
      (fun _ tail => Iff.intro
        (fun h => h.elim (fun eq => False.elim (Nat.not_succ_le_zero tail.length
          (Eq.subst (motive := fun n => Nat.le n Nat.zero) (congrArg List.length eq).symm (Nat.zero_le Nat.zero)))) False.elim)
        (fun h => False.elim (Nat.not_succ_le_zero tail.length h.left))))
    (fun n ih word =>
      let prev := boundedWords alphabet n
      let more := fun letter => listMap (List.cons letter) prev
      Iff.intro
        (fun found => found.elim
          (fun empty => Eq.subst (motive := fun (w : List T) => And (Nat.le w.length n.succ) (AllListed alphabet w)) empty.symm
            (And.intro (Nat.zero_le _) True.intro))
          (fun other => ((in_flatMap more alphabet word).mp other).elim fun letter seen =>
            ((in_map (List.cons letter) prev word).mp seen.right).elim fun tail hasTail =>
            let ok := (ih tail).mp hasTail.left
            Eq.subst (motive := fun (w : List T) => And (Nat.le w.length n.succ) (AllListed alphabet w)) hasTail.right.symm
              (And.intro (Nat.succ_le_succ ok.left) (And.intro seen.left ok.right))))
        (fun valid => List.casesOn (motive := fun w => And (Nat.le w.length n.succ) (AllListed alphabet w) →
          Listed w (boundedWords alphabet n.succ)) word (fun _ => Or.inl rfl) (fun letter tail ht =>
            let tailIn := (ih tail).mpr (And.intro (Nat.le_of_succ_le_succ ht.left) ht.right.right)
            let combined := (in_map (List.cons letter) prev (.cons letter tail)).mpr
              (Exists.intro tail (And.intro tailIn rfl))
            Or.inr ((in_flatMap more alphabet (.cons letter tail)).mpr
              (Exists.intro letter (And.intro ht.right.left combined)))) valid)) budget word


private noncomputable def splits {T : Type u} (word : List T) : List (PProd (List T) (List T)) :=
  List.rec (.cons ⟨.nil, .nil⟩ .nil) (fun head tail rest =>
    .cons ⟨.nil, .cons head tail⟩ (listMap (fun p => PProd.mk (.cons head p.fst) p.snd) rest)) word

private theorem split_listed {T : Type u} (initial segment : List T) :
    Listed (PProd.mk initial segment) (splits (initial.append segment)) :=
  List.rec (motive := fun p => Listed (PProd.mk p segment) (splits (p.append segment)))
    (List.casesOn (motive := fun s : List T => Listed (PProd.mk (List.nil : List T) s) (splits s)) segment
      (Or.inl rfl) (fun _ _ => Or.inl rfl))
    (fun head tail earlier => Or.inr ((in_map (fun p : PProd (List T) (List T) =>
      PProd.mk (List.cons head p.fst) p.snd) (splits (tail.append segment))
      (PProd.mk (List.cons head tail) segment)).mpr
        (Exists.intro (PProd.mk tail segment) (And.intro earlier rfl)))) initial

private theorem listed_split {T : Type u} (word : List T) (pair : PProd (List T) (List T))
    (present : Listed pair (splits word)) : Eq word (pair.fst.append pair.snd) :=
  List.rec (motive := fun w => ∀ pair : PProd (List T) (List T), Listed pair (splits w) →
      Eq w (pair.fst.append pair.snd))
    (fun _ found => found.elim (fun e => congrArg (fun p : PProd (List T) (List T) => p.fst.append p.snd) e.symm) False.elim)
    (fun head tail ih pair found => found.elim
      (fun e => congrArg (fun p : PProd (List T) (List T) => p.fst.append p.snd) e.symm)
      (fun inside => ((in_map (fun p : PProd (List T) (List T) => PProd.mk (List.cons head p.fst) p.snd)
        (splits tail) pair).mp inside).elim fun earlier proof =>
        (congrArg (List.cons head) (ih earlier proof.left)).trans
          (congrArg (fun p : PProd (List T) (List T) => p.fst.append p.snd) proof.right.symm))) word pair present

private theorem append_length {T : Type u} (initial segment : List T) :
    Eq (initial.append segment).length (initial.length.add segment.length) :=
  List.rec (motive := fun p => Eq (p.append segment).length (p.length.add segment.length))
    (Nat.zero_add segment.length).symm
    (fun _ tail ih => (congrArg Nat.succ ih).trans (Nat.succ_add tail.length segment.length).symm) initial

private theorem append_letters {T : Type u} (alphabet initial segment : List T)
    (first : AllListed alphabet initial) (last : AllListed alphabet segment) :
    AllListed alphabet (initial.append segment) :=
  List.rec (motive := fun p => AllListed alphabet p → AllListed alphabet (p.append segment))
    (fun _ => last) (fun _ _ ih seen => And.intro seen.left (ih seen.right)) initial first

/-- Exhaustive prefix/segment candidates from a finite alphabet and one total length budget. -/
noncomputable def boundedArchiveLassos {A : Type v} {R : Type w}
    (alphabet : List (PProd A R)) (budget : Nat) : List (ArchiveLasso A R) :=
  listFlatMap splits (boundedWords alphabet budget)

theorem boundedArchiveLassos_within {A : Type v} {R : Type w} (alphabet : List (PProd A R))
    (budget index : Nat) (lasso : ArchiveLasso A R)
    (found : Eq (archiveStartAt (boundedArchiveLassos alphabet budget) index) (.some lasso)) :
    Nat.le (lasso.fst.length.add lasso.snd.length) budget :=
  let present := (listed_iff_index _ _).mpr (Exists.intro index found)
  ((in_flatMap splits (boundedWords alphabet budget) lasso).mp present).elim fun word recorded =>
    have len := (congrArg List.length (listed_split word lasso recorded.right)).trans (append_length lasso.fst lasso.snd)
    Eq.subst (motive := fun n => Nat.le n budget) len ((word_occurs_iff alphabet budget word).mp recorded.left).left

private theorem candidates_cover_listed {A : Type v} {R : Type w} (alphabet : List (PProd A R))
    (budget : Nat) (initial segment : List (PProd A R))
    (first : AllListed alphabet initial) (last : AllListed alphabet segment)
    (within : Nat.le (initial.length.add segment.length) budget) :
    Exists (fun i => Eq (archiveStartAt (boundedArchiveLassos alphabet budget) i) (.some ⟨initial, segment⟩)) :=
  let word := initial.append segment
  have len := Eq.subst (motive := fun n => Nat.le n budget) (append_length initial segment).symm within
  let present := (word_occurs_iff alphabet budget word).mpr (And.intro len (append_letters alphabet initial segment first last))
  (listed_iff_index _ _).mp ((in_flatMap splits (boundedWords alphabet budget) _).mpr
    (Exists.intro word (And.intro present (split_listed initial segment))))

/-- A complete alphabet includes every short prefix/segment in the scan. -/
theorem boundedArchiveLassos_cover {A : Type v} {R : Type w} (alphabet : List (PProd A R))
    (complete : ∀ e, Exists (fun i => Eq (archiveStartAt alphabet i) (.some e)))
    (budget : Nat) (initial segment : List (PProd A R))
    (within : Nat.le (initial.length.add segment.length) budget) :
    Exists (fun i => Eq (archiveStartAt (boundedArchiveLassos alphabet budget) i) (.some ⟨initial, segment⟩)) :=
  have contains (word : List (PProd A R)) : AllListed alphabet word :=
    List.rec (motive := AllListed alphabet) True.intro
      (fun head _ tail => And.intro ((listed_iff_index head alphabet).mpr (complete head)) tail) word
  candidates_cover_listed alphabet budget initial segment (contains initial) (contains segment) within


variable {S : Type u} {A : Type v} {R : Type w}
variable (step : S → A → Option (PProd S R)) (cost : S → A → Int)
variable (sameReading : R → R → Bool)

/-- Exhaustive bounded lasso search for one ordered pair of allowed starts. -/
noncomputable def findBoundedArchiveLasso (samePair : PProd S S → PProd S S → Bool)
    (isZero : Int → Bool) (start : PProd S S) (states : List S) (alphabet : List (PProd A R)) :
    Option (PProd (ArchiveLasso A R) Int) :=
  findNonzeroArchiveLasso step cost sameReading samePair isZero start
    (boundedArchiveLassos alphabet (states.length.mul states.length.pred))

theorem findBoundedArchiveLasso_and_short_bounds_correct
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (states : List S) (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x)))
    (alphabet : List (PProd A R))
    (listsAlphabet : ∀ e, Exists (fun i => Eq (archiveStartAt alphabet i) (.some e))) (limit : Int) :
    let budget := states.length.mul states.length.pred
    let within (record : List (PProd A R)) := ∀ left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)
    Iff (∀ record, within record)
      (And (Eq (findBoundedArchiveLasso step cost sameReading samePair isZero start states alphabet) .none)
        (∀ record, Nat.le (List.length record) budget → within record)) :=
  let budget := states.length.mul states.length.pred
  archiveLassoScan_and_short_bounds_correct step cost sameReading correct samePair pairSound isZero zeroSound
    start states compare listsStates (boundedArchiveLassos alphabet budget) limit
    (fun lasso _ _ _ _ _ within => boundedArchiveLassos_cover alphabet listsAlphabet budget lasso.fst lasso.snd within)
    (boundedArchiveLassos_within alphabet budget)


private def GapWithin (start : PProd S S) (record : List (PProd A R)) (bound : Int) : Prop :=
  ∀ left right,
    Eq (replayArchiveClock step cost sameReading record start.fst) (.some left) →
    Eq (replayArchiveClock step cost sameReading record start.snd) (.some right) →
    And ((left.sub right).le bound) ((right.sub left).le bound)

private theorem no_replay_value (value : Int) (inconsistent : Eq (Option.none : Option Int) (.some value)) : False :=
  Eq.subst (motive := fun o : Option Int => Option.casesOn (motive := fun _ => Prop) o True (fun _ => False))
    inconsistent True.intro

private theorem finite_record_bound (start : PProd S S) (record : List (PProd A R)) :
    Exists (fun bound => GapWithin step cost sameReading start record bound) :=
  let leftReplay := replayArchiveClock step cost sameReading record start.fst
  let rightReplay := replayArchiveClock step cost sameReading record start.snd
  Option.casesOn (motive := fun guess => Eq leftReplay guess → Exists (fun bound =>
      GapWithin step cost sameReading start record bound)) leftReplay
    (fun none => Exists.intro Int.zero (fun x _ observed _ => False.elim (no_replay_value x (none.symm.trans observed))))
    (fun x leftHit => Option.casesOn (motive := fun guess => Eq rightReplay guess → Exists (fun bound =>
        GapWithin step cost sameReading start record bound)) rightReplay
      (fun none => Exists.intro Int.zero (fun _ y _ observed => False.elim (no_replay_value y (none.symm.trans observed))))
      (fun y rightHit =>
        let l := x.sub y
        let r := y.sub x
        have covers (limit : Int) (first : l.le limit) (last : r.le limit) :
            GapWithin step cost sameReading start record limit :=
          fun a b left right =>
            let hasA := congrArg (fun o : Option Int => o.getD a) (leftHit.symm.trans left)
            let hasB := congrArg (fun o : Option Int => o.getD b) (rightHit.symm.trans right)
            And.intro (Eq.subst (motive := fun d : Int => d.le limit) (Eq.map₂ Int.sub hasA hasB) first)
              (Eq.subst (motive := fun d : Int => d.le limit) (Eq.map₂ Int.sub hasB hasA) last)
        (Int.le_total l r).elim
          (fun order => Exists.intro r (covers r order (Int.le_refl r)))
          (fun order => Exists.intro l (covers l (Int.le_refl l) order))) rfl) rfl

private theorem finite_word_list_bound (start : PProd S S) (words : List (List (PProd A R))) :
    Exists (fun bound => ∀ record, Listed record words → GapWithin step cost sameReading start record bound) :=
  let boundFor := fun words limit => ∀ record, Listed record words → GapWithin step cost sameReading start record limit
  have widen {a b : Int} (ordered : a.le b) (record : List (PProd A R))
      (cert : GapWithin step cost sameReading start record a) : GapWithin step cost sameReading start record b :=
    fun left right seenL seenR =>
      have fits := cert left right seenL seenR
      And.intro (Int.le_trans fits.left ordered) (Int.le_trans fits.right ordered)
  List.rec (motive := fun xs => Exists (fun limit => boundFor xs limit))
    (Exists.intro Int.zero (fun _ impossible => False.elim impossible))
    (fun head _ ih => (finite_record_bound step cost sameReading start head).elim fun own records =>
      ih.elim fun later supported =>
      have combine (limit : Int) (headBound : own.le limit) (tailBound : later.le limit) :
          ∀ record, Listed record (.cons head _) → GapWithin step cost sameReading start record limit :=
        fun record located => located.elim
          (fun here => Eq.subst (motive := fun w => GapWithin step cost sameReading start w limit)
            here.symm (widen headBound head records))
          (fun rest => widen tailBound record (supported record rest))
      (Int.le_total own later).elim
        (fun order => Exists.intro later (combine later order (Int.le_refl later)))
        (fun order => Exists.intro own (combine own (Int.le_refl own) order))) words

/-- The exhaustive scan decides whether the two starts have uniformly bounded
    differences over all jointly compatible archives. -/
theorem findBoundedArchiveLasso_none_iff_exists_gap_bound
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y))
    (samePair : PProd S S → PProd S S → Bool)
    (pairSound : ∀ p q, Iff (Eq (samePair p q) Bool.true) (Eq p q))
    (isZero : Int → Bool) (zeroSound : ∀ gap, Iff (Eq (isZero gap) Bool.true) (Eq gap Int.zero))
    (start : PProd S S) (states : List S) (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y)))
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x)))
    (alphabet : List (PProd A R)) (listsAlphabet : ∀ e, Exists (fun i => Eq (archiveStartAt alphabet i) (.some e))) :
    Iff (Eq (findBoundedArchiveLasso step cost sameReading samePair isZero start states alphabet) .none)
      (Exists (fun bound : Int => ∀ record left right,
        Eq (replayArchiveClock step cost sameReading record start.fst) (.some left) →
        Eq (replayArchiveClock step cost sameReading record start.snd) (.some right) →
        And ((left.sub right).le bound) ((right.sub left).le bound))) :=
  let budget := states.length.mul states.length.pred
  let law := findBoundedArchiveLasso_and_short_bounds_correct step cost sameReading correct
    samePair pairSound isZero zeroSound start states compare listsStates alphabet listsAlphabet
  Iff.intro
    (fun exhausted =>
      (finite_word_list_bound step cost sameReading start (boundedWords alphabet budget)).elim
        fun bound within =>
      have listed (record : List (PProd A R)) : AllListed alphabet record :=
        List.rec (motive := AllListed alphabet) True.intro
          (fun head _ tail => And.intro ((listed_iff_index head alphabet).mpr (listsAlphabet head)) tail) record
      have shortBound : ∀ record, Nat.le (List.length record) budget → GapWithin step cost sameReading start record bound :=
        fun record short => within record ((word_occurs_iff alphabet budget record).mpr (And.intro short (listed record)))
      Exists.intro bound ((law bound).mpr (And.intro exhausted shortBound)))
    (fun bounded => bounded.elim fun bound all => ((law bound).mp all).left)

end Omega.Computability
