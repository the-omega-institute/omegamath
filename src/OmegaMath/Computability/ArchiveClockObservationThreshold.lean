/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockFixedRate
import all OmegaMath.Computability.ArchiveClockObservedPhaseGraph
import Init.Data.List.FinRange
import Init.Data.Vector.Lemmas
import Init.Data.List.MinMax
import Init.Omega

public section
namespace Omega.Computability.ArchiveTables.ArchivePhaseGraph

private def WithUndirectedEdge {V : Type} (edge : V → V → Nat → Prop) (a b : V) (c : Nat)
    (x y : V) (w : Nat) : Prop :=
  edge x y w ∨ (x=a ∧ y=b ∧ w=c) ∨ (x=b ∧ y=a ∧ w=c)

private def UsesBridge {V : Type} (edge : V → V → Nat → Prop)
    (start finish a b : V) (weight cost : Nat) : Prop :=
  ∃ before after, WeightedWalk edge start before a ∧ WeightedWalk edge b after finish ∧
    weight = before+cost+after

private theorem SimpleWeightedWalk.finish_mem {V : Type} {edge : V → V → Nat → Prop}
    {start finish : V} {w : Nat} {seen : List V}
    (route : SimpleWeightedWalk edge start w finish seen) : finish ∈ seen := by
  cases route with
  | nil => simp
  | snoc => simp

private theorem SimpleWeightedWalk.split_bridge {V : Type} {edge : V → V → Nat → Prop}
    {start finish a b : V} {w c : Nat} {seen : List V}
    (route : SimpleWeightedWalk (WithUndirectedEdge edge a b c) start w finish seen) :
    WeightedWalk edge start w finish ∨
      (a ∈ seen ∧ b ∈ seen ∧
        (UsesBridge edge start finish a b w c ∨ UsesBridge edge start finish b a w c)) := by
  induction route with
  | nil => exact Or.inl .nil
  | @snoc w x y c' seen previous link fresh prior =>
    rcases link with old | ⟨forward, dest, cost⟩ | ⟨reverse, dest, cost⟩
    · rcases prior with oldPath | ⟨seenA,seenB,route | route⟩
      · exact Or.inl (.snoc oldPath old)
      · obtain ⟨left,right,tailL,tailR,price⟩ := route
        exact Or.inr ⟨List.mem_cons.mpr (Or.inr seenA),List.mem_cons.mpr (Or.inr seenB),
          Or.inl ⟨left,right+c',tailL,.snoc tailR old,by omega⟩⟩
      · obtain ⟨left,right,tailL,tailR,price⟩ := route
        exact Or.inr ⟨List.mem_cons.mpr (Or.inr seenA),List.mem_cons.mpr (Or.inr seenB),
          Or.inr ⟨left,right+c',tailL,.snoc tailR old,by omega⟩⟩
    · subst x y c'
      rcases prior with oldPath | ⟨_,seenB,_⟩
      · exact Or.inr ⟨List.mem_cons.mpr (Or.inr previous.finish_mem), List.mem_cons.mpr (Or.inl rfl),
          Or.inl ⟨w,0,oldPath,.nil,by simp⟩⟩
      · exact False.elim (fresh seenB)
    · subst x y c'
      rcases prior with oldPath | ⟨seenA,_,_⟩
      · exact Or.inr ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr previous.finish_mem),
          Or.inr ⟨w,0,oldPath,.nil,by simp⟩⟩
      · exact False.elim (fresh seenA)

private theorem observedAddition_paths {V : Type} [DecidableEq V] {edge : V → V → Nat → Prop}
    {start finish a b : V} {w c : Nat}
    (route : WeightedWalk (WithUndirectedEdge edge a b c) start w finish) :
    ∃ smaller, smaller ≤ w ∧
      (WeightedWalk edge start smaller finish ∨
        UsesBridge edge start finish a b smaller c ∨ UsesBridge edge start finish b a smaller c) := by
  obtain ⟨weight,seen,simple,short⟩ := route.removeCycles
  refine ⟨weight,short,?_⟩
  rcases simple.split_bridge with old | ⟨_,_,via⟩
  · exact Or.inl old
  · exact Or.inr via

private def throughEdge {V : Type} (costs : V → V → Option Nat)
    (a b start finish : V) (c : Nat) : Option Nat :=
  (costs start a).bind fun l => (costs b finish).map fun r => l+c+r

private def addEdgeDistance {V : Type} (costs : V → V → Option Nat)
    (a b : V) (c : Nat) (start finish : V) : Option Nat :=
  ([costs start finish, throughEdge costs a b start finish c,
      throughEdge costs b a start finish c].filterMap id).min?

private theorem WeightedWalk.in_extended {V : Type} {edge : V → V → Nat → Prop}
    {start finish a b : V} {w c : Nat} (walk : WeightedWalk edge start w finish) :
    WeightedWalk (WithUndirectedEdge edge a b c) start w finish := by
  exact walk.mapVertices id (fun _ _ _ h => Or.inl h)

private theorem addEdgeDistance_exact {V : Type} [DecidableEq V] {edge : V → V → Nat → Prop}
    (costs : V → V → Option Nat)
    (exactCost : ∀ x y, ExactMinimum (fun w => WeightedWalk edge x w y) (costs x y))
    (a b : V) (c : Nat) (start finish : V) :
    ExactMinimum (fun w => WeightedWalk (WithUndirectedEdge edge a b c) start w finish)
      (addEdgeDistance costs a b c start finish) := by
  have traverse (x y : V)
      (link : WithUndirectedEdge edge a b c x y c) (w : Nat)
      (reported : throughEdge costs x y start finish c = some w) :
      WeightedWalk (WithUndirectedEdge edge a b c) start w finish := by
    obtain ⟨left, before, after⟩ := Option.bind_eq_some_iff.mp reported
    obtain ⟨right, past, rfl⟩ := Option.map_eq_some_iff.mp after
    have initial := ((exactCost start x).1 _ before).in_extended (a := a) (b := b) (c := c)
    have final := ((exactCost y finish).1 _ past).in_extended (a := a) (b := b) (c := c)
    exact (.snoc initial link : WeightedWalk (WithUndirectedEdge edge a b c) start (left+c) y).append final
  have costBound (x y : V) (w : Nat) (route : UsesBridge edge start finish x y w c) :
      ∃ n, throughEdge costs x y start finish c = some n ∧ n ≤ w := by
    obtain ⟨left,right,initial,final,rfl⟩ := route
    obtain ⟨first,before,firstLe⟩ := (exactCost start x).2 _ initial
    obtain ⟨last,after,lastLe⟩ := (exactCost y finish).2 _ final
    exact ⟨first+c+last, by simp [throughEdge,before,after], by omega⟩
  apply listMin_exact
  · intro w candidate
    obtain ⟨entry,present,found⟩ := List.mem_filterMap.mp candidate
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with same | forward | reverse
    · rw [same] at found
      exact ((exactCost start finish).1 _ found).in_extended
    · rw [forward] at found
      exact traverse a b (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) w found
    · rw [reverse] at found
      exact traverse b a (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) w found
  · intro w path
    obtain ⟨shorter,short,before | forward | reverse⟩ := observedAddition_paths path
    · obtain ⟨n,found,lower⟩ := (exactCost start finish).2 _ before
      exact ⟨n,List.mem_filterMap.mpr ⟨costs start finish,by simp,found⟩,Nat.le_trans lower short⟩
    · obtain ⟨n,found,lower⟩ := costBound a b _ forward
      exact ⟨n,List.mem_filterMap.mpr ⟨throughEdge costs a b start finish c,by simp,found⟩,
        Nat.le_trans lower short⟩
    · obtain ⟨n,found,lower⟩ := costBound b a _ reverse
      exact ⟨n,List.mem_filterMap.mpr ⟨throughEdge costs b a start finish c,by simp,found⟩,
        Nat.le_trans lower short⟩

private theorem WeightedWalk.flipDirection {V : Type} {edge : V → V → Nat → Prop}
    (symm : ∀ x y w, edge x y w → edge y x w)
    {a b : V} {w : Nat} (path : WeightedWalk edge a w b) :
    WeightedWalk edge b w a := by
  induction path with
  | nil => exact .nil
  | @snoc n x y c _ link prior =>
    have one : WeightedWalk edge y c x := by
      simpa only [Nat.zero_add] using WeightedWalk.snoc WeightedWalk.nil (symm x y c link)
    simpa only [Nat.add_comm c n] using one.append prior

private theorem disconnect_missing_routes {V : Type} {edge : V → V → Nat → Prop}
    (symm : ∀ x y w, edge x y w → edge y x w)
    (costs : V → V → Option Nat)
    (exactCost : ∀ x y, ExactMinimum (fun w => WeightedWalk edge x w y) (costs x y))
    (a b start finish : V) (c : Nat)
    (separated : costs a b = none) :
    (costs start finish = none ∨
      (throughEdge costs a b start finish c = none ∧ throughEdge costs b a start finish c = none)) ∧
    (throughEdge costs a b start finish c = none ∨ throughEdge costs b a start finish c = none) := by
  have oldNoPath : ¬ ∃ n, WeightedWalk edge a n b := by
    intro ⟨n, trace⟩
    obtain ⟨best, found, _⟩ := (exactCost a b).2 n trace
    rw [separated] at found
    cases found
  have givenBeforeAfter (x y : V) (w : Nat) (found : throughEdge costs x y start finish c = some w) :
      ∃ left right, WeightedWalk edge start left x ∧ WeightedWalk edge y right finish := by
    obtain ⟨left, first, after⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨right, second, _⟩ := Option.map_eq_some_iff.mp after
    exact ⟨left,right,(exactCost start x).1 left first,(exactCost y finish).1 right second⟩
  have reversal (s t : V) (w : Nat) (trace : WeightedWalk edge s w t) :
      WeightedWalk edge t w s := trace.flipDirection symm
  refine ⟨?_,?_⟩
  · cases h : costs start finish with
    | none => exact Or.inl rfl
    | some w =>
      have known := (exactCost start finish).1 _ h
      apply Or.inr
      constructor
      · cases forward : throughEdge costs a b start finish c with
        | none => rfl
        | some value =>
          obtain ⟨left,right,first,last⟩ := givenBeforeAfter a b value forward
          exact False.elim (oldNoPath ⟨_,((reversal _ _ _ first).append known).append
            (reversal _ _ _ last)⟩)
      · cases reverse : throughEdge costs b a start finish c with
        | none => rfl
        | some value =>
          obtain ⟨left,right,first,last⟩ := givenBeforeAfter b a value reverse
          exact False.elim (oldNoPath ⟨_,(last.append (reversal _ _ _ known)).append first⟩)
  · cases forward : throughEdge costs a b start finish c with
    | none => exact Or.inl rfl
    | some firstWeight =>
      apply Or.inr
      cases reverse : throughEdge costs b a start finish c with
      | none => rfl
      | some secondWeight =>
        obtain ⟨left,right,first,last⟩ := givenBeforeAfter a b firstWeight forward
        obtain ⟨left',right',first',last'⟩ := givenBeforeAfter b a secondWeight reverse
        exact False.elim (oldNoPath ⟨_,(reversal _ _ _ first).append first'⟩)

private def addEdgeDistanceFast {V : Type} (costs : V → V → Option Nat)
    (a b : V) (c : Nat) : V → V → Option Nat :=
  match costs a b with
  | some _ => addEdgeDistance costs a b c
  | none => fun start finish => (costs start finish).or
      ((throughEdge costs a b start finish c).or (throughEdge costs b a start finish c))

private theorem addEdgeDistanceFast_eq {V : Type} {edge : V → V → Nat → Prop}
    (symm : ∀ x y w, edge x y w → edge y x w)
    (costs : V → V → Option Nat)
    (exactCost : ∀ x y, ExactMinimum (fun w => WeightedWalk edge x w y) (costs x y))
    (a b : V) (c : Nat) (start finish : V) :
    addEdgeDistanceFast costs a b c start finish = addEdgeDistance costs a b c start finish := by
  cases separated : costs a b with
  | some old => simp [addEdgeDistanceFast,separated]
  | none =>
    simp only [addEdgeDistanceFast,separated]
    obtain ⟨h1,h2⟩ := disconnect_missing_routes symm costs exactCost a b start finish c separated
    unfold addEdgeDistance
    rcases h1 with noOld | ⟨noLeft,noRight⟩
    · rcases h2 with noLeft | noRight
      · rw [noOld,noLeft]
        cases throughEdge costs b a start finish c <;> rfl
      · rw [noOld,noRight]
        cases throughEdge costs a b start finish c <;> rfl
    · rw [noLeft,noRight]
      cases costs start finish <;> rfl

private def UndirectedWeightedArcs {V : Type} (arcs : List (V × V × Nat))
    (a b : V) (w : Nat) : Prop := (a,b,w) ∈ arcs ∨ (b,a,w) ∈ arcs

private theorem UndirectedWeightedArcs.cons {V : Type} (arcs : List (V × V × Nat))
    (a b : V) (w : Nat) :
    UndirectedWeightedArcs ((a,b,w)::arcs) =
      WithUndirectedEdge (UndirectedWeightedArcs arcs) a b w := by
  funext x y c
  apply propext
  simp only [UndirectedWeightedArcs, WithUndirectedEdge, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ((⟨rfl,rfl,rfl⟩ | existing) | (⟨rfl,rfl,rfl⟩ | existing))
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
    · exact Or.inl (Or.inl existing)
    · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
    · exact Or.inl (Or.inr existing)
  · rintro ((existing | existing) | (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩))
    · exact Or.inl (Or.inr existing)
    · exact Or.inr (Or.inr existing)
    · exact Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

private theorem row_unreachable_update {V : Type} (costs : V → V → Option Nat)
    (a b : V) (w : Nat) (source finish : V)
    (left : costs source a = none) (right : costs source b = none) :
    addEdgeDistanceFast costs a b w source finish = costs source finish := by
  have forward : throughEdge costs a b source finish w = none := by simp [throughEdge,left]
  have reverse : throughEdge costs b a source finish w = none := by simp [throughEdge,right]
  cases link : costs a b with
  | none => simp [addEdgeDistanceFast,link,forward,reverse]
  | some value =>
    simp only [addEdgeDistanceFast,link,addEdgeDistance,forward,reverse]
    cases costs source finish <;> rfl

private def updateDistanceRows {n : Nat} (prior : Vector (Vector (Option Nat) n) n)
    (a b : Fin n) (w : Nat) : Vector (Vector (Option Nat) n) n :=
  let costs := fun (x y : Fin n) => prior[x.val][y.val]
  let update := addEdgeDistanceFast costs a b w
  Vector.ofFn fun source =>
    let row := prior[source.val]
    if row[a.val].isNone && row[b.val].isNone then row
    else Vector.ofFn (update source)

private theorem updateDistanceRows_entry {n : Nat} (prior : Vector (Vector (Option Nat) n) n)
    (a b : Fin n) (w : Nat) (source finish : Fin n) :
    (updateDistanceRows prior a b w)[source.val][finish.val] =
      addEdgeDistanceFast (fun (x y : Fin n) => prior[x.val][y.val]) a b w source finish := by
  simp only [updateDistanceRows, Vector.getElem_ofFn]
  split
  · rename_i missed
    have unreachable := (Bool.and_eq_true _ _).mp missed
    exact (row_unreachable_update (fun (x y : Fin n) => prior[x.val][y.val]) a b w source finish
      (Option.isNone_iff_eq_none.mp unreachable.1) (Option.isNone_iff_eq_none.mp unreachable.2)).symm
  · rw [Vector.getElem_ofFn]

private def populatedColumns {n : Nat} (row : Vector (Option Nat) n) : List (Fin n) :=
  (List.finRange n).filter fun column => row[column.val].isSome

private def offerColumns {n : Nat} (columns : List (Fin n)) (row : Vector (Option Nat) n)
    (offer : Fin n → Option Nat) : Vector (Option Nat) n :=
  columns.foldl (fun acc column =>
    acc.set column.val (acc[column.val].or (offer column)) column.isLt) row

private theorem offerColumns_entry {n : Nat} (columns : List (Fin n))
    (row : Vector (Option Nat) n) (offer : Fin n → Option Nat) (finish : Fin n) :
    (offerColumns columns row offer)[finish.val] =
      if finish ∈ columns then row[finish.val].or (offer finish) else row[finish.val] := by
  induction columns generalizing row with
  | nil => simp [offerColumns]
  | cons column remaining previous =>
    simp only [offerColumns, List.foldl_cons]
    change (offerColumns remaining _ offer)[finish.val] = _
    rw [previous, Vector.getElem_set]
    by_cases same : column = finish
    · subst column
      cases row[finish.val] <;> cases offer finish <;> simp
    · have different : column.val ≠ finish.val := fun eq => same (Fin.eq_of_val_eq eq)
      have reversed : finish ≠ column := Ne.symm same
      simp [different, reversed]

private def offerAcross {n : Nat} (sourceCosts : Vector (Option Nat) n)
    (columns : List (Fin n)) (leftCost : Option Nat) (weight : Nat)
    (row : Vector (Option Nat) n) : Vector (Option Nat) n :=
  match leftCost with
  | none => row
  | some before =>
    offerColumns columns row (fun finish => sourceCosts[finish.val].map fun after => before + weight + after)

private theorem offerAcross_entry {n : Nat} (sourceCosts : Vector (Option Nat) n)
    (leftCost : Option Nat) (weight : Nat) (row : Vector (Option Nat) n) (finish : Fin n) :
    (offerAcross sourceCosts (populatedColumns sourceCosts) leftCost weight row)[finish.val] =
      row[finish.val].or (leftCost.bind
        fun before => sourceCosts[finish.val].map fun after => before + weight + after) := by
  cases leftCost with
  | none => simp [offerAcross]
  | some before =>
    rw [offerAcross, offerColumns_entry]
    simp only [populatedColumns, List.mem_filter, List.mem_finRange, true_and]
    cases sourceCosts[finish.val] <;> cases row[finish.val] <;> rfl

private def updatePopulatedColumns {n : Nat} (prior : Vector (Vector (Option Nat) n) n)
    (a b : Fin n) (weight : Nat) : Vector (Vector (Option Nat) n) n :=
  let costs := fun (x y : Fin n) => prior[x.val][y.val]
  match costs a b with
  | some _ => updateDistanceRows prior a b weight
  | none =>
    let left := prior[a.val]
    let right := prior[b.val]
    let leftColumns := populatedColumns left
    let rightColumns := populatedColumns right
    Vector.ofFn fun source =>
      let row := prior[source.val]
      let forward := offerAcross right rightColumns row[a.val] weight row
      offerAcross left leftColumns row[b.val] weight forward

private theorem updatePopulatedColumns_entry {n : Nat} (prior : Vector (Vector (Option Nat) n) n)
    (a b : Fin n) (weight : Nat) (source finish : Fin n) :
    (updatePopulatedColumns prior a b weight)[source.val][finish.val] =
      addEdgeDistanceFast (fun (x y : Fin n) => prior[x.val][y.val]) a b weight source finish := by
  unfold updatePopulatedColumns
  dsimp only
  split
  · exact updateDistanceRows_entry prior a b weight source finish
  · rename_i separated
    rw [Vector.getElem_ofFn, offerAcross_entry, offerAcross_entry, Option.or_assoc]
    simp [addEdgeDistanceFast, separated, throughEdge]

private def distanceTableByInsertion {n : Nat} :
    List (Fin n × Fin n × Nat) → Vector (Vector (Option Nat) n) n
  | [] => Vector.ofFn fun a => Vector.ofFn fun b => if a = b then some 0 else none
  | (a,b,w) :: remaining =>
    let prior := distanceTableByInsertion remaining
    updatePopulatedColumns prior a b w

private theorem distanceTableByInsertion_exact {n : Nat} (arcs : List (Fin n × Fin n × Nat))
    (a b : Fin n) : ExactMinimum (fun w => WeightedWalk (UndirectedWeightedArcs arcs) a w b)
      (distanceTableByInsertion arcs)[a.val][b.val] := by
  induction arcs generalizing a b with
  | nil =>
    simp only [distanceTableByInsertion, Vector.getElem_ofFn]
    constructor
    · intro w found
      split at found
      · rename_i equal
        have zero := Option.some.inj found
        have same : a = b := Fin.eq_of_val_eq (congrArg Fin.val equal)
        subst b w
        exact .nil
      · cases found
    · intro w trace
      cases trace with
      | nil => simp
      | snoc _ edge => simp [UndirectedWeightedArcs] at edge
  | cons head tail prior =>
    obtain ⟨x,y,weight⟩ := head
    rw [UndirectedWeightedArcs.cons]
    simp only [distanceTableByInsertion]
    rw [updatePopulatedColumns_entry]
    rw [addEdgeDistanceFast_eq (edge := UndirectedWeightedArcs tail)
      (fun _ _ _ h => h.elim Or.inr Or.inl) _ prior]
    exact addEdgeDistance_exact _ prior x y weight a b

private def observationDistanceArcs (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat) :
    List (Fin (p+q) × Fin (p+q) × Nat) :=
  let left := fun k => packPhase (leftAt p q hp k)
  let right := fun k => packPhase (rightAt p q hq k)
  let ticks := List.range (p+q-Nat.gcd p q)
  (ticks.map fun k => (left k, right k, cap k)) ++ [(left 0,right 0,0)]

private theorem observationDistanceArcs_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Fin (p+q)) (weight : Nat) :
    UndirectedWeightedArcs (observationDistanceArcs p q hp hq cap) a b weight ↔
      ObservationOnlyEdge p q hp hq cap (unpackPhase a) (unpackPhase b) weight := by
  constructor
  · intro member
    simp only [UndirectedWeightedArcs, observationDistanceArcs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with (forward | first) | (reverse | second)
    · obtain ⟨k, known, equal⟩ := List.mem_map.mp forward
      cases equal
      exact Or.inl ⟨k,List.mem_range.mp known,rfl,Or.inl ⟨unpack_pack_phase _,unpack_pack_phase _⟩⟩
    · cases first
      exact Or.inr (Or.inl ⟨unpack_pack_phase _,unpack_pack_phase _,rfl⟩)
    · obtain ⟨k, known, equal⟩ := List.mem_map.mp reverse
      cases equal
      exact Or.inl ⟨k,List.mem_range.mp known,rfl,Or.inr ⟨unpack_pack_phase _,unpack_pack_phase _⟩⟩
    · cases second
      exact Or.inr (Or.inr ⟨unpack_pack_phase _,unpack_pack_phase _,rfl⟩)
  · rintro (⟨k,known,rfl,⟨forward,reverse⟩ | ⟨reverse,forward⟩⟩ |
        ⟨forward,reverse,rfl⟩ | ⟨reverse,forward,rfl⟩)
    · simp only [UndirectedWeightedArcs, observationDistanceArcs, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.mpr ⟨k,List.mem_range.mpr known,by
        rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]⟩))
    · simp only [UndirectedWeightedArcs, observationDistanceArcs, List.mem_append]
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨k,List.mem_range.mpr known,by
        rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]⟩))
    · simp only [UndirectedWeightedArcs, observationDistanceArcs, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inl (Or.inr (by rw [← forward, ← reverse, pack_unpack_phase, pack_unpack_phase]))
    · simp only [UndirectedWeightedArcs, observationDistanceArcs, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr (Or.inr (by rw [← reverse, ← forward, pack_unpack_phase, pack_unpack_phase]))

private def observationDistanceTable (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat) :
    Vector (Vector (Option Nat) (p+q)) (p+q) :=
  distanceTableByInsertion (observationDistanceArcs p q hp hq cap)

private def observationDistance (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Phase p q) : Option Nat :=
  (observationDistanceTable p q hp hq cap)[(packPhase a).val][(packPhase b).val]

private theorem observationDistance_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q) (cap : Nat → Nat)
    (a b : Phase p q) :
    ExactMinimum (fun w => WeightedWalk (ObservationOnlyEdge p q hp hq cap) a w b)
      (observationDistance p q hp hq cap a b) := by
  let edge := ObservationOnlyEdge p q hp hq cap
  let indexed (x y : Fin (p+q)) (w : Nat) := edge (unpackPhase x) (unpackPhase y) w
  obtain ⟨valid, minimum⟩ := distanceTableByInsertion_exact
    (observationDistanceArcs p q hp hq cap) (packPhase a) (packPhase b)
  simp only [observationDistance, observationDistanceTable]
  constructor
  · intro w found
    have path := (valid w found).mapVertices unpackPhase (target := edge)
      (fun x y cost arc => (observationDistanceArcs_exact p q hp hq cap x y cost).1 arc)
    simpa only [unpack_pack_phase] using path
  · intro w path
    apply minimum w
    apply path.mapVertices packPhase
    intro x y cost arc
    apply (observationDistanceArcs_exact p q hp hq cap _ _ cost).2
    simpa [indexed,unpack_pack_phase] using arc

private theorem observation_walk_reverse_weighted (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (cap : Nat → Nat) {a b : Phase p q} {length : Nat}
    (walk : Walk (ObservedEdge p q hp hq) a length b) :
    ∃ weight, WeightedWalk (ObservationOnlyEdge p q hp hq cap) b weight a := by
  induction walk with
  | nil => exact ⟨0,.nil⟩
  | @snoc n x y _ edge prior =>
    obtain ⟨w, remaining⟩ := prior
    obtain ⟨k, inside, direction⟩ := observedEdge_symm p q hp hq x y edge
    have backward : ObservationOnlyEdge p q hp hq cap y x (cap k) :=
      Or.inl ⟨k,inside,rfl,direction⟩
    have one : WeightedWalk (ObservationOnlyEdge p q hp hq cap) y (cap k) x := by
      simpa only [Nat.zero_add] using WeightedWalk.snoc WeightedWalk.nil backward
    exact ⟨cap k+w,one.append remaining⟩

private theorem scaledObservationWeight_dvd (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) {a b : Phase p q} {w : Nat}
    (path : WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d*observed k)) a w b) :
    d ∣ w := by
  induction path with
  | nil => exact Nat.dvd_zero d
  | snoc _ edge prior =>
    apply Nat.dvd_add prior
    rcases edge with ⟨k,_,rfl,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact Nat.dvd_mul_right d (observed k)
    · exact Nat.dvd_zero d
    · exact Nat.dvd_zero d

/-- Return the observation bound and least excess numerator for a
common mean of the form `1 + excess / d`. -/
def observationRationalThreshold (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (observed : Nat → Nat) (tick : Nat) : Option (Nat × Nat) :=
  let table := observationDistanceTable p q hp hq (fun k => d*observed k)
  let costs := fun a b => table[(packPhase a).val][(packPhase b).val]
  (costs (rightAt p q hq tick) (leftAt p q hp tick)).map fun weight =>
    let bound := weight / d
    (bound, rationalSaturationExcess p q hp hq d costs tick bound)

/-- Compute the exact threshold directly from the observed allowances. -/
theorem observationRationalThreshold_exact (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (d : Nat) (hd : 0 < d) (pDiv : d ∣ p) (qDiv : d ∣ q)
    (observed : Nat → Nat) (tick : Nat) :
    ∃ bound excess, observationRationalThreshold p q hp hq d observed tick = some (bound,excess) ∧
      (∀ extra, let slack := fixedRateSlack d (d+extra)
        let edge := RateLimitedEdge p q hp hq observed slack slack
        excess ≤ extra ↔ WeightedWalk edge (rightAt p q hq tick) bound (leftAt p q hp tick) ∧
          ∀ n, WeightedWalk edge (rightAt p q hq tick) n (leftAt p q hp tick) → bound ≤ n) := by
  let cap := fun k => d*observed k
  let costs := observationDistance p q hp hq cap
  let start := rightAt p q hq tick
  let finish := leftAt p q hp tick
  have spec := observationDistance_exact p q hp hq cap
  obtain ⟨steps, walk⟩ := observedPhase_pair_connected p q hp hq tick
  obtain ⟨cost, observedPath⟩ := observation_walk_reverse_weighted p q hp hq cap walk
  obtain ⟨weight, found, _⟩ := (spec start finish).2 cost observedPath
  have exactPath := (spec start finish).1 _ found
  obtain ⟨bound,rfl⟩ := scaledObservationWeight_dvd p q hp hq d observed exactPath
  let excess := rationalSaturationExcess p q hp hq d costs tick bound
  refine ⟨bound,excess,?_,?_⟩
  · change (costs start finish).map _ = _
    have result : costs start finish = some (d*bound) := found
    rw [result]
    simp only [Option.map_some, Nat.mul_div_cancel_left _ hd, excess]
    rfl
  · intro extra
    exact rationalSaturationExcess_exact p q hp hq d hd pDiv qDiv observed costs spec tick bound extra found

end Omega.Computability.ArchiveTables.ArchivePhaseGraph
