module
import all Init.Data.Vector.Basic
import Init.Data.Vector.Lemmas
import Init.Data.Vector.DecidableEq
import Init.Data.Array.Attach

/-! Reconstruct nested vectors from their arrays and the size of each member. -/

namespace OmegaChecks.InitPort.Alternatives

private theorem allMapped {xs : Array α} {f : α → β} {p : β → Prop}
    (h : ∀ x ∈ xs, p (f x)) : ∀ y ∈ xs.map f, p y := by
  intro y mem
  obtain ⟨x, hx, rfl⟩ := _root_.Array.mem_map.mp mem
  exact h x hx

private theorem reconstruct (xs : Array α) (f : α → β)
    (pack : {y // y ∈ xs.map f} → α)
    (roundTrip : ∀ x (h : x ∈ xs), pack ⟨f x, _root_.Array.mem_map_of_mem h⟩ = x) :
    (xs.map f).attach.map pack = xs := by
  apply _root_.Array.ext
  · rw [_root_.Array.size_map, _root_.Array.size_attach, _root_.Array.size_map]
  · intro i hl hr
    rw [_root_.Array.getElem_map]
    apply Eq.trans (congrArg pack (Subtype.ext ?_))
    · exact roundTrip xs[i] (_root_.Array.getElem_mem hr)
    · rw [_root_.Array.getElem_attach]
      exact _root_.Array.getElem_map f _

private theorem rebox {xs : Array (Vector α n)}
    (width : ∀ row ∈ xs.map Vector.toArray, row.size = n) :
    (xs.map Vector.toArray).attach.map (fun ⟨row, h⟩ => Vector.mk row (width row h)) = xs := by
  apply reconstruct
  intro x _
  rfl

public theorem Vector.vector₂_induction : type_of% @_root_.Vector.vector₂_induction := by
  intro α n m P of xss
  obtain ⟨rows, size⟩ := xss
  have width := allMapped (xs := rows) (f := _root_.Vector.toArray)
    (p := fun xs => xs.size = n) (fun v _ => v.size_toArray)
  have given := of _ (_root_.Array.size_map.trans size) width
  refine Eq.mp (congrArg P (_root_.Vector.toArray_inj.mp ?_)) given
  exact rebox width

public theorem Vector.vector₃_induction : type_of% @_root_.Vector.vector₃_induction := by
  intro α n m k P of xss
  obtain ⟨planes, size⟩ := xss
  let unpack (p : _root_.Vector (_root_.Vector α n) m) := p.toArray.map _root_.Vector.toArray
  have height := allMapped (xs := planes) (f := unpack) (p := fun xs => xs.size = m)
    (fun p _ => _root_.Array.size_map.trans p.size_toArray)
  have width := allMapped (xs := planes) (f := unpack)
    (p := fun plane => ∀ row ∈ plane, row.size = n)
    (fun p _ => allMapped (xs := p.toArray) (f := _root_.Vector.toArray)
      (p := fun row => row.size = n) (fun row _ => row.size_toArray))
  have given := of _ (_root_.Array.size_map.trans size) height width
  refine Eq.mp (congrArg P (_root_.Vector.toArray_inj.mp ?_)) given
  apply reconstruct
  intro plane mem
  apply _root_.Vector.toArray_inj.mp
  exact rebox (width _ (_root_.Array.mem_map_of_mem (f := unpack) mem))

public theorem Vector.flatten_append : type_of% @_root_.Vector.flatten_append := by
  intro α n m₁ m₂ xs ys
  apply _root_.Vector.toArray_inj.mp
  change (((xs.toArray ++ ys.toArray).map _root_.Vector.toArray).flatten) = _
  rw [_root_.Array.map_append, _root_.Array.flatten_append]
  rfl

public theorem Vector.append_flatten : type_of% @_root_.Vector.append_flatten := by
  intro α n m₁ m₂ xs ys
  apply _root_.Vector.toArray_inj.mp
  exact (congrArg _root_.Vector.toArray (_root_.Vector.flatten_append (xss₁ := xs) (xss₂ := ys))).symm

public theorem Vector.flatten_push : type_of% @_root_.Vector.flatten_push := by
  intro α n m xs row
  apply _root_.Vector.toArray_inj.mp
  change ((xs.toArray.push row).map _root_.Vector.toArray).flatten = _
  rw [_root_.Array.map_push, _root_.Array.flatten_push]
  rfl

public theorem Vector.map_flatten : type_of% @_root_.Vector.map_flatten := by
  intro α β n m f xs
  apply _root_.Vector.toArray_inj.mp
  change ((xs.toArray.map _root_.Vector.toArray).flatten).map f =
    ((xs.toArray.map (_root_.Vector.map f)).map _root_.Vector.toArray).flatten
  rw [_root_.Array.map_flatten, _root_.Array.map_map, _root_.Array.map_map]
  rfl

public theorem Vector.flatMap_assoc : type_of% @_root_.Vector.flatMap_assoc := by
  intro α n β m γ k xs f g
  apply _root_.Vector.toArray_inj.mp
  apply _root_.Array.flatMap_assoc

public theorem Vector.flatMap_id' : type_of% @_root_.Vector.flatMap_id' := by
  intro α m n xs
  apply _root_.Vector.toArray_inj.mp
  apply _root_.Array.flatMap_def

private theorem rowSizes (xs : _root_.Vector (_root_.Vector α n) m) :
    (xs.toArray.map _root_.Vector.toArray).map _root_.Array.size = _root_.Array.replicate m n := by
  rw [_root_.Array.map_map]
  apply (_root_.Array.map_congr_left (g := fun _ => n) (fun row _ => row.size_toArray)).trans
  exact _root_.Array.map_const'.trans (congrArg (fun k => _root_.Array.replicate k n) xs.size_toArray)

public theorem Vector.eq_iff_flatten_eq : type_of% @_root_.Vector.eq_iff_flatten_eq := by
  intro α n m xs ys
  constructor
  · exact congrArg _root_.Vector.flatten
  · intro eq
    apply _root_.Vector.toArray_inj.mp
    apply (_root_.Array.map_inj_right (fun (x y : _root_.Vector α n) => _root_.Vector.toArray_inj.mp)).mp
    exact _root_.Array.eq_iff_flatten_eq.mpr
      ⟨congrArg _root_.Vector.toArray eq, (rowSizes xs).trans (rowSizes ys).symm⟩

public theorem Vector.flatten_flatten : type_of% @_root_.Vector.flatten_flatten := by
  intro α n m k xs
  apply _root_.Vector.toArray_inj.mp
  change (((xs.toArray.map _root_.Vector.toArray).flatten).map _root_.Vector.toArray).flatten =
    ((xs.toArray.map _root_.Vector.flatten).map _root_.Vector.toArray).flatten
  rw [_root_.Array.map_flatten, _root_.Array.flatten_flatten, _root_.Array.map_map,
    _root_.Array.map_map, _root_.Array.map_map]
  rfl

public theorem Vector.reverse_flatten : type_of% @_root_.Vector.reverse_flatten := by
  intro α m n xs
  apply _root_.Vector.toArray_inj.mp
  change (xs.toArray.map _root_.Vector.toArray).flatten.reverse =
    ((xs.toArray.map _root_.Vector.reverse).reverse.map _root_.Vector.toArray).flatten
  rw [_root_.Array.reverse_flatten, _root_.Array.map_reverse, _root_.Array.map_map, _root_.Array.map_map]
  rfl

public theorem Vector.flatten_reverse : type_of% @_root_.Vector.flatten_reverse := by
  intro α m n xs
  apply _root_.Vector.toArray_inj.mp
  change (xs.toArray.reverse.map _root_.Vector.toArray).flatten =
    ((xs.toArray.map _root_.Vector.reverse).map _root_.Vector.toArray).flatten.reverse
  rw [_root_.Array.map_reverse, _root_.Array.flatten_reverse, _root_.Array.map_map, _root_.Array.map_map]
  rfl

private theorem findSomeCongr (xs : List α) {f g : α → Option β} (h : ∀ a, f a = g a) :
    xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [_root_.List.findSome?_cons, _root_.List.findSome?_cons, h a]
    cases g a
    · exact ih
    · rfl

public theorem Array.back?_flatMap : type_of% @_root_.Array.back?_flatMap := by
  intro α β xs f
  rw [_root_.List.back?_toArray (xs.flatMap f).toList, _root_.Array.toList_flatMap,
    _root_.List.getLast?_flatMap, ← _root_.Array.findSome?_toList, _root_.Array.toList_reverse]
  exact findSomeCongr _ (fun a => (_root_.List.back?_toArray (f a).toList).symm)

public theorem Array.back?_flatten : type_of% @_root_.Array.back?_flatten := by
  intros
  rw [← _root_.Array.flatMap_id]
  exact _root_.Array.back?_flatMap

public theorem Vector.back?_flatMap : type_of% @_root_.Vector.back?_flatMap := by
  intros
  exact _root_.Array.back?_flatMap

public theorem Vector.back?_flatten : type_of% @_root_.Vector.back?_flatten := by
  intros
  rw [← _root_.Vector.flatMap_id]
  exact _root_.Vector.back?_flatMap

private theorem lastRow {xss : Array (Array α)} {ys : Array α} {y : α}
    (eq : xss.flatten = ys.push y) :
    ∃ (as : Array (Array α)) (bs : Array α) (cs : Array (Array α)),
      xss = as.push (bs.push y) ++ cs ∧ (∀ row ∈ cs, row = #[]) ∧ ys = as.flatten ++ bs := by
  let P (rows : Array (Array α)) := rows.flatten = ys.push y →
    ∃ (as : Array (Array α)) (bs : Array α) (cs : Array (Array α)),
      rows = as.push (bs.push y) ++ cs ∧ (∀ row ∈ cs, row = #[]) ∧ ys = as.flatten ++ bs
  have empty : P #[] := fun bad => (_root_.Array.push_ne_empty bad.symm).elim
  have step (rows : Array (Array α)) (row : Array α) (ih : P rows) : P (rows.push row) := by
    intro eq
    rw [_root_.Array.flatten_push] at eq
    rcases _root_.Array.append_eq_push_iff.mp eq with ⟨rfl, prev⟩ | ⟨bs, rfl, prev⟩
    · obtain ⟨as, bs, cs, rfl, noElems, lastEq⟩ := ih prev
      refine ⟨as, bs, cs.push #[], _root_.Array.push_append, ?_, lastEq⟩
      intro v hv
      exact (_root_.Array.mem_push.mp hv).elim (noElems v) id
    · exact ⟨rows, bs, #[], _root_.Array.append_empty.symm, _root_.Array.forall_mem_empty _, prev⟩
  have folded := _root_.Array.foldl_induction (as := xss) (f := _root_.Array.push)
    (fun _ rows => P rows) empty (fun i rows h => step rows xss[i] h)
  have allRows : xss.foldl _root_.Array.push #[] = xss :=
    (_root_.Array.foldl_push_eq_append (f := id) rfl).trans
      (_root_.Array.empty_append.trans (_root_.Array.map_id xss))
  exact (allRows ▸ folded : P xss) eq

public theorem Array.flatten_eq_push_iff : type_of% @_root_.Array.flatten_eq_push_iff := by
  intro α xss ys y
  constructor
  · exact lastRow
  · rintro ⟨as, bs, cs, rfl, emptyRows, rfl⟩
    rw [_root_.Array.flatten_append, _root_.Array.flatten_push,
      _root_.Array.flatten_eq_empty_iff.mpr emptyRows, _root_.Array.append_empty, _root_.Array.append_push]

public theorem Array.push_eq_flatten_iff : type_of% @_root_.Array.push_eq_flatten_iff := by
  intros
  exact Eq.comm.trans _root_.Array.flatten_eq_push_iff

public theorem List.getElem_append_left : type_of% @_root_.List.getElem_append_left := by
  intro α i as bs hi h
  induction as generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (h := Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ hi)

public theorem List.getElem_append_right : type_of% @_root_.List.getElem_append_right := by
  intro α as bs i le hi
  induction as generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ i =>
      exact (ih (hi := Nat.lt_of_succ_lt_succ hi) (Nat.le_of_succ_le_succ le)).trans
        (getElem_congr_idx (Nat.succ_sub_succ i xs.length).symm)

private theorem foldedData (f : α → Array β) (xs : List α) (acc : Array β) :
    (xs.foldl (fun ys x => ys ++ f x) acc).toList = acc.toList ++ xs.flatMap (fun x => (f x).toList) := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons x xs ih =>
    exact (ih (acc ++ f x)).trans
      ((congrArg (· ++ xs.flatMap (fun x => (f x).toList)) _root_.Array.toList_append).trans
        (List.append_assoc ..))

private theorem rowLength (f : α → Vector β w) (xs : List α) :
    (xs.flatMap (fun x => (f x).toList)).length = xs.length * w := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons a as ih =>
    change ((f a).toList ++ as.flatMap _).length = as.length.succ * w
    have width : (f a).toList.length = w := (f a).size_toArray
    exact List.length_append.trans ((congrArg (· + _) width).trans
      ((congrArg (w + ·) ih).trans ((Nat.add_comm ..).trans (Nat.succ_mul ..).symm)))

private theorem dataAt (f : α → Vector β w) (xs : List α) (i : Nat)
    (hi : i < xs.length * w) :
    (xs.flatMap (fun x => (f x).toList))[i]'((rowLength f xs).symm ▸ hi) =
      getElem (f (getElem xs (i / w) ((Nat.div_lt_iff_lt_mul (Nat.pos_of_lt_mul_left hi)).2 hi)))
        (i % w) (Nat.mod_lt _ (Nat.pos_of_lt_mul_left hi)) := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ ((Nat.zero_mul w) ▸ hi))
  | cons a as ih =>
    have width : (f a).toList.length = w := (f a).size_toArray
    have row := (Nat.div_lt_iff_lt_mul (Nat.pos_of_lt_mul_left hi)).2 hi
    by_cases small : i < w
    · have inner : i < (f a).toList.length := width.symm ▸ small
      exact (_root_.List.getElem_append_left inner).trans (by
        apply getElem_congr _ (Nat.mod_eq_of_lt small).symm
        apply congrArg (fun x => (f x).toList)
        exact (getElem_congr_idx (c := a :: as) (w := row) (Nat.div_eq_of_lt small)).symm)
    · have le := Nat.le_of_not_gt small
      have drop : i - w < as.length * w := by
        apply Nat.sub_lt_left_of_lt_add le
        exact ((Nat.succ_mul as.length w).trans (Nat.add_comm ..)) ▸ hi
      have quot : i / w = (i - w) / w + 1 :=
        (congrArg (· / w) (Nat.sub_add_cancel le).symm).trans (Nat.add_div_right _ (Nat.pos_of_lt_mul_left hi))
      have rem := Nat.mod_eq_sub_mod le
      have front : (f a).toList.length ≤ i := width.symm ▸ le
      refine (_root_.List.getElem_append_right front).trans ?_
      refine (getElem_congr_idx (congrArg (i - ·) width)).trans ?_
      refine (ih (i - w) drop).trans (getElem_congr (congrArg f ?_) rem.symm _)
      exact (getElem_congr_idx (c := a :: as) (w := row) quot).symm


private theorem flatMapData (f : α → Vector β w) (xs : Vector α n) :
    (xs.flatMap f).toList = xs.toList.flatMap (fun x => (f x).toList) := by
  change (xs.toArray.foldl (fun ys a => ys ++ (f a).toArray) #[]).toList = _
  exact (congrArg _root_.Array.toList (_root_.Array.foldl_toList ..).symm).trans
    (foldedData (fun a => (f a).toArray) xs.toList #[])

private theorem flattenData (xs : Vector (Vector α w) n) :
    xs.flatten.toList = xs.toList.flatMap (fun x => x.toList) := by
  change ((xs.toArray.map _root_.Vector.toArray).foldl (· ++ ·) #[]).toList = _
  rw [← _root_.Array.foldl_toList, _root_.Array.toList_map, List.foldl_map]
  exact foldedData (fun a => a.toArray) xs.toList #[]

public theorem Vector.getElem_flatMap : type_of% @_root_.Vector.getElem_flatMap := by
  intro α n β m xs f i hi
  rcases xs with ⟨⟨as⟩, rfl⟩
  exact (getElem_congr_coll (flatMapData f (Vector.mk ⟨as⟩ rfl))).trans (dataAt f as i hi)

public theorem Vector.getElem_flatten : type_of% @_root_.Vector.getElem_flatten := by
  intro β m n xs i hi
  rcases xs with ⟨⟨as⟩, rfl⟩
  exact (getElem_congr_coll (flattenData (Vector.mk ⟨as⟩ rfl))).trans (dataAt id as i hi)

public theorem Vector.getElem?_flatten : type_of% @_root_.Vector.getElem?_flatten := by
  intro β m n xs i
  change (if h : i < n * m then some (getElem xs.flatten i h) else none) = _
  split <;> rename_i h
  · exact congrArg some (_root_.Vector.getElem_flatten h)
  · rfl

public theorem Vector.getElem?_flatMap : type_of% @_root_.Vector.getElem?_flatMap := by
  intro α n β m xs f i
  change (if h : i < n * m then some (getElem (xs.flatMap f) i h) else none) = _
  split <;> rename_i h
  · exact congrArg some (_root_.Vector.getElem_flatMap h)
  · rfl

private theorem relatedPrefix {α : Type u} (xs ys : Array α) (sz : xs.size = ys.size)
    (r : α → α → Bool) (i : Nat) (hi : i ≤ xs.size) :
    _root_.Array.isEqvAux xs ys sz r i hi = true ↔ ∀ j (hj : j < i),
      r (xs[j]'(Nat.lt_of_lt_of_le hj hi)) (ys[j]'(sz ▸ Nat.lt_of_lt_of_le hj hi)) = true := by
  induction i with
  | zero => exact ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj), fun _ => rfl⟩
  | succ i ih =>
    change (_ && _root_.Array.isEqvAux xs ys sz r i _) = true ↔ _
    refine Bool.and_eq_true_iff.trans ⟨?_, ?_⟩
    · rintro ⟨last, prev⟩ j hj
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
      | inl e => cases e; exact last
      | inr smaller => exact (ih _).mp prev j smaller
    · intro all
      exact ⟨all i (Nat.lt_succ_self i), (ih _).mpr (fun j hj => all j (Nat.lt_succ_of_lt hj))⟩

public theorem Array.isEqv_iff_rel : type_of% @_root_.Array.isEqv_iff_rel := by
  intro α xs ys r
  unfold _root_.Array.isEqv
  split
  next same =>
    exact (relatedPrefix xs ys same r xs.size (Nat.le_refl _)).trans
      ⟨fun all => ⟨same, all⟩, fun ⟨_, all⟩ => all⟩
  next different => exact ⟨(fun h => nomatch h), fun ⟨same, _⟩ => (different same).elim⟩

public theorem Vector.isEqv_iff_rel : type_of% @_root_.Vector.isEqv_iff_rel := by
  intro α n xs ys r
  obtain ⟨xs, rfl⟩ := xs
  obtain ⟨ys, sz⟩ := ys
  exact relatedPrefix xs ys sz.symm r xs.size (Nat.le_refl _)

public theorem Vector.isEqv_eq_decide : type_of% @_root_.Vector.isEqv_eq_decide := by
  intro α n xs ys r
  exact Bool.eq_iff_iff.mpr (_root_.Vector.isEqv_iff_rel.trans ⟨decide_eq_true, of_decide_eq_true⟩)

public theorem Vector.mk_isEqv_mk : type_of% @_root_.Vector.mk_isEqv_mk := by
  intro α n r xs ys hx hy
  cases hx
  symm
  exact dite_eq_left hy.symm

public theorem Vector.isEqv_toArray : type_of% @_root_.Vector.isEqv_toArray := by
  intro α n r beq xs ys
  obtain ⟨xs, rfl⟩ := xs
  obtain ⟨ys, sz⟩ := ys
  exact dite_eq_left sz.symm

public theorem Vector.toArray_beq_toArray : type_of% @_root_.Vector.toArray_beq_toArray := by
  intro α n beq xs ys
  obtain ⟨xs, rfl⟩ := xs
  obtain ⟨ys, sz⟩ := ys
  exact dite_eq_left sz.symm

private theorem vectorsEqual {α : Type u} {n : Nat} (xs ys : Vector α n)
    (elements : ∀ i (h : i < n), xs[i] = ys[i]) : xs = ys := by
  obtain ⟨xs, rfl⟩ := xs
  obtain ⟨ys, sz⟩ := ys
  exact _root_.Vector.toArray_inj.mp (_root_.Array.ext sz.symm fun i hi _ => elements i hi)

public theorem Vector.eq_of_isEqv : type_of% @_root_.Vector.eq_of_isEqv := by
  intro α n eq xs ys h
  exact vectorsEqual xs ys fun i hi => of_decide_eq_true (_root_.Vector.isEqv_iff_rel.mp h i hi)

public theorem Vector.isEqv_self_beq : type_of% @_root_.Vector.isEqv_self_beq := by
  intro α n beq refl xs
  exact _root_.Vector.isEqv_iff_rel.mpr (fun _ _ => refl.rfl)

public theorem Vector.isEqv_self : type_of% @_root_.Vector.isEqv_self := by
  intro α n eq xs
  exact _root_.Vector.isEqv_iff_rel.mpr (fun _ _ => decide_eq_true rfl)

public theorem Vector.instLawfulBEq : type_of% @_root_.Vector.instLawfulBEq := by
  intro α n beq lawful
  exact {
    rfl := fun {xs} => @_root_.Vector.isEqv_self_beq α n beq (@LawfulBEq.toReflBEq α beq lawful) xs
    eq_of_beq := fun {xs ys} h => vectorsEqual xs ys (fun i hi =>
      lawful.eq_of_beq (_root_.Vector.isEqv_iff_rel.mp h i hi)) }

end OmegaChecks.InitPort.Alternatives
