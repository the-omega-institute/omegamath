module
public import OmegaChecks.InitInventory.Logic

public section
namespace OmegaChecks.InitBoundaries.GrindNormalization
universe u v

/-- Full signatures of the proposition-normalization rules, retaining both sorts of
the dependent quantifiers. -/
structure NormRules : Prop where
  bool_eq_to_prop : type_of% @Lean.Grind.bool_eq_to_prop
  eq_false_eq : type_of% @Lean.Grind.eq_false_eq
  eq_true_eq : type_of% @Lean.Grind.eq_true_eq
  exists_and_left : type_of% @Lean.Grind.exists_and_left.{u}
  exists_and_right : type_of% @Lean.Grind.exists_and_right.{u}
  exists_const : type_of% @Lean.Grind.exists_const.{u}
  exists_or : type_of% @Lean.Grind.exists_or.{u}
  exists_prop : type_of% @Lean.Grind.exists_prop
  false_imp_eq : type_of% @Lean.Grind.false_imp_eq
  flip_bool_eq : type_of% @Lean.Grind.flip_bool_eq
  forall_and : type_of% @Lean.Grind.forall_and.{u}
  forall_forall_or : type_of% @Lean.Grind.forall_forall_or.{u,v}
  forall_imp_eq_or : type_of% @Lean.Grind.forall_imp_eq_or.{u}
  forall_or_forall : type_of% @Lean.Grind.forall_or_forall.{u,v}
  forall_true : type_of% @Lean.Grind.forall_true
  imp_eq : type_of% @Lean.Grind.imp_eq
  imp_self_eq : type_of% @Lean.Grind.imp_self_eq
  imp_true_eq : type_of% @Lean.Grind.imp_true_eq
  ite_false_true : type_of% @Lean.Grind.ite_false_true
  ite_true_false : type_of% @Lean.Grind.ite_true_false
  not_and : type_of% @Lean.Grind.not_and
  not_exists : type_of% @Lean.Grind.not_exists.{u}
  not_false : type_of% @Lean.Grind.not_false
  not_forall : type_of% @Lean.Grind.not_forall.{u}
  not_implies : type_of% @Lean.Grind.not_implies
  not_not : type_of% @Lean.Grind.not_not
  not_or : type_of% @Lean.Grind.not_or
  not_true : type_of% @Lean.Grind.not_true
  or_assoc : type_of% @Lean.Grind.or_assoc
  or_swap12 : type_of% @Lean.Grind.or_swap12
  or_swap13 : type_of% @Lean.Grind.or_swap13
  true_imp_eq : type_of% @Lean.Grind.true_imp_eq

private theorem failedForall (em : type_of% @Classical.em) {α : Sort u}
    {p : α → Prop} (h : ¬∀ a, p a) : ∃ a, ¬p a :=
  (em (∃ a, ¬p a)).elim id fun none =>
    (h fun a => (em (p a)).elim id fun no => (none ⟨a, no⟩).elim).elim

private theorem fromPrinciples (ext : type_of% @propext) (em : type_of% @Classical.em) :
    NormRules.{u,v} where
  bool_eq_to_prop a b := by
    apply ext
    refine ⟨fun h => congrArg (· = true) h, fun h => ?_⟩
    cases a <;> cases b
    · rfl
    · exact h.mpr rfl
    · exact (h.mp rfl).symm
    · rfl
  eq_false_eq p := ext ⟨fun h => h.mp, fun hn => ext ⟨hn, False.elim⟩⟩
  eq_true_eq p := ext ⟨fun h => h.mpr trivial, fun hp => ext ⟨fun _ => trivial, fun _ => hp⟩⟩
  exists_and_left := ext _root_.exists_and_left
  exists_and_right := ext ⟨fun ⟨x, hx, b⟩ => ⟨⟨x, hx⟩, b⟩,
    fun ⟨⟨x, hx⟩, b⟩ => ⟨x, hx, b⟩⟩
  exists_const α := ext (_root_.exists_const α)
  exists_or := ext _root_.exists_or
  exists_prop := ext _root_.exists_prop
  false_imp_eq _ := ext ⟨fun _ => trivial, fun _ => False.elim⟩
  flip_bool_eq _ _ := ext ⟨Eq.symm, Eq.symm⟩
  forall_and := ext _root_.forall_and
  forall_forall_or p _ := ext ⟨fun h a b => (h a).elim (fun all => .inl (all b)) Or.inr,
    fun h a => (em (p a)).elim Or.inr fun np =>
      .inl fun b => (h a b).elim id fun hp => (np hp).elim⟩
  forall_imp_eq_or p _ := ext ⟨fun h =>
    (em (∀ a, p a)).elim (fun all => .inr (h all)) (fun no => .inl (failedForall em no)),
    fun h all => h.elim (fun ⟨a, no⟩ => (no (all a)).elim) id⟩
  forall_or_forall p _ := ext ⟨fun h a b => (h a).elim Or.inl (fun all => .inr (all b)),
    fun h a => (em (p a)).elim Or.inl fun np =>
      .inr fun b => (h a b).elim (fun hp => (np hp).elim) id⟩
  forall_true _ := ext ⟨(· trivial), fun h _ => h⟩
  imp_eq p _ := ext ⟨fun h => (em p).elim (fun hp => .inr (h hp)) Or.inl,
    fun h hp => h.elim (fun no => (no hp).elim) id⟩
  imp_self_eq _ := ext _root_.imp_self
  imp_true_eq _ := ext ⟨fun _ => trivial, fun _ _ => trivial⟩
  ite_false_true := by
    intro p d
    cases d with
    | isTrue hp => exact ext ⟨False.elim, fun np => np hp⟩
    | isFalse np => exact ext ⟨fun _ => np, fun _ => trivial⟩
  ite_true_false := by
    intro p d
    cases d with
    | isTrue hp => exact ext ⟨fun _ => hp, fun _ => trivial⟩
    | isFalse np => exact ext ⟨False.elim, np⟩
  not_and p _ := ext ⟨fun no => (em p).elim (fun hp => .inr (fun hq => no ⟨hp, hq⟩)) Or.inl,
    fun h both => h.elim (· both.1) (· both.2)⟩
  not_exists _ := ext _root_.not_exists
  not_false := ext _root_.not_false_iff
  not_forall _ := ext ⟨failedForall em, fun ⟨a, no⟩ all => no (all a)⟩
  not_implies p _ := ext ⟨fun no => ⟨(em p).elim id fun np => (no fun hp => (np hp).elim).elim,
    fun hq => no fun _ => hq⟩, fun h imp => h.2 (imp h.1)⟩
  not_not p := ext ⟨fun nn => (em p).elim id fun np => (nn np).elim, fun hp np => np hp⟩
  not_or _ _ := ext _root_.not_or
  not_true := ext _root_.not_true
  or_assoc _ _ _ := ext _root_.or_assoc
  or_swap12 _ _ _ := ext ⟨fun h => h.elim (fun a => .inr (.inl a)) (·.elim Or.inl (fun c => .inr (.inr c))),
    fun h => h.elim (fun b => .inr (.inl b)) (·.elim Or.inl (fun c => .inr (.inr c)))⟩
  or_swap13 _ _ _ := ext ⟨fun h => h.elim (fun a => .inr (.inr a)) (·.elim (fun b => .inr (.inl b)) Or.inl),
    fun h => h.elim (fun c => .inr (.inr c)) (·.elim (fun b => .inr (.inl b)) Or.inl)⟩
  true_imp_eq _ := ext ⟨(· trivial), fun h _ => h⟩

/-- Conditional reflection and double-negation normalization already entail both
principles needed by the complete family. -/
theorem principlesOfTwo (conditional : type_of% @Lean.Grind.ite_true_false)
    (doubleNeg : type_of% @Lean.Grind.not_not) : (type_of% @propext) ∧ (type_of% @Classical.em) := by
  have em := GrindOrder.excludedMiddleFromNotNot doubleNeg
  refine ⟨?_, em⟩
  intro p q h
  cases em p with
  | inl hp => exact (@conditional p (.isTrue hp)).symm.trans (@conditional q (.isTrue (h.mp hp)))
  | inr np => exact (@conditional p (.isFalse np)).symm.trans (@conditional q (.isFalse (fun hq => np (h.mpr hq))))

theorem normRulesIff : NormRules.{u,v} ↔ (type_of% @propext) ∧ (type_of% @Classical.em) :=
  ⟨fun rules => principlesOfTwo rules.ite_true_false rules.not_not,
    fun h => fromPrinciples h.1 h.2⟩

end OmegaChecks.InitBoundaries.GrindNormalization
