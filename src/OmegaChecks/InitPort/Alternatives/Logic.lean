module
public import OmegaChecks.InitPort.Alternatives.Logic.Quotient
public import Init.WFComputable
public import Init.Omega.Int
public import Init.Ext
public import Init.SimpLemmas
public import Init.PropLemmas
public import Init.Sym.Lemmas
public import Init.Data.Sum.Lemmas
public import Init.Data.Erased
import all Init.System.Promise
import all Init.ShareCommon

namespace OmegaChecks.InitPort.Alternatives

public theorem Lean.Omega.Int.ofNat_max : type_of% @_root_.Lean.Omega.Int.ofNat_max := by
  intro a b
  cases Nat.decLe a b with
  | isTrue h =>
    exact (congrArg Int.ofNat (ite_eq_left (t := b) (e := a) h)).trans
      (ite_eq_left (h := Int.decLe _ _) (Int.ofNat_le.mpr h)).symm
  | isFalse h =>
    exact (congrArg Int.ofNat (ite_eq_right (t := b) (e := a) h)).trans
      (ite_eq_right (h := Int.decLe _ _) (fun le => h (Int.ofNat_le.mp le))).symm

public theorem Lean.Omega.Int.ofNat_min : type_of% @_root_.Lean.Omega.Int.ofNat_min := by
  intro a b
  cases Nat.decLe a b with
  | isTrue h =>
    exact (congrArg Int.ofNat (ite_eq_left (t := a) (e := b) h)).trans
      (ite_eq_left (h := Int.decLe _ _) (Int.ofNat_le.mpr h)).symm
  | isFalse h =>
    exact (congrArg Int.ofNat (ite_eq_right (t := a) (e := b) h)).trans
      (ite_eq_right (h := Int.decLe _ _) (fun le => h (Int.ofNat_le.mp le))).symm

public theorem Lean.Omega.Prod.of_not_lex : type_of% @_root_.Lean.Omega.Prod.of_not_lex := by
  intro α r dec β s p q denied
  refine ⟨fun h => denied (_root_.Prod.lex_def.mpr (.inl h)), ?_⟩
  cases dec p.1 q.1 with
  | isFalse h => exact Or.inl h
  | isTrue h => exact Or.inr (fun h' => denied (_root_.Prod.lex_def.mpr (.inr ⟨h, h'⟩)))

public theorem Prod.lex_def : type_of% @_root_.Prod.lex_def := by
  intro α β r s p q
  constructor
  · intro h
    cases h with
    | left b d h => exact Or.inl h
    | right a h => exact Or.inr ⟨rfl, h⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    intro h
    cases h with
    | inl h => exact _root_.Prod.Lex.left _ _ h
    | inr h =>
      obtain ⟨e, h⟩ := h
      change a = c at e
      cases e
      exact _root_.Prod.Lex.right _ h


public theorem IO.Option.getOrBlock!._proof_1 :
    type_of% (private_decl% @_root_.IO.Option.getOrBlock!._proof_1) := by
  rintro α ⟨fallback⟩
  exact ⟨fun opt => opt.getD fallback⟩

public theorem ShareCommon.StateFactory.mk._proof_1 :
    type_of% (private_decl% @_root_.ShareCommon.StateFactory.mk._proof_1) := by
  obtain ⟨factory⟩ := _root_.ShareCommon.StateFactoryPointed.property
  exact ⟨fun _ => factory⟩

/-- The argument of a thunk has a unique constructor, so applying it at unit reconstructs the thunk. -/
public theorem Thunk.ext : type_of% @_root_.Thunk.ext := by
  intro α a b h
  exact congrArg (fun x => _root_.Thunk.mk (fun _ => x)) h

public theorem Erased.mk_inj : type_of% @_root_.Erased.mk_inj := by
  intro α a b
  constructor
  · intro h
    have test := congrArg (fun e : _root_.Erased α => e.val b) h
    exact cast test.symm (Eq.refl b)
  · intro h
    exact congrArg _root_.Erased.mk h

public theorem eqRec_heq_iff._simp_1.{u,v} :
    type_of% @_root_.eqRec_heq_iff._simp_1.{u,v} := by
  intro β α a motive b base h c
  cases h
  rfl

public theorem heq_eqRec_iff._simp_1.{u,v} :
    type_of% @_root_.heq_eqRec_iff._simp_1.{u,v} := by
  intro β α a motive b base h c
  cases h
  rfl

public theorem let_congr : type_of% @_root_.let_congr :=
  fun {_ _ a _ _ _} ha hb => ha ▸ hb a

public theorem let_body_congr : type_of% @_root_.let_body_congr :=
  fun {_ _ _ _} a h => h a

public theorem have_congr' : type_of% @_root_.have_congr' :=
  @_root_.OmegaChecks.InitPort.Alternatives.let_congr

public theorem Lean.Sym.cond_cond_congr : type_of% @_root_.Lean.Sym.cond_cond_congr :=
  fun _ a b _ h => congrArg (fun bit => cond bit a b) h

public theorem Lean.Sym.cond_cond_eq_false : type_of% @_root_.Lean.Sym.cond_cond_eq_false :=
  fun _ a b h => congrArg (fun bit => cond bit a b) h

public theorem Lean.Sym.cond_cond_eq_true : type_of% @_root_.Lean.Sym.cond_cond_eq_true :=
  fun _ a b h => congrArg (fun bit => cond bit a b) h

public theorem Lean.Sym.decide_eq_congr : type_of% @_root_.Lean.Sym.decide_eq_congr := by
  rintro p _ rfl inst inst' b h
  cases inst' with
  | isTrue hp => exact (decide_eq_true hp).trans h
  | isFalse hn => exact (decide_eq_false hn).trans h

public theorem Lean.Sym.decide_isFalse : type_of% @_root_.Lean.Sym.decide_isFalse :=
  fun _ {_ hp} => decide_eq_false hp

public theorem Lean.Sym.decide_isTrue : type_of% @_root_.Lean.Sym.decide_isTrue :=
  fun _ {_ hp} => decide_eq_true hp

public theorem Lean.Sym.decide_isTrue_congr : type_of% @_root_.Lean.Sym.decide_isTrue_congr :=
  fun _ _ h {_ hp} => decide_eq_true (h.mpr_prop hp)

public theorem Lean.Sym.decide_isFalse_congr : type_of% @_root_.Lean.Sym.decide_isFalse_congr :=
  fun _ _ h {_ hp} => decide_eq_false (h.mpr_not hp)

public theorem Lean.Sym.decide_prop_eq_true : type_of% @_root_.Lean.Sym.decide_prop_eq_true :=
  fun _ {_} h => decide_eq_true (h.mpr_prop True.intro)

public theorem Lean.Sym.decide_prop_eq_false : type_of% @_root_.Lean.Sym.decide_prop_eq_false :=
  fun _ {_} h => decide_eq_false (fun hp => h.mp hp)

public theorem Lean.Sym.dite_false : type_of% @_root_.Lean.Sym.dite_false :=
  fun {_} _ {_} _ _ {hp} => dite_eq_right hp

public theorem Lean.Sym.dite_true : type_of% @_root_.Lean.Sym.dite_true :=
  fun {_} _ {_} _ _ {hp} => dite_eq_left hp

public theorem Lean.Sym.dite_false_congr : type_of% @_root_.Lean.Sym.dite_false_congr :=
  fun {_} _ {_} _ _ _ h {hp} => dite_eq_right (h.mpr_not hp)

public theorem Lean.Sym.dite_true_congr : type_of% @_root_.Lean.Sym.dite_true_congr :=
  fun {_} _ {_} _ _ _ h {hp} => dite_eq_left (h.mpr_prop hp)

public theorem Lean.Sym.ite_cond_congr : type_of% @_root_.Lean.Sym.ite_cond_congr := by
  rintro α p inst a b _ inst' rfl
  cases inst' with
  | isTrue hp => exact ite_eq_left hp
  | isFalse hn => exact ite_eq_right hn

public theorem Lean.Sym.ite_of_decide_eq_false : type_of% @_root_.Lean.Sym.ite_of_decide_eq_false :=
  fun {_} _ {_} _ _ {hp} => ite_eq_right (of_decide_eq_false hp)

public theorem Lean.Sym.ite_of_decide_eq_true_congr :
    type_of% @_root_.Lean.Sym.ite_of_decide_eq_true_congr :=
  fun {_} _ {_} _ _ _ h {_ ht} => ite_eq_left (h.mpr (of_decide_eq_true ht))

public theorem Lean.Sym.ite_of_decide_eq_false_congr :
    type_of% @_root_.Lean.Sym.ite_of_decide_eq_false_congr :=
  fun {_} _ {_} _ _ _ h {_ ht} => ite_eq_right (fun hc => of_decide_eq_false ht (h.mp hc))

public theorem Sum.elim_eq_iff : type_of% @_root_.Sum.elim_eq_iff := by
  intro α β γ u u' v v'
  constructor
  · intro e
    exact ⟨congrArg (fun f => f ∘ Sum.inl) e, congrArg (fun f => f ∘ Sum.inr) e⟩
  · rintro ⟨rfl, rfl⟩
    rfl

public theorem Decidable.not_or_self (p : Prop) [d : Decidable p] : ¬p ∨ p :=
  match d with
  | .isTrue hp => .inr hp
  | .isFalse hn => .inl hn

public theorem Decidable.not_imp_self {a : Prop} [d : Decidable a] : (¬a → a) ↔ a :=
  ⟨fun f => match d with
    | .isTrue h => h
    | .isFalse h => f h,
   fun h _ => h⟩

public theorem Decidable.imp_or {a b c : Prop} [d : Decidable a] : (a → b ∨ c) ↔ (a → b) ∨ (a → c) := by
  constructor
  · intro f
    cases d with
    | isTrue ha => exact (f ha).elim (fun hb => .inl fun _ => hb) (fun hc => .inr fun _ => hc)
    | isFalse ha => exact .inl fun h => (ha h).elim
  · exact fun h a => h.elim (fun f => .inl (f a)) (fun f => .inr (f a))

public theorem Decidable.imp_or' {b : Prop} {a : Sort u} {c : Prop} [d : Decidable b] : (a → b ∨ c) ↔ (a → b) ∨ (a → c) := by
  constructor
  · intro f
    cases d with
    | isTrue hb => exact .inl fun _ => hb
    | isFalse hb => exact .inr fun ha => (f ha).resolve_left hb
  · exact fun h a => h.elim (fun f => .inl (f a)) (fun f => .inr (f a))

public theorem ite_false_left {p q : Prop} [d : Decidable p] : (if p then False else q) ↔ ¬p ∧ q := by
  cases d with
  | isTrue h => exact ⟨False.elim, fun s => s.1 h⟩
  | isFalse h => exact ⟨fun q => ⟨h, q⟩, And.right⟩

public theorem Bool.dite_false_left_eq_false : type_of% @_root_.Bool.dite_false_left_eq_false := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem Bool.dite_true_left_eq_true : type_of% @_root_.Bool.dite_true_left_eq_true := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem dite_iff_left_iff : type_of% @_root_.dite_iff_left_iff := by
  intro p d x y
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => Iff.rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem dite_true_left : type_of% @_root_.dite_true_left := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => True.intro⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem ite_true_left : type_of% @_root_.ite_true_left := by
  intro p q d
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => True.intro⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem ite_self_left : type_of% @_root_.ite_self_left := by
  intro p q d
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => h⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem left_eq_dite_iff : type_of% @_root_.left_eq_dite_iff := by
  intro α p d x y
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem left_eq_ite_iff : type_of% @_root_.left_eq_ite_iff := by
  intro α p d x y
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem left_iff_dite_iff : type_of% @_root_.left_iff_dite_iff := by
  intro p d x y
  cases d with
  | isTrue h => exact ⟨fun _ hn => (hn h).elim, fun _ => Iff.rfl⟩
  | isFalse hn => exact ⟨fun value _ => value, fun all => all hn⟩

public theorem ite_not_self_left {p : Prop} [d : Decidable p] {q : Prop} : (if p then ¬p else q) ↔ ¬p ∧ q := by
  cases d with
  | isTrue h => exact ⟨fun n => (n h).elim, And.left⟩
  | isFalse h => exact ⟨fun q => ⟨h, q⟩, And.right⟩

public theorem dite_false_left {p : Prop} [d : Decidable p] {x : ¬p → Prop} :
    (if h : p then False else x h) ↔ ∃ h : ¬p, x h := by
  cases d with
  | isTrue h => exact ⟨False.elim, fun ⟨n, _⟩ => n h⟩
  | isFalse n => exact ⟨fun x => ⟨n, x⟩, fun ⟨_, x⟩ => x⟩

public theorem Bool.ite_false_left_eq_true : type_of% @_root_.Bool.ite_false_left_eq_true := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Bool.noConfusion, fun s => (s.1 h).elim⟩
  | isFalse n => exact ⟨fun e => ⟨n, e⟩, And.right⟩

public theorem Bool.ite_true_left_eq_false : type_of% @_root_.Bool.ite_true_left_eq_false := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Bool.noConfusion, fun s => (s.1 h).elim⟩
  | isFalse n => exact ⟨fun e => ⟨n, e⟩, And.right⟩

public theorem Bool.ite_true_right_eq_true : type_of% @_root_.Bool.ite_true_right_eq_true := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Or.inr, fun s => s.resolve_left (fun n => n h)⟩
  | isFalse n => exact ⟨fun _ => .inl n, fun _ => rfl⟩

public theorem Bool.ite_false_right_eq_false : type_of% @_root_.Bool.ite_false_right_eq_false := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Or.inr, fun s => s.resolve_left (fun n => n h)⟩
  | isFalse n => exact ⟨fun _ => .inl n, fun _ => rfl⟩

public theorem Bool.dite_false_left_eq_true : type_of% @_root_.Bool.dite_false_left_eq_true := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Bool.noConfusion, fun ⟨n, _⟩ => (n h).elim⟩
  | isFalse n => exact ⟨fun e => ⟨n, e⟩, fun ⟨_, e⟩ => e⟩

public theorem Bool.dite_true_left_eq_false : type_of% @_root_.Bool.dite_true_left_eq_false := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨Bool.noConfusion, fun ⟨n, _⟩ => (n h).elim⟩
  | isFalse n => exact ⟨fun e => ⟨n, e⟩, fun ⟨_, e⟩ => e⟩

public theorem Bool.dite_false_right_eq_true : type_of% @_root_.Bool.dite_false_right_eq_true := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  | isFalse n => exact ⟨Bool.noConfusion, fun ⟨h, _⟩ => (n h).elim⟩

public theorem Bool.dite_true_right_eq_false : type_of% @_root_.Bool.dite_true_right_eq_false := by
  intro p d x
  cases d with
  | isTrue h => exact ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩
  | isFalse n => exact ⟨Bool.noConfusion, fun ⟨h, _⟩ => (n h).elim⟩

@[expose] public noncomputable def Acc.recC : type_of% @_root_.Acc.recC := @_root_.Acc.rec
public theorem Acc.rec_eq_recC : @_root_.Acc.rec = @Acc.recC := rfl

end OmegaChecks.InitPort.Alternatives
