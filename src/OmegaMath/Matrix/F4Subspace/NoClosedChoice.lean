/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Classification

/-!
Omega original.

No other choice of projections turns intersection or sum into an operation on the chosen
projections. Let one projection be chosen for each linear subspace, so that the complement
`1 - X` of a chosen projection is chosen. Then no expression in composition, sums, scalars and a
negation that commutes with changes of basis has, for all chosen `P` and `Q`, the chosen
projection onto the sum as its value, and none has the chosen projection onto the intersection.

If there were such an expression, sending a line to the kernel of its projection would be a
symmetric relation between the twenty-one lines: a line `l` and the lines in the kernel for `l`.
Each kernel contains five lines and no line lies in its own kernel. A symmetric relation has an
even number of pairs outside the diagonal, but twenty-one times five is odd.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-! ## Expressions in two matrices -/

/-- Expressions in two matrices with scalars, sums, products and one further unary operation. -/
inductive Formula : Type where
  | left
  | right
  | scalar (c : F4)
  | add (s t : Formula)
  | mul (s t : Formula)
  | neg (s : Formula)

/-- The value of an expression when the unary operation is `N`. -/
def Formula.eval (N : M3 → M3) (P Q : M3) : Formula → M3 :=
  Formula.rec P Q (fun c => smul c one) (fun _ _ X Y => X.add Y) (fun _ _ X Y => X.mul Y)
    (fun _ X => N X)

/-- The words for the intersection and the sum are expressions in the negation `M3.neg`. -/
theorem exists_formula_words :
    And (Exists (fun f : Formula => ∀ P Q, Eq (f.eval M3.neg P Q) (meet P Q)))
      (Exists (fun f : Formula => ∀ P Q, Eq (f.eval M3.neg P Q) (join P Q))) :=
  let W : Formula := .mul (.mul (.mul (.neg .left) .right) .left) .right
  And.intro
    (Exists.intro (.mul (.mul (.mul .right .left) .right) (.neg W)) (fun _ _ => rfl))
    (Exists.intro (.neg (.mul (.mul (.mul (.neg W) (.neg .left)) (.neg .right)) (.neg .left)))
      (fun _ _ => rfl))

/-- An operation on matrices commutes with every change of basis. -/
def Equivariant (N : M3 → M3) : Prop :=
  ∀ g h X : M3, Eq (g.mul h) one → Eq (h.mul g) one →
    Eq (N ((g.mul X).mul h)) ((g.mul (N X)).mul h)

/-- The negation `M3.neg` commutes with every change of basis. -/
theorem neg_equivariant : Equivariant M3.neg := fun _ _ X gh hg => neg_conj gh hg X

/-- A matrix multiplies the column `v` and the row `r` by the same scalar `c`. -/
def ActsAs (r v : V3) (c : F4) (X : M3) : Prop :=
  And (Eq (X.act v) (V3.smul c v)) (∀ w, Eq (r.pair (X.act w)) (c.mul (r.pair w)))

private theorem smul_right_cancel {c d : F4} {v : V3} (hv : Not (Eq v .zero))
    (h : Eq (V3.smul c v) (V3.smul d v)) : Eq c d :=
  (V3.exists_pair_eq_one hv).elim (fun u hu =>
    have value (c : F4) : Eq (u.pair (V3.smul c v)) c := (V3.pair_smul u c v).trans
      ((congrArg (F4.mul c) ((V3.pair_comm _ _).trans hu)).trans (F4.mul_one c))
    (value c).symm.trans ((congrArg u.pair h).trans (value d)))

/-- An operation that commutes with changes of basis keeps the property that a column and a row
are multiplied by a common scalar. -/
theorem ActsAs.of_equivariant {N : M3 → M3} (hN : Equivariant N) {r v : V3}
    (hr : Not (Eq r .zero)) (hv : Not (Eq v .zero)) {c : F4} {X : M3} (hX : ActsAs r v c X) :
    Exists (fun d => ActsAs r v d (N X)) :=
  -- with a multiple `e r` whose value on `v` is not one, `1 + v (e r)` is invertible
  have good : Exists (fun e : F4 => And (Not (Eq e .zero))
      (Not (Eq (F4.add .one (e.mul (r.pair v))) .zero))) :=
    F4.rec (motive := fun s => Exists (fun e : F4 => And (Not (Eq e .zero))
        (Not (Eq (F4.add .one (e.mul s)) .zero))))
      (Exists.intro .one (And.intro (fun h => F4.zero_ne_one h.symm)
        (fun h => F4.zero_ne_one h.symm)))
      (Exists.intro .two (And.intro (fun h => F4.zero_ne_one
          (congrArg (F4.mul .three) h).symm)
        (fun h => F4.zero_ne_one (congrArg (F4.mul .two) h).symm)))
      (Exists.intro .one (And.intro (fun h => F4.zero_ne_one h.symm)
        (fun h => F4.zero_ne_one (congrArg (F4.mul .two) h).symm)))
      (Exists.intro .one (And.intro (fun h => F4.zero_ne_one h.symm)
        (fun h => F4.zero_ne_one (congrArg (F4.mul .three) h).symm)))
      (r.pair v)
  good.elim (fun e he =>
    let k := F4.add .one (e.mul (r.pair v))
    let t (d : F4) (w : V3) : V3 := w.add (V3.smul (d.mul (r.pair w)) v)
    let G (d : F4) : M3 := one.add (outer (V3.smul d v) r)
    have G_act (d : F4) (w : V3) : Eq ((G d).act w) (t d w) :=
      (add_act _ _ w).trans (Eq.map₂ V3.add (one_act w) ((outer_act _ r w).trans
        ((V3.smul_smul _ _ _).trans (congrArg (fun s => V3.smul s v) (F4.mul_comm _ _)))))
    have pair_t (d : F4) (w : V3) : Eq (r.pair (t d w))
        ((F4.add .one (d.mul (r.pair v))).mul (r.pair w)) :=
      (V3.pair_add _ _ _).trans ((congrArg (F4.add (r.pair w)) ((V3.pair_smul _ _ _).trans
        (F4.eq_of_all₃ (f := fun d x s => (d.mul x).mul s) (g := fun d x s => (d.mul s).mul x)
          rfl d (r.pair w) (r.pair v)))).trans
        (F4.eq_of_all₂ (f := fun x y => x.add (y.mul x)) (g := fun x y => (F4.add .one y).mul x)
          rfl (r.pair w) (d.mul (r.pair v))))
    let d := e.mul k.inv
    have inverse {a b : F4} (h : Eq (a.add (b.mul (F4.add .one (a.mul (r.pair v))))) .zero) :
        Eq ((G b).mul (G a)) one := ext_act (fun w =>
      (mul_act _ _ w).trans ((congrArg (G b).act (G_act a w)).trans ((G_act b _).trans
        (Eq.trans (Eq.trans (V3.add_assoc _ _ _) (congrArg (V3.add w)
          ((V3.add_smul _ _ v).symm.trans ((congrArg (fun s => V3.smul s v)
            ((congrArg (F4.add (a.mul (r.pair w))) ((congrArg (F4.mul b) (pair_t a w)).trans
              (F4.mul_assoc _ _ _).symm)).trans
              ((F4.eq_of_all₃ (f := fun x y z => (x.mul z).add (y.mul z))
                (g := fun x y z => (x.add y).mul z) rfl a _ (r.pair w)).trans
                (congrArg (fun s => F4.mul s (r.pair w)) h)))).trans rfl))))
          ((V3.add_zero w).trans (one_act w).symm)))))
    have kk : Eq (k.inv.mul k) .one := V3.inv_mul he.right
    have he₁ : Eq (e.add (d.mul (F4.add .one (e.mul (r.pair v))))) .zero :=
      (congrArg (F4.add e) ((F4.mul_assoc _ _ _).trans
        ((congrArg (F4.mul e) kk).trans (F4.mul_one e)))).trans (F4.add_self e)
    have he₂ : Eq (d.add (e.mul (F4.add .one (d.mul (r.pair v))))) .zero :=
      -- d = e / k and k = 1 + e s, so 1 + d s = 1 / k
      have table : ∀ e s : F4, Eq ((F4.add .one (e.mul s)).beq .zero |>.or
          (F4.beq ((e.mul (F4.add .one (e.mul s)).inv).add (e.mul (F4.add .one
            ((e.mul (F4.add .one (e.mul s)).inv).mul s)))) .zero)) .true :=
        fun e => (F4.all_eq_true_iff _).mp ((F4.all_eq_true_iff (fun e => F4.all (fun s =>
          (F4.add .one (e.mul s)).beq .zero |>.or
          (F4.beq ((e.mul (F4.add .one (e.mul s)).inv).add (e.mul (F4.add .one
            ((e.mul (F4.add .one (e.mul s)).inv).mul s)))) .zero)))).mp rfl e)
      (or_eq_true (table e (r.pair v))).elim
        (fun h => False.elim (he.right ((F4.beq_eq_true_iff _ _).mp h)))
        (F4.beq_eq_true_iff _ _).mp
    have hg : Eq ((G d).mul (G e)) one := inverse he₁
    have gh : Eq ((G e).mul (G d)) one := inverse he₂
    have commutes : Eq ((G e).mul X) (X.mul (G e)) := ext_act (fun w =>
      (mul_act _ _ w).trans ((G_act e _).trans (Eq.trans
        (congrArg (V3.add (X.act w)) (Eq.trans
          (congrArg (fun s => V3.smul (e.mul s) v) (hX.right w))
          (Eq.trans (congrArg (fun s => V3.smul s v)
            (F4.eq_of_all₃ (f := fun e c x => e.mul (c.mul x)) (g := fun e c x => (e.mul x).mul c)
              rfl e c (r.pair w))) ((V3.smul_smul _ _ v).symm.trans
                (congrArg (V3.smul _) hX.left.symm)))))
        (((congrArg (V3.add (X.act w)) (act_smul X _ v).symm).trans
          (act_add X w _).symm).trans ((congrArg X.act (G_act e w)).symm.trans
            (mul_act X _ w).symm)))))
    let Y := N X
    have fixed : Eq (((G e).mul X).mul (G d)) X := (congrArg (fun Z => mul Z (G d)) commutes).trans
      ((mul_assoc _ _ _).trans ((congrArg X.mul gh).trans (mul_one X)))
    have hY : Eq Y (((G e).mul Y).mul (G d)) :=
      (congrArg N fixed).symm.trans (hN (G e) (G d) X gh hg)
    have commutes' : Eq (Y.mul (G e)) ((G e).mul Y) :=
      (congrArg (fun Z => mul Z (G e)) hY).trans ((mul_assoc _ _ _).trans
        ((congrArg (((G e).mul Y).mul) hg).trans (mul_one _)))
    have key (w : V3) : Eq (V3.smul (r.pair w) (Y.act v)) (V3.smul (r.pair (Y.act w)) v) :=
      have both : Eq ((Y.act w).add (V3.smul (e.mul (r.pair w)) (Y.act v)))
          ((Y.act w).add (V3.smul (e.mul (r.pair (Y.act w))) v)) :=
        ((congrArg (V3.add (Y.act w)) (act_smul Y _ v).symm).trans
          ((act_add Y w _).symm.trans ((congrArg Y.act (G_act e w)).symm.trans
            (mul_act Y _ w).symm))).trans ((congrArg (fun Z => act Z w) commutes').trans
              ((mul_act _ Y w).trans (G_act e _)))
      have cancel : Eq (V3.smul (e.mul (r.pair w)) (Y.act v))
          (V3.smul (e.mul (r.pair (Y.act w))) v) :=
        (V3.add_self_add _ _).symm.trans ((congrArg (V3.add (Y.act w)) both).trans
          (V3.add_self_add _ _))
      have strip (s : F4) (u : V3) :
          Eq (V3.smul e.inv (V3.smul (e.mul s) u)) (V3.smul s u) :=
        (V3.smul_smul _ _ _).trans (congrArg (fun s => V3.smul s u)
          ((F4.mul_assoc _ _ _).symm.trans (congrArg (fun x => F4.mul x s) (V3.inv_mul he.left))))
      (strip _ _).symm.trans ((congrArg (V3.smul e.inv) cancel).trans (strip _ _))
    (V3.exists_pair_eq_one hr).elim (fun w hw =>
      have column : Eq (Y.act v) (V3.smul (r.pair (Y.act w)) v) :=
        (congrArg (fun s => V3.smul s (Y.act v)) hw).symm.trans (key w)
      Exists.intro (r.pair (Y.act w)) (And.intro column (fun u =>
        (smul_right_cancel hv ((V3.smul_smul _ _ v).symm.trans
          ((congrArg (V3.smul (r.pair u)) column).symm.trans (key u)))).symm.trans
          (F4.mul_comm _ _)))))

/-- If both matrices multiply a nonzero column and a nonzero row by the same scalar, then the
value of every expression multiplies this column and this row by a common scalar. -/
theorem ActsAs.eval {N : M3 → M3} (hN : Equivariant N) {r v : V3} (hr : Not (Eq r .zero))
    (hv : Not (Eq v .zero)) {c : F4} {P Q : M3} (hP : ActsAs r v c P) (hQ : ActsAs r v c Q)
    (f : Formula) : Exists (fun d => ActsAs r v d (f.eval N P Q)) :=
  Formula.rec (motive := fun f => Exists (fun d => ActsAs r v d (f.eval N P Q)))
    (Exists.intro c hP) (Exists.intro c hQ)
    (fun d =>
      have value (w : V3) : Eq ((smul d one).act w) (V3.smul d w) :=
        (smul_act d one w).trans (congrArg (V3.smul d) (one_act w))
      Exists.intro d (And.intro (value v)
        (fun w => (congrArg r.pair (value w)).trans (V3.pair_smul _ _ _))))
    (fun _ _ hs ht => hs.elim (fun a ha => ht.elim (fun b hb => Exists.intro (a.add b)
      (And.intro
        ((add_act _ _ v).trans ((Eq.map₂ V3.add ha.left hb.left).trans (V3.add_smul a b v).symm))
        (fun w => (congrArg r.pair (add_act _ _ w)).trans ((V3.pair_add _ _ _).trans
          ((Eq.map₂ F4.add (ha.right w) (hb.right w)).trans
            (F4.eq_of_all₃ (f := fun a b x => (a.mul x).add (b.mul x))
              (g := fun a b x => (a.add b).mul x) rfl a b (r.pair w)))))))))
    (fun _ _ hs ht => hs.elim (fun a ha => ht.elim (fun b hb => Exists.intro (a.mul b)
      (And.intro
        ((mul_act _ _ v).trans ((congrArg _ hb.left).trans ((act_smul _ b v).trans
          ((congrArg (V3.smul b) ha.left).trans ((V3.smul_smul b a v).trans
            (congrArg (fun s => V3.smul s v) (F4.mul_comm b a)))))))
        (fun w => (congrArg r.pair (mul_act _ _ w)).trans ((ha.right _).trans
          ((congrArg (F4.mul a) (hb.right w)).trans (F4.mul_assoc _ _ _).symm)))))))
    (fun _ hs => hs.elim (fun _ ha => ha.of_equivariant hN hr hv)) f

/-! ## A symmetric relation between the lines -/

private def total (L : List Line) (f : Line → F4) : F4 :=
  List.rec F4.zero (fun l _ rest => (f l).add rest) L

private theorem total_congr {f g : Line → F4} (h : ∀ l, Eq (f l) (g l)) (L : List Line) :
    Eq (total L f) (total L g) :=
  List.rec (motive := fun L => Eq (total L f) (total L g)) rfl
    (fun l _ ih => Eq.map₂ F4.add (h l) ih) L

private theorem swap (a b c d : F4) : Eq ((a.add b).add (c.add d)) ((a.add c).add (b.add d)) :=
  (F4.add_assoc _ _ _).trans ((congrArg (F4.add a) ((F4.add_assoc _ _ _).symm.trans
    ((congrArg (fun t => F4.add t d) (F4.add_comm b c)).trans (F4.add_assoc _ _ _)))).trans
      (F4.add_assoc _ _ _).symm)

private theorem total_add (f g : Line → F4) (L : List Line) :
    Eq (total L (fun l => (f l).add (g l))) ((total L f).add (total L g)) :=
  List.rec (motive := fun L => Eq (total L (fun l => (f l).add (g l)))
      ((total L f).add (total L g))) rfl
    (fun _ _ ih => (congrArg (F4.add _) ih).trans (swap _ _ _ _)) L

private theorem total_symm {r : Line → Line → F4} (h : ∀ l m, Eq (r l m) (r m l))
    (L : List Line) : Eq (total L (fun l => total L (r l))) (total L (fun l => r l l)) :=
  List.rec (motive := fun L => Eq (total L (fun l => total L (r l))) (total L (fun l => r l l)))
    rfl (fun a L ih =>
      have rest : Eq (total L (fun l => (r l a).add (total L (r l))))
          ((total L (r a)).add (total L (fun l => r l l))) :=
        (total_add _ _ L).trans (Eq.map₂ F4.add (total_congr (fun l => h l a) L) ih)
      (congrArg (F4.add _) rest).trans ((F4.add_assoc _ _ _).trans
        (congrArg (F4.add (r a a)) ((F4.add_assoc _ _ _).symm.trans
          (congrArg (fun t => F4.add t _) (F4.add_self _)))))) L

private def fours (f : F4 → Line) (rest : List Line) : List Line :=
  .cons (f .zero) (.cons (f .one) (.cons (f .two) (.cons (f .three) rest)))

private def lines : List Line :=
  fours (.first .zero) (fours (.first .one) (fours (.first .two) (fours (.first .three)
    (fours .second (.cons .third .nil)))))

/-- One for the scalar zero and zero for the other scalars. -/
private def vanishes (c : F4) : F4 := F4.rec .one .zero .zero .zero c

private theorem vanishes_congr {c d : F4} (h : Eq c .zero → Eq d .zero)
    (h' : Eq d .zero → Eq c .zero) : Eq (vanishes c) (vanishes d) :=
  (V3.scalar_em c .zero).elim
    (fun e => (congrArg vanishes e).trans (congrArg vanishes (h e)).symm)
    (fun e =>
      have zero {c : F4} : Not (Eq c .zero) → Eq (vanishes c) .zero :=
        F4.rec (motive := fun c => Not (Eq c .zero) → Eq (vanishes c) .zero)
          (fun h => False.elim (h rfl)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) c
      (zero e).trans (zero (fun z => e (h' z))).symm)

/-- Rows cannot be assigned to the lines so that every row has the value one on its own line and
the relation "the row of one line vanishes on the other line" is symmetric. -/
theorem no_symmetric_rows (row : Line → V3)
    (own : ∀ l, Eq ((row l).pair l.direction) .one)
    (symmetric : ∀ l m, Eq ((row l).pair m.direction) .zero →
      Eq ((row m).pair l.direction) .zero) : False :=
  have five {a : V3} (ha : Not (Eq a .zero)) :
      Eq (total lines (fun m => vanishes (a.pair m.direction))) .one :=
    (or_eq_true (of_allVectors (f := fun a => (V3.beq a .zero).or
      (F4.beq (total lines (fun m => vanishes (a.pair m.direction))) .one)) rfl a)).elim
      (fun e => False.elim (ha ((V3.beq_eq_true_iff _ _).mp e))) (F4.beq_eq_true_iff _ _).mp
  have nonzero (l : Line) : Not (Eq (row l) .zero) := fun e =>
    F4.zero_ne_one ((congrArg (fun a => V3.pair a l.direction) e).symm.trans (own l))
  F4.zero_ne_one (((total_congr (fun l => congrArg vanishes (own l)) lines).symm.trans
    (total_symm (r := fun l m => vanishes ((row l).pair m.direction))
      (fun l m => vanishes_congr (symmetric l m) (symmetric m l)) lines).symm).trans
      (total_congr (g := fun _ => .one) (fun l => five (nonzero l)) lines))

/-! ## Choices of projections -/

/-- One projection onto each of the forty-four subspaces, so that the complement `1 - X` of a
chosen projection is a chosen projection. -/
def IsChoice (s : Subspace → M3) : Prop :=
  And (∀ U, And (Eq ((s U).mul (s U)) (s U)) (Subspace.SameImage (s U) U.projection))
    (∀ U, Exists (fun V => Eq (one.add (s U)) (s V)))

namespace IsChoice

variable {s : Subspace → M3}

private theorem eq_of_sameImage (hs : IsChoice s) {U V : Subspace}
    (h : ∀ v, Iff (InImage (s U) v) (InImage (s V) v)) : Eq (s U) (s V) :=
  congrArg s (Subspace.eq_of_sameImage (fun v =>
    ((hs.left U).right v).symm.trans ((h v).trans ((hs.left V).right v))))

/-- The row of the projection chosen for a line. -/
private def row (s : Subspace → M3) (l : Line) : V3 :=
  rowMul (traceRow l.direction) (s (.line l))

private theorem line_image (hs : IsChoice s) (l : Line) (v : V3) :
    Iff (InImage (s (.line l)) v) (Exists (fun c => Eq v (V3.smul c l.direction))) :=
  ((hs.left (.line l)).right v).trans (inImage_outer (traceRow_direction l) v)

private theorem line_act (hs : IsChoice s) (l : Line) (v : V3) :
    Eq ((s (.line l)).act v) (V3.smul ((row s l).pair v) l.direction) :=
  ((line_image hs l _).mp (Exists.intro v rfl)).elim (fun c hc =>
    have value : Eq ((row s l).pair v) c := (rowMul_pair _ _ v).trans
      ((congrArg (traceRow l.direction).pair hc).trans ((V3.pair_smul _ _ _).trans
        ((congrArg (F4.mul c) (traceRow_direction l)).trans (F4.mul_one c))))
    hc.trans (congrArg (fun c => V3.smul c l.direction) value.symm))

private theorem row_direction (hs : IsChoice s) (l : Line) :
    Eq ((row s l).pair l.direction) .one :=
  (rowMul_pair _ _ _).trans ((congrArg (traceRow l.direction).pair
    ((inImage_iff (hs.left (.line l)).left _).mp ((line_image hs l _).mpr
      (Exists.intro .one (V3.one_smul _).symm)))).trans (traceRow_direction l))

private theorem complement_act (hs : IsChoice s) (l : Line) (v : V3) :
    Eq ((one.add (s (.line l))).act v) (v.add (V3.smul ((row s l).pair v) l.direction)) :=
  (add_act _ _ v).trans (Eq.map₂ V3.add (one_act v) (line_act hs l v))

private theorem pair_complement (hs : IsChoice s) (l : Line) (v : V3) :
    Eq ((row s l).pair ((one.add (s (.line l))).act v)) .zero :=
  (congrArg (row s l).pair (complement_act hs l v)).trans ((V3.pair_add _ _ _).trans
    ((congrArg (F4.add _) ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _)
      (row_direction hs l)).trans (F4.mul_one _)))).trans (F4.add_self _)))

private theorem complement_fixes (hs : IsChoice s) (l : Line) {v : V3}
    (h : Eq ((row s l).pair v) .zero) : Eq ((one.add (s (.line l))).act v) v :=
  (complement_act hs l v).trans ((congrArg (fun c => v.add (V3.smul c l.direction)) h).trans
    (V3.add_zero v))

private theorem ne_zero {a v : V3} (h : Eq (a.pair v) .one) : Not (Eq a .zero) := fun e =>
  F4.zero_ne_one ((congrArg (fun a => V3.pair a v) e).symm.trans h)

private theorem apart {a b v : V3} (ha : Eq (a.pair v) .zero)
    (hb : Not (Eq (b.pair v) .zero)) : Not (Proportional a b) := fun h =>
  h.elim (fun c hc => ((F4.mul_eq_zero_iff c (b.pair v)).mp
    ((V3.smul_pair c b v).symm.trans ((congrArg (fun a => V3.pair a v) hc.right).symm.trans
      ha))).elim hc.left hb)

/-- If some expression gives the chosen projection onto every sum, the relation between lines is
symmetric. -/
private theorem symmetric_of_sum (hs : IsChoice s) {N : M3 → M3} (hN : Equivariant N)
    (f : Formula) (closed : ∀ U V, Exists (fun W => And (Eq (f.eval N (s U) (s V)) (s W))
      (ProjectsOntoSum (s U) (s V) (f.eval N (s U) (s V)))))
    (l m : Line) (h : Eq ((row s l).pair m.direction) .zero) :
    Eq ((row s m).pair l.direction) .zero :=
  let a := row s l
  let b := row s m
  have a₀ := ne_zero (row_direction hs l)
  have b₀ := ne_zero (row_direction hs m)
  have one₀ {c : F4} (h : Eq c .one) : Not (Eq c .zero) := fun e =>
    F4.zero_ne_one (e.symm.trans h)
  (exists_common_zero a₀ b₀ (apart h (one₀ (row_direction hs m)))).elim (fun k hk =>
    have k₀ := (hk.right k).mpr (Exists.intro .one (V3.one_smul k).symm)
    let n := lineOf k
    let e := (traceRow n.direction).pair k
    have ek : Eq k (V3.smul e n.direction) := eq_smul_direction k
    have e₀ : Not (Eq e .zero) := fun z => hk.left
      (ek.trans (congrArg (fun c => V3.smul c n.direction) z))
    have an : Eq (a.pair n.direction) .zero :=
      ((F4.mul_eq_zero_iff _ _).mp ((V3.pair_smul a e n.direction).symm.trans
        ((congrArg a.pair ek).symm.trans k₀.left))).elim (fun z => False.elim (e₀ z)) id
    have ck : Eq ((row s n).pair k) e := (congrArg (row s n).pair ek).trans
      ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul e) (row_direction hs n)).trans
        (F4.mul_one e)))
    (exists_common_zero b₀ (ne_zero (row_direction hs n))
        (apart k₀.right (fun z => e₀ (ck.symm.trans z)))).elim (fun u hu =>
      have u₀ := (hu.right u).mpr (Exists.intro .one (V3.one_smul u).symm)
      have acts {n : Line} (an : Eq (a.pair n.direction) .zero)
          (nu : Eq ((row s n).pair u) .zero) : ActsAs a u .zero (s (.line n)) :=
        And.intro ((line_act hs n u).trans (congrArg (fun c => V3.smul c n.direction) nu))
          (fun w => (congrArg a.pair (line_act hs n w)).trans ((V3.pair_smul _ _ _).trans
            ((congrArg (F4.mul _) an).trans (F4.mul_zero _))))
      let J := f.eval N (s (.line m)) (s (.line n))
      (ActsAs.eval hN a₀ hu.left (acts h u₀.left) (acts an u₀.right) f).elim (fun c hc =>
        (closed (.line m) (.line n)).elim (fun _ hW =>
          have inside {n : Line} (an : Eq (a.pair n.direction) .zero) {x : V3}
              (hx : InImage (s (.line n)) x) : Eq (a.pair x) .zero :=
            ((line_image hs n x).mp hx).elim (fun c hc => (congrArg a.pair hc).trans
              ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul c) an).trans (F4.mul_zero c))))
          have below {v : V3} (hv : InImage J v) : Eq (a.pair v) .zero :=
            ((hW.right.right v).mp hv).elim (fun _ hx => hx.elim (fun _ hy =>
              (congrArg a.pair hy.right.right).trans ((V3.pair_add _ _ _).trans
                (Eq.map₂ F4.add (inside h hy.left) (inside an hy.right.left)))))
          have c₀ : Eq c .zero := (F4.mul_one c).symm.trans
            ((congrArg (F4.mul c) (row_direction hs l)).symm.trans
              ((hc.right l.direction).symm.trans (below (Exists.intro _ rfl))))
          have above {v : V3} (hv : Eq (a.pair v) .zero) : InImage J v :=
            let x := V3.smul (b.pair v) m.direction
            let y := v.add x
            have ay : Eq (a.pair y) .zero := (V3.pair_add _ _ _).trans (Eq.map₂ F4.add hv
              ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _) h).trans (F4.mul_zero _))))
            have b_y : Eq (b.pair y) .zero := (V3.pair_add _ _ _).trans
              ((congrArg (F4.add _) ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _)
                (row_direction hs m)).trans (F4.mul_one _)))).trans (F4.add_self _))
            (hW.right.right v).mpr (Exists.intro x (Exists.intro y (And.intro
              ((line_image hs m x).mpr (Exists.intro _ rfl)) (And.intro
                (((hk.right y).mp (And.intro ay b_y)).elim (fun c hc => (line_image hs n y).mpr
                  (Exists.intro (c.mul e) (hc.trans ((congrArg (V3.smul c) ek).trans
                    (V3.smul_smul _ _ _))))))
                ((V3.add_add_self v x).symm.trans (V3.add_comm y x))))))
          (hs.right (.line l)).elim (fun _ hV =>
            have same : Eq J (one.add (s (.line l))) := hW.left.trans ((eq_of_sameImage hs
              (fun v => Iff.intro
                (fun hv => Eq.subst (motive := fun X => InImage X v) hV (Exists.intro v
                  (complement_fixes hs l (below
                    (Eq.subst (motive := fun X => InImage X v) hW.left.symm hv)))))
                (fun hv => Eq.subst (motive := fun X => InImage X v) hW.left (above
                  (((Eq.subst (motive := fun X => InImage X v) hV.symm hv :
                    InImage (one.add (s (.line l))) v)).elim (fun w hw =>
                      (congrArg a.pair hw.symm).trans (pair_complement hs l w))))))).trans
              hV.symm)
            have multiple : Eq u (V3.smul (a.pair u) l.direction) := V3.eq_of_add_eq_zero
              ((complement_act hs l u).symm.trans ((congrArg (fun X => act X u) same).symm.trans
                (hc.left.trans (congrArg (fun c => V3.smul c u) c₀))))
            ((F4.mul_eq_zero_iff _ _).mp ((V3.pair_smul b (a.pair u) l.direction).symm.trans
              ((congrArg b.pair multiple).symm.trans u₀.left))).elim
              (fun z => False.elim (hu.left (multiple.trans
                (congrArg (fun c => V3.smul c l.direction) z)))) id)))))

/-- If some expression gives the chosen projection onto every intersection, the relation between
lines is symmetric. -/
private theorem symmetric_of_meet (hs : IsChoice s) {N : M3 → M3} (hN : Equivariant N)
    (f : Formula) (closed : ∀ U V, Exists (fun W => And (Eq (f.eval N (s U) (s V)) (s W))
      (ProjectsOntoMeet (s U) (s V) (f.eval N (s U) (s V)))))
    (l m : Line) (h : Eq ((row s l).pair m.direction) .zero) :
    Eq ((row s m).pair l.direction) .zero :=
  let a := row s l
  let b := row s m
  let p := l.direction
  let q := m.direction
  have flip {a v : V3} {c : F4} (h : Eq (a.pair v) c) : Eq (v.pair a) c :=
    (V3.pair_comm v a).trans h
  have one₀ {c : F4} (h : Eq c .one) : Not (Eq c .zero) := fun e =>
    F4.zero_ne_one (e.symm.trans h)
  have p₀ : Not (Eq p .zero) := ne_zero (flip (row_direction hs l))
  have q₀ : Not (Eq q .zero) := ne_zero (flip (row_direction hs m))
  (exists_common_zero q₀ p₀ (apart (flip h) (one₀ (flip (row_direction hs l))))).elim
    (fun k hk =>
    have kpq := (hk.right k).mpr (Exists.intro .one (V3.one_smul k).symm)
    have kq : Eq (k.pair q) .zero := flip kpq.left
    have kp : Eq (k.pair p) .zero := flip kpq.right
    (V3.exists_pair_eq_one hk.left).elim (fun t kt =>
      (Subspace.exists_unique_sameImage (NormalForm.plane t k kt)).elim (fun B hB =>
        let Y := s B
        have imageY (v : V3) : Iff (InImage Y v) (Eq (k.pair v) .zero) :=
          ((hs.left B).right v).trans ((hB.left v).symm.trans (inImage_plane kt v))
        have fixY {v : V3} (hv : Eq (k.pair v) .zero) : Eq (Y.act v) v :=
          (inImage_iff (hs.left B).left v).mp ((imageY v).mpr hv)
        let z := t.add (Y.act t)
        have kz : Eq (k.pair z) .one := (V3.pair_add _ _ _).trans
          (Eq.map₂ F4.add kt ((imageY _).mp (Exists.intro t rfl)))
        have actY (v : V3) : Eq (Y.act v) (v.add (V3.smul (k.pair v) z)) :=
          let d := k.pair v
          let w := v.add (V3.smul d t)
          have kw : Eq (k.pair w) .zero := (V3.pair_add _ _ _).trans ((congrArg (F4.add d)
            ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul d) kt).trans (F4.mul_one d)))).trans
              (F4.add_self d))
          have split : Eq v (w.add (V3.smul d t)) := (V3.add_add_self v _).symm
          (congrArg Y.act split).trans ((act_add Y w _).trans ((Eq.map₂ V3.add (fixY kw)
            (act_smul Y d t)).trans ((V3.add_assoc _ _ _).trans
              (congrArg (V3.add v) (V3.smul_add d t _).symm))))
        (exists_common_zero p₀ (ne_zero (flip kz)) (apart (flip kp) (one₀ (flip kz)))).elim
          (fun r hr =>
          have rpz := (hr.right r).mpr (Exists.intro .one (V3.one_smul r).symm)
          have acts {X : M3} {c x : V3} (hX : ∀ v, Eq (X.act v) (v.add (V3.smul (c.pair v) x)))
              (cq : Eq (c.pair q) .zero) (rx : Eq (r.pair x) .zero) : ActsAs r q .one X :=
            And.intro ((hX q).trans ((congrArg (fun c => q.add (V3.smul c x)) cq).trans
              (V3.add_zero q))) (fun w => (congrArg r.pair (hX w)).trans
                ((V3.pair_add _ _ _).trans ((congrArg (F4.add _) ((V3.pair_smul _ _ _).trans
                  ((congrArg (F4.mul _) rx).trans (F4.mul_zero _)))).trans (F4.add_zero _))))
          (hs.right (.line l)).elim (fun A hA =>
            have actX (v : V3) : Eq ((s A).act v) (v.add (V3.smul (a.pair v) p)) :=
              (congrArg (fun X => act X v) hA).symm.trans (complement_act hs l v)
            have imageX (v : V3) : Iff (InImage (s A) v) (Eq (a.pair v) .zero) := Iff.intro
              (fun hv => hv.elim (fun w hw => (congrArg a.pair (hw.symm.trans
                (congrArg (fun X => act X w) hA).symm)).trans (pair_complement hs l w)))
              (fun hv => Exists.intro v ((congrArg (fun X => act X v) hA).symm.trans
                (complement_fixes hs l hv)))
            let J := f.eval N (s A) Y
            (ActsAs.eval hN hr.left q₀ (acts actX h (flip rpz.left))
              (acts actY kq (flip rpz.right)) f).elim (fun c hc =>
              (closed A B).elim (fun _ hW =>
                have Jq : Eq (J.act q) q := (inImage_iff hW.right.left q).mp
                  ((hW.right.right q).mpr (And.intro ((imageX q).mpr h) ((imageY q).mpr kq)))
                have c₁ : Eq c .one := smul_right_cancel q₀ (hc.left.symm.trans
                  (Jq.trans (V3.one_smul q).symm))
                (exists_common_zero hk.left (ne_zero (row_direction hs l))
                    (apart kp (one₀ (row_direction hs l)))).elim (fun g hg =>
                  ((hg.right q).mp (And.intro kq h)).elim (fun d hd =>
                    have d₀ : Not (Eq d .zero) := fun e => q₀
                      (hd.trans (congrArg (fun c => V3.smul c g) e))
                    have back : Eq g (V3.smul d.inv q) := (V3.smul_eq_iff d₀ g q).mp hd.symm
                    have same : Eq J (s (.line m)) := hW.left.trans (eq_of_sameImage hs
                      (fun v => Iff.trans (Iff.intro
                        (fun hv =>
                          have both := (hW.right.right v).mp
                            (Eq.subst (motive := fun X => InImage X v) hW.left.symm hv)
                          ((hg.right v).mp (And.intro ((imageY v).mp both.right)
                            ((imageX v).mp both.left))).elim (fun c hc =>
                              Exists.intro (c.mul d.inv) (hc.trans
                                ((congrArg (V3.smul c) back).trans (V3.smul_smul _ _ _)))))
                        (fun hv => hv.elim (fun c hc =>
                          have kill {x : V3} (xq : Eq (x.pair q) .zero) : Eq (x.pair v) .zero :=
                            (congrArg x.pair hc).trans ((V3.pair_smul _ _ _).trans
                              ((congrArg (F4.mul c) xq).trans (F4.mul_zero c)))
                          Eq.subst (motive := fun X => InImage X v) hW.left
                            ((hW.right.right v).mpr (And.intro ((imageX v).mpr (kill h))
                              ((imageY v).mpr (kill kq)))))))
                        (line_image hs m v).symm))
                    have value (w : V3) : Eq (r.pair w) ((b.pair w).mul (r.pair q)) :=
                      (congrArg (fun c => F4.mul c (r.pair w)) c₁).symm.trans
                        ((hc.right w).symm.trans ((congrArg r.pair
                          ((congrArg (fun X => act X w) same).trans (line_act hs m w))).trans
                          (V3.pair_smul _ _ _)))
                    have rq : Not (Eq (r.pair q) .zero) := fun e =>
                      (V3.exists_pair_eq_one hr.left).elim (fun w hw => F4.zero_ne_one
                        (((value w).trans ((congrArg (F4.mul _) e).trans
                          (F4.mul_zero _))).symm.trans hw))
                    ((F4.mul_eq_zero_iff _ _).mp ((value p).symm.trans (flip rpz.left))).elim
                      id (fun e => False.elim (rq e)))))))))))

/-- No choice of projections closed under complements, and no expression in composition, sums,
scalars and a negation that commutes with changes of basis, give for all chosen `P` and `Q` the
chosen projection onto the sum of their images. -/
theorem sum_not_closed (hs : IsChoice s) {N : M3 → M3} (hN : Equivariant N) (f : Formula) :
    Not (∀ U V, Exists (fun W => And (Eq (f.eval N (s U) (s V)) (s W))
      (ProjectsOntoSum (s U) (s V) (f.eval N (s U) (s V))))) := fun closed =>
  no_symmetric_rows (row s) (row_direction hs) (symmetric_of_sum hs hN f closed)

/-- No choice of projections closed under complements, and no expression in composition, sums,
scalars and a negation that commutes with changes of basis, give for all chosen `P` and `Q` the
chosen projection onto the intersection of their images. -/
theorem meet_not_closed (hs : IsChoice s) {N : M3 → M3} (hN : Equivariant N) (f : Formula) :
    Not (∀ U V, Exists (fun W => And (Eq (f.eval N (s U) (s V)) (s W))
      (ProjectsOntoMeet (s U) (s V) (f.eval N (s U) (s V))))) := fun closed =>
  no_symmetric_rows (row s) (row_direction hs) (symmetric_of_meet hs hN f closed)

end IsChoice

/-- The forty-four chosen projections are such a choice. -/
theorem Subspace.projection_isChoice : IsChoice Subspace.projection :=
  And.intro (fun U => And.intro U.idempotent (fun _ => Iff.rfl))
    (fun U => Exists.intro U.complement ((neg_of_idempotent U.idempotent).symm.trans
      U.neg_projection))

end Omega.F4Subspace
