/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Representatives

/-!
Omega original.

One chosen projection for each of the forty-four linear subspaces of the three-dimensional
space over the field with four elements, and two fixed words in composition and one negation
that compute the intersection and the sum of every two of these subspaces.

The projections are zero, one, the twenty-one trace projections onto lines and their
complements onto planes.

For two chosen projections one application of a word gives a projection onto the right subspace,
the intersection or the sum, but not always the projection chosen for that subspace, so the
words are not operations on the chosen projections and must not be nested without choosing
again; the result concerns linear subspaces only, that is, subspaces through the origin, and the
negation is `1 - X` on projections and `X` on every other matrix, and it commutes with
conjugation by invertible matrices.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-- The forty-four linear subspaces: zero, the whole space, the twenty-one lines, and the
twenty-one planes, each named by the line that its chosen projection omits. -/
inductive Subspace : Type where
  | zero
  | whole
  | line (l : Line)
  | plane (l : Line)

namespace Subspace

/-- A number for each subspace: zero for the zero subspace, one for the whole space, then the
lines, then the planes. -/
def code : Subspace → Nat :=
  let number : Line → Nat := Line.rec (fun y z => Nat.add (Nat.mul 4 y.code) z.code)
    (fun z => Nat.add 16 z.code) 20
  Subspace.rec 0 1 (fun l => Nat.add 2 (number l)) (fun l => Nat.add 23 (number l))

private def fours (f : F4 → Subspace) (rest : List Subspace) : List Subspace :=
  .cons (f .zero) (.cons (f .one) (.cons (f .two) (.cons (f .three) rest)))

private def lines (f : Line → Subspace) (rest : List Subspace) : List Subspace :=
  fours (fun z => f (.first .zero z)) (fours (fun z => f (.first .one z))
    (fours (fun z => f (.first .two z)) (fours (fun z => f (.first .three z))
      (fours (fun z => f (.second z)) (.cons (f .third) rest)))))

private def ofCode (n : Nat) : Subspace :=
  List.rec (motive := fun _ => Nat → Subspace) (fun _ => .zero)
    (fun U _ next => Nat.rec U (fun n _ => next n))
    (.cons .zero (.cons .whole (lines line (lines plane .nil)))) n

private theorem ofCode_code (U : Subspace) : Eq (ofCode U.code) U :=
  have table (f : Line → Subspace)
      (hy : ∀ y z, Eq (ofCode (f (.first y z)).code) (f (.first y z)))
      (hz : ∀ z, Eq (ofCode (f (.second z)).code) (f (.second z)))
      (ht : Eq (ofCode (f .third).code) (f .third)) (l : Line) : Eq (ofCode (f l).code) (f l) :=
    Line.rec (motive := fun l => Eq (ofCode (f l).code) (f l)) hy hz ht l
  Subspace.rec (motive := fun U => Eq (ofCode U.code) U) rfl rfl
    (table line
      (fun y z => F4.rec (motive := fun y =>
          Eq (ofCode (line (.first y z)).code) (.line (.first y z)))
        (F4.rec rfl rfl rfl rfl z) (F4.rec rfl rfl rfl rfl z) (F4.rec rfl rfl rfl rfl z)
        (F4.rec rfl rfl rfl rfl z) y)
      (F4.rec rfl rfl rfl rfl) rfl)
    (table plane
      (fun y z => F4.rec (motive := fun y =>
          Eq (ofCode (plane (.first y z)).code) (.plane (.first y z)))
        (F4.rec rfl rfl rfl rfl z) (F4.rec rfl rfl rfl rfl z) (F4.rec rfl rfl rfl rfl z)
        (F4.rec rfl rfl rfl rfl z) y)
      (F4.rec rfl rfl rfl rfl) rfl) U

private def codesBelow (k : Nat) : Bool :=
  Nat.rec .true (fun n rest => rest.and (Nat.beq (ofCode n).code n)) k

private theorem code_ofCode {n : Nat} (h : Nat.lt n 44) : Eq (ofCode n).code n :=
  have below (k : Nat) (test : Eq (codesBelow k) .true) :
      ∀ n, Nat.lt n k → Eq (ofCode n).code n :=
    Nat.rec (motive := fun k => Eq (codesBelow k) .true →
        ∀ n, Nat.lt n k → Eq (ofCode n).code n)
      (fun _ n hn => False.elim (Nat.not_lt_zero n hn))
      (fun k ih test n hn =>
        have parts := (BinaryCochain.and_eq_true_iff _ _).mp test
        Or.elim (Nat.lt_or_ge n k) (ih parts.left n) (fun ge =>
          have same : Eq n k := Nat.le_antisymm (Nat.le_of_succ_le_succ hn) ge
          Eq.subst (motive := fun t => Eq (ofCode t).code t) same.symm
            (Nat.eq_of_beq_eq_true parts.right))) k test
  below 44 rfl n h

/-- Two subspaces have the same number exactly when they are equal. -/
theorem code_eq_iff (U V : Subspace) : Iff (Eq U.code V.code) (Eq U V) :=
  Iff.intro (fun h => (ofCode_code U).symm.trans ((congrArg ofCode h).trans (ofCode_code V)))
    (congrArg code)

/-- The numbers of the subspaces are exactly the numbers below `44`. -/
theorem exists_code_iff (n : Nat) : Iff (Exists fun U : Subspace => Eq U.code n) (Nat.lt n 44) :=
  have small (d : F4) : Nat.le d.code 3 :=
    F4.rec (motive := fun d => Nat.le d.code 3) (Nat.zero_le 3) (Nat.le_add_right 1 2)
      (Nat.le_add_right 2 1) (Nat.le_refl 3) d
  have numbers (k : Nat) (l : Line) : Nat.le (Nat.add k (Line.rec
      (fun y z => Nat.add (Nat.mul 4 y.code) z.code) (fun z => Nat.add 16 z.code) 20 l))
        (Nat.add k 20) :=
    Nat.add_le_add_left (Line.rec (motive := fun l => Nat.le (Line.rec
      (fun y z => Nat.add (Nat.mul 4 y.code) z.code) (fun z => Nat.add 16 z.code) 20 l) 20)
      (fun y z => Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 4 (small y)) (small z))
        (Nat.le_add_right 15 5))
      (fun z => Nat.le_trans (Nat.add_le_add_left (small z) 16) (Nat.le_add_right 19 1))
      (Nat.le_refl 20) l) k
  Iff.intro
    (Exists.rec (fun U h => Eq.subst (motive := fun t => Nat.lt t 44) h
      (Subspace.rec (motive := fun U => Nat.lt U.code 44) (Nat.le_add_right 1 43)
        (Nat.le_add_right 2 42)
        (fun l => Nat.le_trans (Nat.succ_le_succ (numbers 2 l)) (Nat.le_add_right 23 21))
        (fun l => Nat.succ_le_succ (numbers 23 l)) U)))
    (fun h => Exists.intro (ofCode n) (code_ofCode h))

/-- The projection chosen for a subspace. -/
def projection : Subspace → M3 :=
  Subspace.rec M3.zero M3.one (fun l => outer l.direction (traceRow l.direction))
    (fun l => F4Subspace.plane l.direction (traceRow l.direction))

/-- The subspace whose chosen projection is the negation of the given one. -/
def complement : Subspace → Subspace := Subspace.rec .whole .zero .plane .line

/-- Every chosen projection is in normal form. -/
theorem normalForm (U : Subspace) : NormalForm U.projection :=
  Subspace.rec .zero .one (fun l => .point _ _ (traceRow_direction l))
    (fun l => .plane _ _ (traceRow_direction l)) U

/-- Every chosen projection is a projection. -/
theorem idempotent (U : Subspace) : Eq (U.projection.mul U.projection) U.projection :=
  U.normalForm.idempotent

/-- The negation of a chosen projection is a chosen projection. -/
theorem neg_projection (U : Subspace) : Eq U.projection.neg U.complement.projection :=
  Subspace.rec (motive := fun U => Eq U.projection.neg U.complement.projection)
    rfl rfl (fun l => neg_outer (traceRow_direction l)) (fun l => neg_plane (traceRow_direction l))
    U

/-- The product of a column and a row is not the identity matrix. -/
theorem outer_ne_one (p a : V3) : Not (Eq (outer p a) .one) := fun h =>
  have xx : Eq (p.x.mul a.x) .one := congrArg (fun X => X.row₁.x) h
  have xy : Eq (p.x.mul a.y) .zero := congrArg (fun X => X.row₁.y) h
  have yy : Eq (p.y.mul a.y) .one := congrArg (fun X => X.row₂.y) h
  Or.elim ((F4.mul_eq_zero_iff _ _).mp xy)
    (fun e => F4.zero_ne_one ((congrArg (fun t => F4.mul t a.x) e).symm.trans xx))
    (fun e => F4.zero_ne_one ((F4.mul_zero p.y).symm.trans
      ((congrArg (F4.mul p.y) e).symm.trans yy)))

/-- The complement of the product of a column and a row is not zero. -/
theorem plane_ne_zero (k a : V3) : Not (Eq (F4Subspace.plane k a) .zero) := fun h =>
  outer_ne_one k a ((add_self_add one (outer k a)).symm.trans
    ((congrArg (add one) h).trans (add_zero one)))

/-- If a column and a row with value one have the same product as another column and row, then
the two columns are proportional and the two rows are proportional. -/
theorem proportional_of_outer_eq {p a q b : V3} (ha : Eq (a.pair p) .one)
    (h : Eq (outer p a) (outer q b)) :
    And (Proportional p q) (Proportional a b) :=
  have value (v : V3) : Eq (V3.smul (a.pair v) p) (V3.smul (b.pair v) q) :=
    (outer_act p a v).symm.trans ((congrArg (fun X => act X v) h).trans (outer_act q b v))
  have column : Eq p (V3.smul (b.pair p) q) :=
    (congrArg (fun t => V3.smul t p) ha).symm.trans (value p)
  have row : Eq a (V3.smul (a.pair q) b) := V3.ext_pair (fun v =>
    (((V3.pair_smul a _ p).trans ((congrArg (F4.mul _) ha).trans (F4.mul_one _))).symm.trans
      ((congrArg a.pair (value v)).trans (V3.pair_smul _ _ _))).trans
      ((F4.mul_comm _ _).trans (V3.smul_pair _ _ _).symm))
  have product : Eq ((b.pair p).mul (a.pair q)) .one :=
    ((congrArg a.pair column).trans (V3.pair_smul _ _ _)).symm.trans ha
  And.intro
    (Exists.intro (b.pair p) (And.intro (fun e => F4.zero_ne_one
      ((congrArg (fun t => F4.mul t (a.pair q)) e).symm.trans product)) column))
    (Exists.intro (a.pair q) (And.intro (fun e => F4.zero_ne_one ((F4.mul_zero _).symm.trans
      ((congrArg (F4.mul (b.pair p)) e).symm.trans product))) row))

/-- The trace of a chosen projection onto a line is one. -/
theorem trace_line (l : Line) : Eq (line l).projection.trace .one :=
  (trace_outer _ _).trans (traceRow_direction l)

/-- The trace of a chosen projection onto a plane is zero. -/
theorem trace_plane (l : Line) : Eq (plane l).projection.trace .zero :=
  (trace_add _ _).trans (congrArg (F4.add .one) (trace_line l))

private theorem absurd_scalar {p : Prop} (h : Eq F4.zero F4.one) : p :=
  False.elim (F4.zero_ne_one h)

private theorem name (U : Subspace) : ∀ p a, Eq (a.pair p) .one →
    Eq U.projection (outer p a) → Exists (fun l => Eq U (.line l)) :=
  Subspace.rec (motive := fun U => ∀ p a, Eq (a.pair p) .one →
      Eq U.projection (outer p a) → Exists (fun l => Eq U (.line l)))
    (fun p a h e => absurd_scalar ((congrArg trace e).trans ((trace_outer p a).trans h)))
    (fun p a _ e => False.elim (outer_ne_one p a e.symm))
    (fun l _ _ _ _ => Exists.intro l rfl)
    (fun l p a h e => absurd_scalar
      ((trace_plane l).symm.trans ((congrArg trace e).trans ((trace_outer p a).trans h)))) U

private theorem outer_eq_of_trace {U V : Subspace} {p a q b : V3} (ha : Eq (a.pair p) .one)
    (hb : Eq (b.pair q) .one) (hU : Eq U.projection (outer p a))
    (hV : Eq V.projection (outer q b)) (e : Eq ((a.pair q).mul (b.pair p)) .one) :
    Not (Not (Eq (outer p a) (outer q b))) := fun no =>
  (name U p a ha hU).elim (fun l hl => (name V q b hb hV).elim (fun m hm =>
    have hU' : Eq (line l).projection (outer p a) :=
      Eq.subst (motive := fun W => Eq (projection W) (outer p a)) hl hU
    have hV' : Eq (line m).projection (outer q b) :=
      Eq.subst (motive := fun W => Eq (projection W) (outer q b)) hm hV
    have trace_eq := (trace_outer_mul_outer l.direction (traceRow l.direction)
      m.direction (traceRow m.direction)).symm.trans
        ((congrArg trace (Eq.map₂ M3.mul hU' hV')).trans (trace_outer_mul_outer p a q b))
    trace_ne_one (fun lm => no (hU'.symm.trans
      ((congrArg (fun l => (line l).projection) lm).trans hV'))) (trace_eq.trans e)))

/-- The trace condition for lines holds for every two chosen projections. -/
theorem goodJoin (U V : Subspace) : GoodJoin U.projection V.projection :=
  fun _ _ _ _ ha hb hU hV apart e => outer_eq_of_trace ha hb hU hV e
    (fun same => apart (proportional_of_outer_eq ha same).left)

/-- The trace condition for planes holds for every two chosen projections. -/
theorem goodMeet (U V : Subspace) : GoodMeet U.projection V.projection :=
  have omitted {U : Subspace} {k a : V3} (ha : Eq (a.pair k) .one)
      (h : Eq U.projection (F4Subspace.plane k a)) : Eq U.complement.projection (outer k a) :=
    (neg_projection U).symm.trans ((congrArg M3.neg h).trans (neg_plane ha))
  fun _ _ _ _ ha hb hU hV apart e =>
    outer_eq_of_trace ha hb (omitted ha hU) (omitted hb hV) e
      (fun same => apart (proportional_of_outer_eq ha same).right)

/-- For every two of the forty-four subspaces, the word `Q P Q N(N(P) Q P Q)` in their chosen
projections is a projection onto the intersection. -/
theorem meet_projects (U V : Subspace) :
    ProjectsOntoMeet U.projection V.projection (meet U.projection V.projection) :=
  F4Subspace.meet_projects U.normalForm V.normalForm (goodMeet U V)

/-- For every two of the forty-four subspaces, the word `N(N(W) N(P) N(Q) N(P))` with
`W = N(P) Q P Q` in their chosen projections is a projection onto the sum. -/
theorem join_projects (U V : Subspace) :
    ProjectsOntoSum U.projection V.projection (join U.projection V.projection) :=
  F4Subspace.join_projects U.normalForm V.normalForm (goodJoin U V)

/-- Two matrices have the same image. -/
def SameImage (X Y : M3) : Prop := ∀ v, Iff (InImage X v) (InImage Y v)

private theorem fixes {U V : Subspace} (h : SameImage U.projection V.projection) :
    Eq (U.projection.mul V.projection) V.projection :=
  ext_act (fun v => (mul_act _ _ v).trans
    ((inImage_iff U.idempotent _).mp ((h _).mpr (Exists.intro v rfl))))

private theorem trace_same {U V : Subspace} (h : SameImage U.projection V.projection) :
    Eq U.projection.trace V.projection.trace :=
  (congrArg trace (fixes (fun v => (h v).symm))).symm.trans
    ((trace_mul_comm _ _).trans (congrArg trace (fixes h)))

private theorem not_zero_plane {l : Line} (h : SameImage M3.zero (plane l).projection) : False :=
  plane_ne_zero _ _ (fixes (U := .zero) (V := .plane l) h).symm

private theorem not_whole_line {l : Line} (h : SameImage M3.one (line l).projection) : False :=
  outer_ne_one _ _ ((mul_one _).symm.trans
    (fixes (U := .line l) (V := .whole) (fun v => (h v).symm)))

/-- Chosen projections with the same image belong to the same subspace. -/
theorem eq_of_sameImage {U V : Subspace} (h : SameImage U.projection V.projection) : Eq U V :=
  have flip {X Y : M3} (h : SameImage X Y) : SameImage Y X := fun v => (h v).symm
  have direction_ne (l : Line) {c : F4} (h : Eq (traceRow l.direction |>.pair l.direction) c) :
      Not (Eq c .zero) := fun e => F4.zero_ne_one
        (e.symm.trans (h.symm.trans (traceRow_direction l)))
  Subspace.rec (motive := fun U => SameImage U.projection V.projection → Eq U V)
    (Subspace.rec (motive := fun V => SameImage M3.zero V.projection → Eq .zero V)
      (fun _ => rfl)
      (fun h => absurd_scalar (trace_same (U := .zero) (V := .whole) h))
      (fun l h => absurd_scalar ((trace_same (U := .zero) (V := .line l) h).trans (trace_line l)))
      (fun _ h => False.elim (not_zero_plane h)) V)
    (Subspace.rec (motive := fun V => SameImage M3.one V.projection → Eq .whole V)
      (fun h => absurd_scalar (trace_same (U := .whole) (V := .zero) h).symm)
      (fun _ => rfl)
      (fun _ h => False.elim (not_whole_line h))
      (fun l h => absurd_scalar
        ((trace_same (U := .whole) (V := .plane l) h).trans (trace_plane l)).symm) V)
    (fun l => Subspace.rec (motive := fun V => SameImage (line l).projection V.projection →
        Eq (.line l) V)
      (fun h => absurd_scalar
        ((trace_line l).symm.trans (trace_same (U := .line l) (V := .zero) h)).symm)
      (fun h => False.elim (not_whole_line (flip h)))
      (fun m h =>
        ((inImage_outer (traceRow_direction m) _).mp ((h l.direction).mp
          ((inImage_outer (traceRow_direction l) _).mpr
            (Exists.intro .one (V3.one_smul _).symm)))).elim (fun c hc =>
          have hc₀ : Not (Eq c .zero) := fun e => direction_ne l
            (congrArg (V3.pair (traceRow l.direction)) (hc.trans
              (congrArg (fun t => V3.smul t m.direction) e))) (V3.pair_zero _)
          congrArg Subspace.line ((lineOf_smul l (fun e => F4.zero_ne_one e.symm)).symm.trans
            ((congrArg lineOf hc).trans (lineOf_smul m hc₀)))))
      (fun m h => absurd_scalar ((trace_line l).symm.trans
        ((trace_same (U := .line l) (V := .plane m) h).trans (trace_plane m))).symm) V)
    (fun l => Subspace.rec (motive := fun V => SameImage (plane l).projection V.projection →
        Eq (.plane l) V)
      (fun h => False.elim (not_zero_plane (flip h)))
      (fun h => absurd_scalar
        ((trace_plane l).symm.trans (trace_same (U := .plane l) (V := .whole) h)))
      (fun m h => absurd_scalar ((trace_plane l).symm.trans
        ((trace_same (U := .plane l) (V := .line m) h).trans (trace_line m))))
      (fun m h =>
        let a := traceRow l.direction
        let b := traceRow m.direction
        have row : Eq a (V3.smul (a.pair m.direction) b) := V3.ext_pair (fun v =>
          have hv : Eq (a.pair ((plane m).projection.act v)) .zero :=
            (inImage_plane (traceRow_direction l) _).mp ((h _).mpr (Exists.intro v rfl))
          have sum := (V3.pair_add a v _).symm.trans
            ((congrArg a.pair (plane_act m.direction b v)).symm.trans hv)
          ((F4.add_add_self _ _).symm.trans ((congrArg (fun t => F4.add t _) sum).trans
            ((V3.pair_smul a _ _).trans ((F4.mul_comm _ _).trans (V3.smul_pair _ _ _).symm)))))
        have hc : Not (Eq (a.pair m.direction) .zero) := fun e => direction_ne l
          (congrArg (fun r => V3.pair r l.direction) (row.trans
            (congrArg (fun t => V3.smul t b) e))) rfl
        congrArg Subspace.plane ((lineOfRow_smul l (fun e => F4.zero_ne_one e.symm)).symm.trans
          ((congrArg lineOfRow row).trans (lineOfRow_smul m hc)))) V)
    U h

private theorem scalar_ne {c : F4} {u w : V3} (h : Eq (u.pair w) .one)
    (e : Eq c .zero → Eq (u.pair w) .zero) : Not (Eq c .zero) := fun z =>
  F4.zero_ne_one ((e z).symm.trans h)

/-- The image of every matrix in normal form is the image of exactly one chosen projection. -/
theorem exists_unique_sameImage {P : M3} (h : NormalForm P) :
    Exists (fun U : Subspace => And (SameImage P U.projection)
      (∀ V : Subspace, SameImage P V.projection → Eq V U)) :=
  have cases : Exists (fun U : Subspace => SameImage P U.projection) :=
    NormalForm.rec (motive := fun P _ => Exists (fun U : Subspace => SameImage P U.projection))
      (Exists.intro .zero (fun _ => Iff.rfl)) (Exists.intro .whole (fun _ => Iff.rfl))
      (fun p a h =>
        let l := lineOf p
        let c := (traceRow l.direction).pair p
        have hp : Eq p (V3.smul c l.direction) := eq_smul_direction p
        have hc : Not (Eq c .zero) := scalar_ne h (fun e =>
          (congrArg a.pair (hp.trans (congrArg (fun t => V3.smul t l.direction) e))).trans
            (V3.pair_zero a))
        have back := (V3.smul_eq_iff hc l.direction p).mp hp.symm
        Exists.intro (.line l) (fun v => (inImage_outer h v).trans (Iff.trans (Iff.intro
          (fun hv => hv.elim (fun d hd => Exists.intro (d.mul c)
            (hd.trans ((congrArg (V3.smul d) hp).trans (V3.smul_smul _ _ _)))))
          (fun hv => hv.elim (fun d hd => Exists.intro (d.mul c.inv)
            (hd.trans ((congrArg (V3.smul d) back).trans (V3.smul_smul _ _ _))))))
          (inImage_outer (traceRow_direction l) v).symm)))
      (fun k a h =>
        let l := lineOfRow a
        let c := a.pair l.direction
        have ha : Eq a (V3.smul c (traceRow l.direction)) := eq_smul_traceRow a
        have hc : Not (Eq c .zero) := scalar_ne h (fun e =>
          congrArg (fun r => V3.pair r k) (ha.trans
            (congrArg (fun t => V3.smul t (traceRow l.direction)) e)))
        have value (v : V3) : Eq (a.pair v) (c.mul ((traceRow l.direction).pair v)) :=
          (congrArg (fun r => V3.pair r v) ha).trans (V3.smul_pair _ _ _)
        Exists.intro (.plane l) (fun v => (inImage_plane h v).trans (Iff.trans (Iff.intro
          (fun hv => Or.elim ((F4.mul_eq_zero_iff _ _).mp ((value v).symm.trans hv))
            (fun e => False.elim (hc e)) id)
          (fun hv => (value v).trans ((congrArg (F4.mul c) hv).trans (F4.mul_zero c))))
          (inImage_plane (traceRow_direction l) v).symm))) h
  cases.elim (fun U hU => Exists.intro U (And.intro hU
    (fun _ hV => eq_of_sameImage (fun v => (hV v).symm.trans (hU v)))))

/-- The entry zero or one of a diagonal matrix. -/
def bit (b : Bool) : F4 := Bool.rec .zero .one b

/-- The eight diagonal matrices with entries zero and one are chosen projections. -/
theorem exists_projection_eq_diagonal (a b c : Bool) :
    Exists (fun U : Subspace => Eq U.projection (diagonal (bit a) (bit b) (bit c))) :=
  Bool.rec (motive := fun a => Exists (fun U : Subspace =>
      Eq U.projection (diagonal (bit a) (bit b) (bit c))))
    (Bool.rec (motive := fun b => Exists (fun U : Subspace =>
        Eq U.projection (diagonal .zero (bit b) (bit c))))
      (Bool.rec (motive := fun c => Exists (fun U : Subspace =>
          Eq U.projection (diagonal .zero .zero (bit c))))
        (Exists.intro .zero rfl) (Exists.intro (.line .third) rfl) c)
      (Bool.rec (motive := fun c => Exists (fun U : Subspace =>
          Eq U.projection (diagonal .zero .one (bit c))))
        (Exists.intro (.line (.second .zero)) rfl)
        (Exists.intro (.plane (.first .zero .zero)) rfl) c) b)
    (Bool.rec (motive := fun b => Exists (fun U : Subspace =>
        Eq U.projection (diagonal .one (bit b) (bit c))))
      (Bool.rec (motive := fun c => Exists (fun U : Subspace =>
          Eq U.projection (diagonal .one .zero (bit c))))
        (Exists.intro (.line (.first .zero .zero)) rfl)
        (Exists.intro (.plane (.second .zero)) rfl) c)
      (Bool.rec (motive := fun c => Exists (fun U : Subspace =>
          Eq U.projection (diagonal .one .one (bit c))))
        (Exists.intro (.plane .third) rfl) (Exists.intro .whole rfl) c) b) a

/-- The word for the intersection of two of the eight diagonal projections is their product,
and the word for the sum is `1 - (1 - P) (1 - Q)`. -/
theorem words_diagonal (a b c a' b' c' : Bool) :
    let P := diagonal (bit a) (bit b) (bit c)
    let Q := diagonal (bit a') (bit b') (bit c')
    And (Eq (meet P Q) (P.mul Q))
      (Eq (join P Q) (one.add ((one.add P).mul (one.add Q)))) :=
  have square (a b c : Bool) : Eq ((diagonal (bit a) (bit b) (bit c)).mul
      (diagonal (bit a) (bit b) (bit c))) (diagonal (bit a) (bit b) (bit c)) :=
    (exists_projection_eq_diagonal a b c).elim (fun U h =>
      Eq.subst (motive := fun X => Eq (M3.mul X X) X) h U.idempotent)
  words_of_commute (square a b c) (square a' b' c') ((diagonal_mul _ _ _ _ _ _).trans
    ((Eq.map₂ (fun s t => diagonal s.fst s.snd t)
      (Eq.map₂ Prod.mk (F4.mul_comm _ _) (F4.mul_comm _ _)) (F4.mul_comm _ _)).trans
      (diagonal_mul _ _ _ _ _ _).symm))

end Subspace
end Omega.F4Subspace
