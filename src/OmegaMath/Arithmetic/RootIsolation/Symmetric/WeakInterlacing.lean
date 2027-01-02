/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Pairwise
public import OmegaMath.Algebra.Semiring.Polynomial.RootCounting
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Ring
public import OmegaMath.Arithmetic.RootIsolation.Symmetric.Interlacing

/-!
Omega original.

Two increasing lists of real numbers `z 0, ..., z n` and `x 0, ..., x (n - 1)` interlace weakly when
`z 0 ≤ x 0 ≤ z 1 ≤ x 1 ≤ ... ≤ x (n - 1) ≤ z n`. This is the case if for every ratio `ρ` the number
of members below `ρ` in the first list is the one in the second list or larger by one.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Counts)
open FiniteRatio (Le Lt)
open RatioInterval (point)
open RatioInterval.Sequence (RealNumber IsDyadic Precedes Nested Ordered Overlap const)
open RatioInterval.Sequence.RealNumber (ofRatio ring ringLaws Equal)

/-! ### Real numbers below a ratio -/

/-- The real number `x` is smaller than the ratio `ρ`. -/
def Below (ρ : FiniteRatio) (x : RealNumber) : Prop := Precedes x.val (const ρ)

/-- The real number `x` is at most `y`: the intervals of `y` never lie to the left of those of
`x`. -/
def AtMost (x y : RealNumber) : Prop := Not (Precedes y.val x.val)

/-- The real number `x` is at most `y` exactly when at every index the lower end of the interval of
`x` is at most the upper end of the interval of `y`. -/
theorem atMost_iff (x y : RealNumber) :
    Iff (AtMost x y) (∀ k, Le (x.val k).lower (y.val k).upper) :=
  Iff.intro
    (fun h k => (FiniteRatio.lt_or_le (y.val k).upper (x.val k).lower).elim
      (fun l => absurd (Exists.intro k l) h) id)
    (fun h p => p.elim (fun k l => FiniteRatio.lt_iff_not_le.mp l (h k)))

/-- Of two real roots of nonzero rational polynomials, one is at most the other exactly when they
are equal or the first is smaller. -/
theorem IsRoot.atMost_iff {p q : List FiniteRatio} (hp : Not (CoeffList.Same ratios p List.nil))
    (hq : Not (CoeffList.Same ratios q List.nil)) {x y : RealNumber} (hx : IsRoot p x.val)
    (hy : IsRoot q y.val) : Iff (AtMost x y) (Or (Equal x y) (Precedes x.val y.val)) :=
  Iff.intro
    (fun h => (IsRoot.trichotomy (FieldPolynomial.mul_ne_zero fieldTest rationalFieldLaws hp hq)
      (isRoot_mul_iff.mpr (Or.inl hx)) (isRoot_mul_iff.mpr (Or.inr hy))).imp id
        (fun r => r.elim id (fun g => absurd g h)))
    (fun h => (RatioPolynomial.atMost_iff x y).mpr (fun k => h.elim
      (fun e => (e k).left)
      (fun g => (FiniteRatio.lt_or_le (y.val k).upper (x.val k).lower).elim
        (fun l => absurd (Exists.intro k l) (g.asymm x.property.ordered x.property.nested
          y.property.ordered y.property.nested)) id)))

/-- Whether a real number is smaller than a ratio depends only on the real number. -/
theorem below_congr (ρ : FiniteRatio) {x y : RealNumber} (e : Equal x y) (h : Below ρ x) :
    Below ρ y :=
  h.congr x.property.nested y.property (ofRatio ρ).property.nested (ofRatio ρ).property e
    (ringLaws.refl (ofRatio ρ))

/-- Between two different real numbers there is a ratio. -/
theorem exists_ratio_between {x y : RealNumber} (h : Precedes x.val y.val) :
    Exists fun ρ => And (Below ρ x) (Precedes (const ρ) y.val) :=
  h.elim (fun k hk =>
    let a := (x.val k).upper
    let b := (y.val k).lower
    let d := (b.sub a).half
    let l := rationalRingLaws
    have hd : Lt FiniteRatio.zero d := FiniteRatio.half_pos (FiniteRatio.sub_pos_iff.mpr hk)
    have sum : FiniteRatio.Equivalent ((a.add d).add d) b :=
      l.trans (l.add_assoc a d d) (l.trans
        (l.add_congr (l.refl a) (FiniteRatio.half_add_half (b.sub a)))
        (Polynomial.prove rationalRing l (.cons a (.cons b (.nil rationalRing)))
          (Polynomial.e0.add (Polynomial.e1.sub Polynomial.e0)) Polynomial.e1 rfl))
    ⟨a.add d, ⟨k, FiniteRatio.lt_add_of_pos hd a⟩,
      ⟨k, FiniteRatio.lt_congr (l.refl _) sum (FiniteRatio.lt_add_of_pos hd (a.add d))⟩⟩)

/-! ### Counting with strict interlacing -/

/-- Let the lists `Z` and `X` alternate strictly, beginning and ending with a member of `Z`. If a
property passes from each number to all smaller ones, then the number of members of `Z` with this
property is the one for `X` or larger by one. -/
theorem Interlaces.counts {T : (Nat → RatioInterval) → Prop}
    (down : ∀ {z x}, IsDyadic z → IsDyadic x → Precedes z x → T x → T z)
    (X : List (Nat → RatioInterval)) : ∀ Z : List (Nat → RatioInterval),
      (∀ x, List.Mem x X → IsDyadic x) → (∀ z, List.Mem z Z → IsDyadic z) → Interlaces Z X →
        ∀ i j, Counts T Z i → Counts T X j → And (Nat.le j i) (And (Nat.le i j.succ)
          (∀ y, IsDyadic y → Not (T y) → PrecedesHead y Z → Eq i Nat.zero)) :=
  let Goal := fun (Z X : List (Nat → RatioInterval)) =>
    ∀ i j, Counts T Z i → Counts T X j → And (Nat.le j i) (And (Nat.le i j.succ)
      (∀ y, IsDyadic y → Not (T y) → PrecedesHead y Z → Eq i Nat.zero))
  List.rec (motive := fun X => ∀ Z : List (Nat → RatioInterval),
      (∀ x, List.Mem x X → IsDyadic x) → (∀ z, List.Mem z Z → IsDyadic z) → Interlaces Z X →
        Goal Z X)
    (fun Z _ dZ h i j ci cj =>
      have hj : Eq j Nat.zero := cj.eq_zero
      have upper : Nat.le i Nat.zero.succ := Eq.subst (motive := Nat.le i) h
        (Counts.le_length (K := Z) (L := List.nil) (fun _ m => False.elim (List.not_mem_nil m))
          (Eq.subst (motive := fun L => Counts T L i) (List.append_nil Z).symm ci))
      ⟨Eq.subst (motive := fun j => Nat.le j i) hj.symm (Nat.zero_le i),
        Nat.le_trans upper (Nat.succ_le_succ (Nat.zero_le j)),
        fun y hy none => List.casesOn (motive := fun Z => (∀ z, List.Mem z Z → IsDyadic z) →
            Eq Z.length Nat.zero.succ → Counts T Z i → PrecedesHead y Z → Eq i Nat.zero) Z
          (fun _ _ _ f => False.elim f)
          (fun z Z dZ l c p => c.cons_cases.elim
            (fun t => False.elim (none (down hy (dZ z (List.Mem.head Z)) p t.left)))
            (fun f => List.casesOn (motive := fun Z => Eq (List.cons z Z).length Nat.zero.succ →
                Counts T Z i → Eq i Nat.zero) Z (fun _ c => c.eq_zero)
              (fun _ _ l => False.elim (Nat.succ_ne_zero _ (Nat.succ.inj l))) l f.right))
          dZ h ci⟩)
    (fun x X ih Z => List.casesOn (motive := fun Z =>
        (∀ x', List.Mem x' (List.cons x X) → IsDyadic x') → (∀ z, List.Mem z Z → IsDyadic z) →
          Interlaces Z (List.cons x X) → Goal Z (List.cons x X)) Z
      (fun _ _ f => False.elim f)
      (fun z Z dX dZ h i j ci cj =>
        have hx := dX x (List.Mem.head X)
        have hz := dZ z (List.Mem.head Z)
        have rest := ih Z (fun y m => dX y (List.Mem.tail x m))
          (fun y m => dZ y (List.Mem.tail z m)) h.right.right
        ci.cons_cases.elim
          (fun tz => tz.right.elim (fun i' hi => Eq.subst (motive := fun i =>
              And (Nat.le j i) (And (Nat.le i j.succ) (∀ y, IsDyadic y → Not (T y) →
                PrecedesHead y (List.cons z Z) → Eq i Nat.zero))) hi.left.symm
            (have head : ∀ y, IsDyadic y → Not (T y) → PrecedesHead y (List.cons z Z) →
                Eq i'.succ Nat.zero := fun _ hy none p =>
              False.elim (none (down hy hz p tz.left))
            cj.cons_cases.elim
              (fun tx => tx.right.elim (fun j' hj =>
                have r := rest i' j' hi.right hj.right
                Eq.subst (motive := fun j => And (Nat.le j i'.succ) (And (Nat.le i'.succ j.succ)
                  (∀ y, IsDyadic y → Not (T y) → PrecedesHead y (List.cons z Z) →
                    Eq i'.succ Nat.zero))) hj.left.symm
                  ⟨Nat.succ_le_succ r.left, Nat.succ_le_succ r.right.left, head⟩))
              (fun fx =>
                have r := rest i' j hi.right fx.right
                have none : Eq i' Nat.zero := r.right.right x hx fx.left h.right.left
                ⟨Nat.le_trans r.left (Nat.le_succ i'), Nat.succ_le_succ
                  (Eq.subst (motive := fun i => Nat.le i j) none.symm (Nat.zero_le j)), head⟩))))
          (fun fz => cj.cons_cases.elim
            (fun tx => False.elim (fz.left (down hz hx h.left tx.left)))
            (fun fx =>
              have r := rest i j fz.right fx.right
              ⟨r.left, r.right.left, fun _ _ _ _ =>
                r.right.right x hx fx.left h.right.left⟩)))) X

/-! ### Weak interlacing -/

/-- The real number `x` is at most the first member of a list that is not empty. -/
def AtMostHead (x : RealNumber) (Z : List RealNumber) : Prop :=
  List.casesOn (motive := fun _ => Prop) Z False (fun z _ => AtMost x z)

/-- The list `Z` is longer by one than `X`, and the real numbers in the two lists alternate weakly:
`z 0 ≤ x 0 ≤ z 1 ≤ x 1 ≤ ... ≤ x (n - 1) ≤ z n`. -/
def InterlacesWeakly (Z X : List RealNumber) : Prop :=
  List.rec (motive := fun _ => List RealNumber → Prop) (fun Z => Eq Z.length Nat.zero.succ)
    (fun x _ rest Z => List.casesOn (motive := fun _ => Prop) Z False
      (fun z Z => And (AtMost z x) (And (AtMostHead x Z) (rest Z)))) X Z

/-- Weak interlacing in terms of places: the member of `Z` at each place is at most the member of
`X` at the same place, and this one is at most the next member of `Z`. -/
theorem interlacesWeakly_of_places (X : List RealNumber) : ∀ Z : List RealNumber,
    Eq Z.length X.length.succ →
    (∀ Z₁ z Z₂ X₁ x X₂, Eq Z (List.append Z₁ (List.cons z Z₂)) →
      Eq X (List.append X₁ (List.cons x X₂)) →
        And (Eq Z₁.length X₁.length → AtMost z x)
          (Eq Z₁.length X₁.length.succ → AtMost x z)) → InterlacesWeakly Z X :=
  List.rec (motive := fun X => ∀ Z : List RealNumber, Eq Z.length X.length.succ →
      (∀ Z₁ z Z₂ X₁ x X₂, Eq Z (List.append Z₁ (List.cons z Z₂)) →
        Eq X (List.append X₁ (List.cons x X₂)) →
          And (Eq Z₁.length X₁.length → AtMost z x)
            (Eq Z₁.length X₁.length.succ → AtMost x z)) → InterlacesWeakly Z X)
    (fun _ l _ => l)
    (fun x X ih Z => List.casesOn (motive := fun Z => Eq Z.length (List.cons x X).length.succ →
        (∀ Z₁ z Z₂ X₁ x' X₂, Eq Z (List.append Z₁ (List.cons z Z₂)) →
          Eq (List.cons x X) (List.append X₁ (List.cons x' X₂)) →
            And (Eq Z₁.length X₁.length → AtMost z x')
              (Eq Z₁.length X₁.length.succ → AtMost x' z)) → InterlacesWeakly Z (List.cons x X)) Z
      (fun l _ => False.elim (Nat.succ_ne_zero _ l.symm))
      (fun z Z l h => ⟨(h List.nil z Z List.nil x X rfl rfl).left rfl,
        List.casesOn (motive := fun Z' => Eq Z Z' → AtMostHead x Z') Z
          (fun e => False.elim (Nat.succ_ne_zero _ ((Nat.succ.inj l).symm.trans
            (congrArg List.length e))))
          (fun z' Z' e => (h (List.cons z List.nil) z' Z' List.nil x X
            (congrArg (List.cons z) e) rfl).right rfl) rfl,
        ih Z (Nat.succ.inj l) (fun Z₁ z' Z₂ X₁ x' X₂ eZ eX =>
          have g := h (List.cons z Z₁) z' Z₂ (List.cons x X₁) x' X₂ (congrArg (List.cons z) eZ)
            (congrArg (List.cons x) eX)
          ⟨fun e => g.left (congrArg Nat.succ e), fun e => g.right (congrArg Nat.succ e)⟩)⟩)) X

private theorem split_sorted {L L₁ L₂ : List RealNumber} {c : RealNumber}
    (h : List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) L)
    (e : Eq L (List.append L₁ (List.cons c L₂))) :
    And (∀ b, List.Mem b L₁ → Or (Eq b c) (Precedes b.val c.val))
      (∀ b, List.Mem b (List.cons c L₂) → Or (Eq c b) (Precedes c.val b.val)) :=
  have g := List.pairwise_append.mp (Eq.subst (motive := List.Pairwise
    (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val))) e h)
  ⟨fun b m => g.right.right b m c (List.Mem.head L₂), fun b m => (List.mem_cons.mp m).elim
    (fun e => Or.inl e.symm) (fun m => (List.pairwise_cons.mp g.right.left).left b m)⟩

/-- Members up to one below `ρ` are below `ρ`. -/
private theorem below_first {ρ : FiniteRatio} {b c : RealNumber} (hc : Below ρ c)
    (h : Or (Eq b c) (Precedes b.val c.val)) : Below ρ b :=
  h.elim (fun e => Eq.subst (motive := Below ρ) e.symm hc)
    (fun p => p.trans b.property.nested c.property.ordered c.property.nested
      (ofRatio ρ).property.nested hc)

/-- Members from one above `ρ` on are not below `ρ`. -/
private theorem not_below_last {ρ : FiniteRatio} {b c : RealNumber} (hc : Precedes (const ρ) c.val)
    (h : Or (Eq c b) (Precedes c.val b.val)) : Not (Below ρ b) :=
  let r := (ofRatio ρ).property
  have above : Precedes (const ρ) b.val := h.elim
    (fun e => Eq.subst (motive := fun b : RealNumber => Precedes (const ρ) b.val) e hc)
    (fun p => hc.trans r.nested c.property.ordered c.property.nested b.property.nested p)
  above.asymm r.ordered r.nested b.property.ordered b.property.nested

/-- **Order of the members by counting.** Let `Z` and `X` be lists of real numbers in increasing
order. For every ratio `ρ` let the members below `ρ` be countable, and let the number for `Z` be at
least the number `j` for `X` and at most `j + c`. Then the member of `Z` at each place is at most
the member of `X` at the same place, and the member of `X` at each place is at most the member of
`Z` that comes `c` places later. -/
theorem atMost_of_counts {Z X : List RealNumber} (c : Nat)
    (hZ : List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) Z)
    (hX : List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) X)
    (counts : ∀ ρ, Exists fun i => Exists fun j => And (Counts (Below ρ) Z i)
      (And (Counts (Below ρ) X j) (And (Nat.le j i) (Nat.le i (j.add c)))))
    (Z₁ : List RealNumber) (z : RealNumber) (Z₂ X₁ : List RealNumber) (x : RealNumber)
    (X₂ : List RealNumber) (eZ : Eq Z (List.append Z₁ (List.cons z Z₂)))
    (eX : Eq X (List.append X₁ (List.cons x X₂))) :
    And (Eq Z₁.length X₁.length → AtMost z x)
      (Eq Z₁.length (X₁.length.add c) → AtMost x z) :=
  have sZ := split_sorted hZ eZ
  have sX := split_sorted hX eX
  ⟨fun l before => (exists_ratio_between before).elim (fun ρ h =>
      (counts ρ).elim (fun i c => c.elim (fun j c =>
        have less : Nat.lt X₁.length j := Counts.length_lt
          (fun b m => below_first h.left (sX.left b m)) h.left
          (Eq.subst (motive := fun X => Counts (Below ρ) X j) eX c.right.left)
        have most : Nat.le i Z₁.length := Counts.le_length
          (fun b m => not_below_last h.right (sZ.right b m))
          (Eq.subst (motive := fun Z => Counts (Below ρ) Z i) eZ c.left)
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le less (Nat.le_trans c.right.right.left
          (Eq.subst (motive := Nat.le i) l most)))))),
    fun l before => (exists_ratio_between before).elim (fun ρ h =>
      (counts ρ).elim (fun i d => d.elim (fun j d =>
        have less : Nat.lt Z₁.length i := Counts.length_lt
          (fun b m => below_first h.left (sZ.left b m)) h.left
          (Eq.subst (motive := fun Z => Counts (Below ρ) Z i) eZ d.left)
        have most : Nat.le j X₁.length := Counts.le_length
          (fun b m => not_below_last h.right (sX.right b m))
          (Eq.subst (motive := fun X => Counts (Below ρ) X j) eX d.right.left)
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le less (Nat.le_trans d.right.right.right
          (Nat.le_trans (Nat.add_le_add_right most c) (Nat.le_of_eq l.symm)))))))⟩

/-- **Weak interlacing by counting.** Let `Z` and `X` be lists of real numbers in increasing order,
and let `Z` be longer by one. If for every ratio `ρ` the members below `ρ` can be counted, and the
number for `Z` is the one for `X` or larger by one, then the lists interlace weakly. -/
theorem interlacesWeakly_of_counts {Z X : List RealNumber}
    (hZ : List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) Z)
    (hX : List.Pairwise (fun x y : RealNumber => Or (Eq x y) (Precedes x.val y.val)) X)
    (len : Eq Z.length X.length.succ)
    (counts : ∀ ρ, Exists fun i => Exists fun j => And (Counts (Below ρ) Z i)
      (And (Counts (Below ρ) X j) (And (Nat.le j i) (Nat.le i j.succ)))) :
    InterlacesWeakly Z X :=
  interlacesWeakly_of_places X Z len (atMost_of_counts Nat.zero.succ hZ hX counts)

end Omega.RatioPolynomial
