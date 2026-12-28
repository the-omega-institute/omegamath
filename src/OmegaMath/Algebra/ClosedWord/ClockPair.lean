/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.ClosedWord.Clock

/-!
Omega original.

A reference clock orders the two rotations around each centre. A translation and a
constant give the two orders of these rotations, and clocks give the diagonal pairs.
The correspondence on words applies the same rule independently on each axis.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord
namespace AxisMap

/-- An ordered pair of clocks that commute under composition. -/
def IsCommutingPair (p : Prod AxisMap AxisMap) : Prop :=
  And p.fst.IsClock (And p.snd.IsClock (Eq (p.fst.comp p.snd) (p.snd.comp p.fst)))

/-- The rotation with clock multiplier `a` fixing `x`. -/
def rotation (a x : F4) : AxisMap := ⟨a, (a.add .one).mul x⟩

/-- Translations take the reference centre to a new centre. Constants give the reverse
ordering there, and clocks land on the diagonal. -/
def toCommutingPair (k f : AxisMap) : Prod AxisMap AxisMap :=
  let x := k.clockCenter.add f.shift
  F4.rec (motive := fun _ => Prod AxisMap AxisMap)
    ⟨rotation k.mult.inv f.shift, rotation k.mult f.shift⟩
    ⟨rotation k.mult x, rotation k.mult.inv x⟩ ⟨f, f⟩ ⟨f, f⟩ f.mult

/-- Read the two multipliers to distinguish diagonal, constant and translation. -/
def fromCommutingPair (k : AxisMap) (p : Prod AxisMap AxisMap) : AxisMap :=
  let x := p.fst.clockCenter
  Bool.rec (motive := fun _ => AxisMap)
    (Bool.rec (motive := fun _ => AxisMap) ⟨.zero, x⟩ ⟨.one, x.add k.clockCenter⟩
      (p.fst.mult.beq k.mult))
    p.fst (p.fst.mult.beq p.snd.mult)

/-- A clock goes to its diagonal pair for every reference. -/
theorem toPair_of_clock (k : AxisMap) {f : AxisMap} (hf : f.IsClock) :
    Eq (toCommutingPair k f) ⟨f, f⟩ :=
  hf.cases (R := fun f => Eq (toCommutingPair k f) ⟨f, f⟩) (fun _ => rfl) (fun _ => rfl)

/-- The identity goes to the reference clock and its inverse. -/
theorem toPair_unit {k : AxisMap} (hk : k.IsClock) :
    Eq (toCommutingPair k unit) ⟨k, k.inv⟩ :=
  hk.cases (R := fun k => Eq (toCommutingPair k unit) ⟨k, k.inv⟩)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)

private theorem ordered {k : AxisMap} (hk : k.IsClock) (x : F4) :
    IsCommutingPair ⟨rotation k.mult x, rotation k.mult.inv x⟩ :=
  have two : (rotation .two x).IsClock := Or.inl rfl
  have three : (rotation .three x).IsClock := Or.inr rfl
  have same : Eq (rotation .two x).clockCenter (rotation .three x).clockCenter :=
    F4.rec rfl rfl rfl rfl x
  have comm := (clock_comm_iff_same_center two three).mpr same
  hk.cases (R := fun k => IsCommutingPair ⟨rotation k.mult x, rotation k.mult.inv x⟩)
    (fun _ => ⟨two, three, comm⟩) (fun _ => ⟨three, two, comm.symm⟩)

/-- Every map gives a commuting pair of clocks. -/
theorem toCommutingPair_valid {k : AxisMap} (hk : k.IsClock) (f : AxisMap) :
    IsCommutingPair (toCommutingPair k f) :=
  have p := ordered hk f.shift
  F4.rec (motive := fun a => IsCommutingPair (toCommutingPair k ⟨a, f.shift⟩))
    ⟨p.right.left, p.left, p.right.right.symm⟩ (ordered hk (k.clockCenter.add f.shift))
    ⟨Or.inl rfl, Or.inl rfl, rfl⟩ ⟨Or.inr rfl, Or.inr rfl, rfl⟩ f.mult

private theorem decode_constant {k : AxisMap} (hk : k.IsClock) (x : F4) :
    Eq (fromCommutingPair k (toCommutingPair k ⟨.zero, x⟩)) ⟨.zero, x⟩ :=
  hk.cases (R := fun k => ∀ x, Eq (fromCommutingPair k (toCommutingPair k ⟨.zero, x⟩))
      ⟨.zero, x⟩)
    (fun _ => F4.rec rfl rfl rfl rfl) (fun _ => F4.rec rfl rfl rfl rfl) x

private theorem decode_translation {k : AxisMap} (hk : k.IsClock) (x : F4) :
    Eq (fromCommutingPair k (toCommutingPair k ⟨.one, x⟩)) ⟨.one, x⟩ :=
  hk.cases (R := fun k => ∀ x, Eq (fromCommutingPair k (toCommutingPair k ⟨.one, x⟩))
      ⟨.one, x⟩)
    (F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl))
    (F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)) x

/-- Decoding after encoding recovers the original map. -/
theorem fromPair_toPair {k : AxisMap} (hk : k.IsClock) (f : AxisMap) :
    Eq (fromCommutingPair k (toCommutingPair k f)) f :=
  F4.rec (motive := fun a => Eq (fromCommutingPair k (toCommutingPair k ⟨a, f.shift⟩))
      ⟨a, f.shift⟩)
    (decode_constant hk f.shift) (decode_translation hk f.shift) rfl rfl f.mult

private theorem as_rotation {f : AxisMap} (hf : f.IsClock) :
    Eq (rotation f.mult f.clockCenter) f :=
  hf.cases (R := fun f => Eq (rotation f.mult f.clockCenter) f)
    (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)

private theorem encode_ordered {k : AxisMap} (hk : k.IsClock) (x : F4) :
    Eq (toCommutingPair k (fromCommutingPair k ⟨rotation .two x, rotation .three x⟩))
      ⟨rotation .two x, rotation .three x⟩ :=
  hk.cases (R := fun k => ∀ x, Eq (toCommutingPair k
    (fromCommutingPair k ⟨rotation .two x, rotation .three x⟩))
      ⟨rotation .two x, rotation .three x⟩)
    (F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl))
    (fun _ => F4.rec rfl rfl rfl rfl) x

private theorem encode_reversed {k : AxisMap} (hk : k.IsClock) (x : F4) :
    Eq (toCommutingPair k (fromCommutingPair k ⟨rotation .three x, rotation .two x⟩))
      ⟨rotation .three x, rotation .two x⟩ :=
  hk.cases (R := fun k => ∀ x, Eq (toCommutingPair k
    (fromCommutingPair k ⟨rotation .three x, rotation .two x⟩))
      ⟨rotation .three x, rotation .two x⟩)
    (fun _ => F4.rec rfl rfl rfl rfl)
    (F4.rec (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)
      (F4.rec rfl rfl rfl rfl) (F4.rec rfl rfl rfl rfl)) x

/-- Encoding after decoding recovers every ordered commuting pair. -/
theorem toPair_fromPair {k : AxisMap} (hk : k.IsClock) {p : Prod AxisMap AxisMap}
    (hp : IsCommutingPair p) : Eq (toCommutingPair k (fromCommutingPair k p)) p :=
  let x := p.fst.clockCenter
  let R := fun q => Eq (toCommutingPair k (fromCommutingPair k q)) q
  have e := (clock_comm_iff_same_center hp.left hp.right.left).mp hp.right.right
  have same : Eq (Prod.mk (rotation p.fst.mult x) (rotation p.snd.mult x)) p :=
    Eq.map₂ Prod.mk (as_rotation hp.left)
      ((congrArg (rotation p.snd.mult) e).trans (as_rotation hp.right.left))
  have four (a b : F4) (ha : Or (Eq a .two) (Eq a .three)) (hb : Or (Eq b .two) (Eq b .three)) :
      R ⟨rotation a x, rotation b x⟩ :=
    have row (a : F4) (h₂ : R ⟨rotation a x, rotation .two x⟩)
        (h₃ : R ⟨rotation a x, rotation .three x⟩) : R ⟨rotation a x, rotation b x⟩ :=
      Or.elim hb
        (fun h => Eq.subst (motive := fun t => R ⟨rotation a x, rotation t x⟩) h.symm h₂)
        (fun h => Eq.subst (motive := fun t => R ⟨rotation a x, rotation t x⟩) h.symm h₃)
    Or.elim ha
      (fun h => Eq.subst (motive := fun t => R ⟨rotation t x, rotation b x⟩) h.symm
        (row .two rfl (encode_ordered hk x)))
      (fun h => Eq.subst (motive := fun t => R ⟨rotation t x, rotation b x⟩) h.symm
        (row .three (encode_reversed hk x) rfl))
  Eq.subst (motive := R) same (four _ _ hp.left hp.right.left)

end AxisMap

namespace Word

/-- An ordered pair of clocks that commute under composition. -/
def IsCommutingPair (p : Prod Word Word) : Prop :=
  And p.fst.IsClock (And p.snd.IsClock (Eq (p.fst.comp p.snd) (p.snd.comp p.fst)))

/-- Read the two affine maps on a given axis. -/
def pairAxis (p : Prod Word Word) (i : Axis) : Prod AxisMap AxisMap :=
  ⟨p.fst.axis i, p.snd.axis i⟩

private theorem pair_ext {p q : Prod Word Word} (h : ∀ i, Eq (pairAxis p i) (pairAxis q i)) :
    Eq p q :=
  Eq.map₂ Prod.mk (ext (fun i => congrArg Prod.fst (h i)))
    (ext (fun i => congrArg Prod.snd (h i)))

private theorem pair_iff (p : Prod Word Word) :
    Iff (IsCommutingPair p) (∀ i, AxisMap.IsCommutingPair (pairAxis p i)) :=
  Iff.intro
    (fun h i => ⟨h.left i, h.right.left i, (axis_comp p.fst p.snd i).symm.trans
      ((congrArg (fun T => axis T i) h.right.right).trans (axis_comp p.snd p.fst i))⟩)
    (fun h => ⟨fun i => (h i).left, fun i => (h i).right.left, ext (fun i =>
      (axis_comp p.fst p.snd i).trans ((h i).right.right.trans (axis_comp p.snd p.fst i).symm))⟩)

/-- Use each axis of the reference clock to order the local pair. -/
def toCommutingPair (K T : Word) : Prod Word Word :=
  let localPair := fun i => AxisMap.toCommutingPair (K.axis i) (T.axis i)
  ⟨ofAxes (fun i => (localPair i).fst), ofAxes (fun i => (localPair i).snd)⟩

/-- Decode each axis using the same reference clock. -/
def fromCommutingPair (K : Word) (p : Prod Word Word) : Word :=
  ofAxes (fun i => AxisMap.fromCommutingPair (K.axis i) (pairAxis p i))

private theorem pairAxis_toPair (K T : Word) (i : Axis) :
    Eq (pairAxis (toCommutingPair K T) i) (AxisMap.toCommutingPair (K.axis i) (T.axis i)) :=
  let localPair := fun j => AxisMap.toCommutingPair (K.axis j) (T.axis j)
  Eq.map₂ Prod.mk (axis_ofAxes (fun j => (localPair j).fst) i)
    (axis_ofAxes (fun j => (localPair j).snd) i)

private theorem axis_fromPair (K : Word) (p : Prod Word Word) (i : Axis) :
    Eq ((fromCommutingPair K p).axis i) (AxisMap.fromCommutingPair (K.axis i) (pairAxis p i)) :=
  axis_ofAxes (fun j => AxisMap.fromCommutingPair (K.axis j) (pairAxis p j)) i

/-- Every word gives an ordered commuting pair of clocks. -/
theorem toCommutingPair_valid {K : Word} (hK : K.IsClock) (T : Word) :
    IsCommutingPair (toCommutingPair K T) :=
  (pair_iff _).mpr (fun i => Eq.subst (motive := AxisMap.IsCommutingPair)
    (pairAxis_toPair K T i).symm (AxisMap.toCommutingPair_valid (hK i) (T.axis i)))

/-- Decoding after encoding recovers every word. -/
theorem fromPair_toPair {K : Word} (hK : K.IsClock) (T : Word) :
    Eq (fromCommutingPair K (toCommutingPair K T)) T :=
  ext (fun i => (axis_fromPair K (toCommutingPair K T) i).trans
    ((congrArg (AxisMap.fromCommutingPair (K.axis i)) (pairAxis_toPair K T i)).trans
      (AxisMap.fromPair_toPair (hK i) (T.axis i))))

/-- Encoding after decoding recovers every ordered commuting pair. -/
theorem toPair_fromPair {K : Word} (hK : K.IsClock) {p : Prod Word Word}
    (hp : IsCommutingPair p) : Eq (toCommutingPair K (fromCommutingPair K p)) p :=
  pair_ext (fun i => (pairAxis_toPair K (fromCommutingPair K p) i).trans
    ((congrArg (AxisMap.toCommutingPair (K.axis i)) (axis_fromPair K p i)).trans
      (AxisMap.toPair_fromPair (hK i) ((pair_iff p).mp hp i))))

/-- Every clock goes to its diagonal pair. -/
theorem toPair_of_clock (K : Word) {T : Word} (hT : T.IsClock) :
    Eq (toCommutingPair K T) ⟨T, T⟩ :=
  pair_ext (fun i => (pairAxis_toPair K T i).trans (AxisMap.toPair_of_clock (K.axis i) (hT i)))

/-- The identity goes to the reference clock and its inverse. -/
theorem toPair_unit {K : Word} (hK : K.IsClock) :
    Eq (toCommutingPair K unit) ⟨K, K.inv⟩ :=
  pair_ext (fun i => (pairAxis_toPair K unit i).trans
    ((congrArg (AxisMap.toCommutingPair (K.axis i)) (axis_unit i)).trans
      ((AxisMap.toPair_unit (hK i)).trans (Eq.map₂ Prod.mk rfl (axis_inv K i).symm))))

end Word
end Omega.ClosedWord
