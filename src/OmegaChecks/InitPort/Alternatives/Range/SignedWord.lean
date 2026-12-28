module
import all Init.Data.Range.Polymorphic.SInt
import all Init.Data.Range.Polymorphic.Internal.SignedBitVec
import all Init.Data.Range.Polymorphic.BitVec

/-! Pointwise enumeration laws for the pinned signed machine-integer ranges. -/

open Std Std.PRange _root_.BitVec.Signed

namespace OmegaChecks.InitPort.Alternatives

public theorem HasModel.succ?_eq_of_technicalCondition :
    type_of% (private_decl% @_root_.HasModel.succ?_eq_of_technicalCondition) := by
  intro n α next le lt model x h
  let a := model.encode x
  have rotateSum : rotate (a + 1) = rotate a + 1 := rotate_add
  have overflow : rotate a + 1 = 0 ↔ a + 1 = intMinSealed n := by
    rw [← rotateSum]
    exact ⟨fun q => rotate_inj.mp (q.trans rotate_intMinSealed.symm),
      fun q => (congrArg rotate q).trans rotate_intMinSealed⟩
  change succ? x = (((if rotate a + 1 = 0 then none else some (rotate a + 1)).map rotate).map model.decode)
  by_cases stop : rotate a + 1 = 0
  · rw [ite_eq_left stop]
    cases hit : succ? x with
    | none => rfl
    | some y => exact (((h y).mp hit).1 (overflow.mp stop)).elim
  · rw [ite_eq_right stop]
    change succ? x = some (model.decode (rotate (rotate a + 1)))
    rw [← rotateSum, rotate_rotate]
    exact (h _).mpr ⟨fun eq => stop (overflow.mpr eq), model.encode_decode.symm⟩

private theorem signedValue {n : Nat} (a : BitVec n) :
    a.toInt = ((rotate a).toNat : Int) - (intMinSealed n).toNat := by
  cases n with
  | zero =>
    rw [BitVec.eq_nil a, BitVec.eq_nil (rotate _), BitVec.eq_nil (intMinSealed 0)]
    rfl
  | succ k => exact toInt_eq_ofNat_toNat_rotate_sub (Nat.zero_lt_succ k)

public theorem HasModel.succMany?_eq : type_of% (private_decl% @_root_.HasModel.succMany?_eq) := by
  intro n α next le lt model x k
  let a := model.encode x
  let z := rotate a
  have top : (rotate (intMaxSealed n)).toNat = 2 ^ n - 1 := by
    rw [rotate_intMaxSealed, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.sub_one_lt_of_lt (Nat.two_pow_pos n)
  have fits : z.toNat + k < 2 ^ n ↔ a.toInt + (k : Int) ≤ (intMaxSealed n).toInt := by
    rw [signedValue a, signedValue (intMaxSealed n), top]
    dsimp [z]
    have := Nat.two_pow_pos n
    constructor <;> intro bound <;> omega
  change (((if h : z.toNat + k < 2 ^ n then some (BitVec.ofNatLT _ h) else none).map rotate).map model.decode) =
    (if a.toInt + (k : Int) ≤ (intMaxSealed n).toInt then
      some (model.decode (BitVec.ofInt n (a.toInt + (k : Int)))) else none)
  by_cases h : z.toNat + k < 2 ^ n
  · rw [dite_eq_left h, ite_eq_left (fits.mp h)]
    apply congrArg some
    apply congrArg model.decode
    rw [BitVec.ofNatLT_eq_ofNat, ofNat_eq_rotate_ofInt_sub, rotate_rotate, signedValue a]
    apply congrArg (BitVec.ofInt n)
    dsimp [z]
    omega
  · rw [dite_eq_right h, ite_eq_right (fun hh => h (fits.mpr hh))]
    rfl

private theorem enumerationByValue {α : Type u} [UpwardEnumerable α] [LE α] [Rxi.HasSize α]
    (sizes : Rxi.LawfulHasSize α) (v : α → Int) (cap : Int)
    (inj : ∀ {a b}, v a = v b → a = b) (bounded : ∀ a, v a ≤ cap)
    (order : ∀ a b, a ≤ b ↔ v a ≤ v b)
    (remaining : ∀ a, Rxi.HasSize.size a = (cap + 1 - v a).toNat)
    (advances : ∀ (k : Nat) a, if v a + (k : Int) ≤ cap then
      ∃ b, succMany? k a = some b ∧ v b = v a + (k : Int) else succMany? k a = none) :
    LawfulUpwardEnumerable α ∧ LawfulUpwardEnumerableLE α := by
  have advance {k : Nat} {a b : α} : succMany? k a = some b ↔ v b = v a + (k : Int) := by
    have run := advances k a
    by_cases fit : v a + (k : Int) ≤ cap
    · rw [ite_eq_left fit] at run
      obtain ⟨z, hz, vz⟩ := run
      exact ⟨fun h => (congrArg v (Option.some.inj (h.symm.trans hz))).trans vz,
        fun eq => hz.trans (congrArg some (inj (vz.trans eq.symm)))⟩
    · rw [ite_eq_right fit] at run
      constructor
      · intro h
        rw [run] at h
        cases h
      · intro eq
        exact (fit (eq ▸ bounded b)).elim
  have increment {a b : α} (h : succ? a = some b) : v b = v a + 1 := by
    have size := sizes.size_eq_succ_of_succ?_eq_some _ _ h
    rw [remaining, remaining] at size
    have := bounded a
    have := bounded b
    omega
  have successor {a b : α} : succ? a = some b ↔ v b = v a + 1 := by
    refine ⟨increment, fun reached => ?_⟩
    cases h : succ? a with
    | some z => exact congrArg some (inj ((increment h).trans reached.symm))
    | none =>
      have size := sizes.size_eq_one_of_succ?_eq_none a h
      rw [remaining] at size
      have := bounded a
      have := bounded b
      omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_⟩⟩
  · rintro a b ⟨k, h⟩ rfl
    have := advance.mp h
    omega
  · intro a
    exact advance.mpr (Int.add_zero _).symm
  · intro k a
    apply Option.ext
    intro b
    cases step : succMany? k a with
    | some z =>
      have vz := advance.mp step
      change succMany? (k + 1) a = some b ↔ succ? z = some b
      exact ⟨fun h => successor.mpr (by have := advance.mp h; omega),
        fun h => advance.mpr (by have := successor.mp h; omega)⟩
    | none =>
      constructor
      · intro h
        have vb := advance.mp h
        have run := advances k a
        have upper := bounded b
        rw [ite_eq_left (show v a + (k : Int) ≤ cap by omega)] at run
        obtain ⟨z, hz, _⟩ := run
        rw [step] at hz
        cases hz
      · intro h
        cases h
  · intro a b
    constructor
    · intro h
      have le := (order a b).mp h
      let k := (v b - v a).toNat
      have vk : (k : Int) = v b - v a := Int.toNat_of_nonneg (Int.sub_nonneg_of_le le)
      exact ⟨k, advance.mpr (by omega)⟩
    · rintro ⟨k, h⟩
      have := advance.mp h
      exact (order a b).mpr (by omega)

private theorem Int8Enumeration : LawfulUpwardEnumerable Int8 ∧ LawfulUpwardEnumerableLE Int8 := by
  apply enumerationByValue Int8.instRxiLawfulHasSize Int8.toInt Int8.maxValueSealed.toInt
    (fun h => Int8.toInt_inj.mp h)
    (fun x => Int8.maxValueSealed_def ▸ x.toInt_le)
    (fun _ _ => Int8.le_iff_toInt_le)
  · intro a
    change ((2 : Int) ^ 7 - a.toInt).toNat = _
    rw [Int8.maxValueSealed_def, Int8.toInt_maxValue, Int.sub_add_cancel]
  · intro k a
    unfold UpwardEnumerable.succMany? Int8.instUpwardEnumerable
    dsimp only
    by_cases fit : a.toInt + (k : Int) ≤ Int8.maxValueSealed.toInt
    · rw [ite_eq_left fit, dite_eq_left fit]
      exact ⟨_, rfl, Int8.toInt_ofIntLE⟩
    · rw [ite_eq_right fit, dite_eq_right fit]

public theorem Int8.instLawfulUpwardEnumerable :
    type_of% (private_decl% @_root_.Int8.instLawfulUpwardEnumerable) := Int8Enumeration.1

public theorem Int8.instLawfulUpwardEnumerableLE :
    type_of% (private_decl% @_root_.Int8.instLawfulUpwardEnumerableLE) := Int8Enumeration.2

private theorem Int16Enumeration : LawfulUpwardEnumerable Int16 ∧ LawfulUpwardEnumerableLE Int16 := by
  apply enumerationByValue Int16.instRxiLawfulHasSize Int16.toInt Int16.maxValueSealed.toInt
    (fun h => Int16.toInt_inj.mp h)
    (fun x => Int16.maxValueSealed_def ▸ x.toInt_le)
    (fun _ _ => Int16.le_iff_toInt_le)
  · intro a
    change ((2 : Int) ^ 15 - a.toInt).toNat = _
    rw [Int16.maxValueSealed_def, Int16.toInt_maxValue, Int.sub_add_cancel]
  · intro k a
    unfold UpwardEnumerable.succMany? Int16.instUpwardEnumerable
    dsimp only
    by_cases fit : a.toInt + (k : Int) ≤ Int16.maxValueSealed.toInt
    · rw [ite_eq_left fit, dite_eq_left fit]
      exact ⟨_, rfl, Int16.toInt_ofIntLE⟩
    · rw [ite_eq_right fit, dite_eq_right fit]

public theorem Int16.instLawfulUpwardEnumerable :
    type_of% (private_decl% @_root_.Int16.instLawfulUpwardEnumerable) := Int16Enumeration.1

public theorem Int16.instLawfulUpwardEnumerableLE :
    type_of% (private_decl% @_root_.Int16.instLawfulUpwardEnumerableLE) := Int16Enumeration.2

private theorem Int32Enumeration : LawfulUpwardEnumerable Int32 ∧ LawfulUpwardEnumerableLE Int32 := by
  apply enumerationByValue Int32.instRxiLawfulHasSize Int32.toInt Int32.maxValueSealed.toInt
    (fun h => Int32.toInt_inj.mp h)
    (fun x => Int32.maxValueSealed_def ▸ x.toInt_le)
    (fun _ _ => Int32.le_iff_toInt_le)
  · intro a
    change ((2 : Int) ^ 31 - a.toInt).toNat = _
    rw [Int32.maxValueSealed_def, Int32.toInt_maxValue, Int.sub_add_cancel]
  · intro k a
    unfold UpwardEnumerable.succMany? Int32.instUpwardEnumerable
    dsimp only
    by_cases fit : a.toInt + (k : Int) ≤ Int32.maxValueSealed.toInt
    · rw [ite_eq_left fit, dite_eq_left fit]
      exact ⟨_, rfl, Int32.toInt_ofIntLE⟩
    · rw [ite_eq_right fit, dite_eq_right fit]

public theorem Int32.instLawfulUpwardEnumerable :
    type_of% (private_decl% @_root_.Int32.instLawfulUpwardEnumerable) := Int32Enumeration.1

public theorem Int32.instLawfulUpwardEnumerableLE :
    type_of% (private_decl% @_root_.Int32.instLawfulUpwardEnumerableLE) := Int32Enumeration.2

private theorem Int64Enumeration : LawfulUpwardEnumerable Int64 ∧ LawfulUpwardEnumerableLE Int64 := by
  apply enumerationByValue Int64.instRxiLawfulHasSize Int64.toInt Int64.maxValueSealed.toInt
    (fun h => Int64.toInt_inj.mp h)
    (fun x => Int64.maxValueSealed_def ▸ x.toInt_le)
    (fun _ _ => Int64.le_iff_toInt_le)
  · intro a
    change ((2 : Int) ^ 63 - a.toInt).toNat = _
    rw [Int64.maxValueSealed_def, Int64.toInt_maxValue, Int.sub_add_cancel]
  · intro k a
    unfold UpwardEnumerable.succMany? Int64.instUpwardEnumerable
    dsimp only
    by_cases fit : a.toInt + (k : Int) ≤ Int64.maxValueSealed.toInt
    · rw [ite_eq_left fit, dite_eq_left fit]
      exact ⟨_, rfl, Int64.toInt_ofIntLE⟩
    · rw [ite_eq_right fit, dite_eq_right fit]

public theorem Int64.instLawfulUpwardEnumerable :
    type_of% (private_decl% @_root_.Int64.instLawfulUpwardEnumerable) := Int64Enumeration.1

public theorem Int64.instLawfulUpwardEnumerableLE :
    type_of% (private_decl% @_root_.Int64.instLawfulUpwardEnumerableLE) := Int64Enumeration.2

private theorem ISizeEnumeration : LawfulUpwardEnumerable ISize ∧ LawfulUpwardEnumerableLE ISize := by
  apply enumerationByValue ISize.instRxiLawfulHasSize ISize.toInt ISize.maxValueSealed.toInt
    (fun h => ISize.toInt_inj.mp h)
    (fun x => ISize.maxValueSealed_def ▸ x.toInt_le)
    (fun _ _ => ISize.le_iff_toInt_le)
  · intro a
    change ((2 : Int) ^ (System.Platform.numBits - 1) - a.toInt).toNat = _
    rw [ISize.maxValueSealed_def, ISize.toInt_maxValue, Int.sub_add_cancel]
  · intro k a
    unfold UpwardEnumerable.succMany? ISize.instUpwardEnumerable
    dsimp only
    by_cases fit : a.toInt + (k : Int) ≤ ISize.maxValueSealed.toInt
    · rw [ite_eq_left fit, dite_eq_left fit]
      exact ⟨_, rfl, ISize.toInt_ofIntLE⟩
    · rw [ite_eq_right fit, dite_eq_right fit]

public theorem ISize.instLawfulUpwardEnumerable :
    type_of% (private_decl% @_root_.ISize.instLawfulUpwardEnumerable) := ISizeEnumeration.1

public theorem ISize.instLawfulUpwardEnumerableLE :
    type_of% (private_decl% @_root_.ISize.instLawfulUpwardEnumerableLE) := ISizeEnumeration.2

/- The private `instUpwardEnumerable_eq`, `instRxcHasSize_eq`, and `instRxiHasSize_eq`
for Int8, Int16, Int32, Int64, and ISize remain open. They equate structures containing
functions. The five `instUpwardEnumerable_eq._simp_1_1` proofs, the four fixed-width
`instLawfulUpwardEnumerableLeast?._simp_1` proofs, and
`HasModel.succ?_eq_of_technicalCondition._simp_1_1` and `._simp_1_2` require
equalities of propositions in their official types. -/

end OmegaChecks.InitPort.Alternatives
