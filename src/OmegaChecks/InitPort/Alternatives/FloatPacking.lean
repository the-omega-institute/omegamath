module

public import Init.Data.Float.Model.Unpacked.Pack.Lemmas

namespace OmegaChecks.InitPort.Alternatives

public theorem BitVec.extractLsb'_append_eq_right :
    type_of% @_root_.BitVec.extractLsb'_append_eq_right := by
  intro w v a b
  apply _root_.BitVec.eq_of_toNat_eq
  change ((a.toNat <<< v ||| b.toNat) % 2 ^ v) = b.toNat
  rw [Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt b.isLt]

open _root_.Float.Model _root_.Float.Model.UnpackedFloat

public theorem Float.Model.UnpackedFloat.unpackMantissa_packComponents :
    type_of% @_root_.Float.Model.UnpackedFloat.unpackMantissa_packComponents := by
  intro spec s e m
  exact _root_.BitVec.extractLsb'_append_eq_right

public theorem Float.Model.UnpackedFloat.unpackExponent_packComponents :
    type_of% @_root_.Float.Model.UnpackedFloat.unpackExponent_packComponents := by
  intro spec s e m
  apply _root_.BitVec.eq_of_toNat_eq
  let k := spec.mantissaBitsWithoutImplicit
  let high := s.toBitVec.toNat <<< spec.exponentBits ||| e.toNat
  change ((high <<< k ||| m.toNat) >>> k) % 2 ^ spec.exponentBits = e.toNat
  have narrow : m.toNat >>> k = 0 := (Nat.shiftRight_eq_div_pow ..).trans (Nat.div_eq_of_lt m.isLt)
  rw [Nat.shiftRight_or_distrib, Nat.shiftLeft_shiftRight, narrow, Nat.or_zero]
  change (s.toBitVec.toNat <<< spec.exponentBits ||| e.toNat) % 2 ^ spec.exponentBits = e.toNat
  rw [Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.zero_or, Nat.mod_eq_of_lt e.isLt]

private theorem exponentNotAllOnes (spec : Format) (n : Nat)
    (room : n + 1 < 2 ^ spec.exponentBits) : _root_.BitVec.ofNat spec.exponentBits n ≠ -1#_ := by
  intro eq
  have oneLt : 1 < 2 ^ spec.exponentBits :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two spec.he))
  have lastLt := Nat.sub_lt (Nat.two_pow_pos spec.exponentBits) Nat.zero_lt_one
  have magnitude := congrArg _root_.BitVec.toNat eq
  change n % 2 ^ spec.exponentBits =
    (2 ^ spec.exponentBits - (1 % 2 ^ spec.exponentBits)) % 2 ^ spec.exponentBits at magnitude
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self _) room), Nat.mod_eq_of_lt oneLt,
    Nat.mod_eq_of_lt lastLt] at magnitude
  exact Nat.ne_of_lt room ((congrArg Nat.succ magnitude).trans
    (Nat.sub_add_cancel (Nat.two_pow_pos spec.exponentBits)))

public theorem Float.Model.UnpackedFloat.valid_pack :
    type_of% @_root_.Float.Model.UnpackedFloat.valid_pack := by
  intro spec f
  have infinityValid (s : Sign) : spec.Valid (packedInfinity spec s) :=
    ⟨fun _ hn => (hn _root_.Float.Model.UnpackedFloat.unpackMantissa_packComponents).elim⟩
  have zeroValid (s : Sign) : spec.Valid (packedZero spec s) :=
    ⟨fun _ hn => (hn _root_.Float.Model.UnpackedFloat.unpackMantissa_packComponents).elim⟩
  have finiteValid (s : Sign) (n m : Nat) (room : n + 1 < 2 ^ spec.exponentBits) :
      spec.Valid (packComponents spec s (.ofNat _ n) (.ofNat _ m)) :=
    ⟨fun eq _ => (exponentNotAllOnes spec n room
      (_root_.Float.Model.UnpackedFloat.unpackExponent_packComponents.symm.trans eq)).elim⟩
  cases f with
  | notANumber => exact ⟨fun _ _ => rfl⟩
  | infinity s => exact infinityValid s
  | zero s => exact zeroValid s
  | finite s m e _ =>
    let n := (e + spec.exponentBias + spec.mantissaBitsWithoutImplicit).toNat
    change spec.Valid (if 2 ^ spec.exponentBits ≤ n + 1 then _ else if m.log2 + 1 = _ then _ else _)
    by_cases overflow : 2 ^ spec.exponentBits ≤ n + 1
    · rw [ite_eq_left overflow]
      exact infinityValid s
    · rw [ite_eq_right overflow]
      by_cases normal : m.log2 + 1 = spec.mantissaBits
      · rw [ite_eq_left normal]
        exact finiteValid s n m (Nat.lt_of_not_ge overflow)
      · rw [ite_eq_right normal]
        exact finiteValid s 0 m (Nat.one_lt_two_pow
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_two spec.he)))

end OmegaChecks.InitPort.Alternatives
