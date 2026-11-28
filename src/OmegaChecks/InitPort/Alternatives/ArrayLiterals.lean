module
import all Init.Data.Array.GetLit
public import Init.Data.Array.Basic

namespace OmegaChecks.InitPort.Alternatives

private theorem toListLitAux_drop (xs : Array α) (n : Nat) (hsz : xs.size = n)
    (i : Nat) (hi : i ≤ xs.size) :
    xs.toListLitAux n hsz i hi (xs.toList.drop i) = xs.toList := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Array.toListLitAux.eq_2]
    have bound : i < xs.toList.length := hi
    exact (congrArg (xs.toListLitAux n hsz i (Nat.le_of_succ_le hi))
      (List.getElem_cons_drop bound)).trans (ih (Nat.le_of_succ_le hi))

public theorem Array.toArrayLit_eq : type_of% @_root_.Array.toArrayLit_eq := by
  intro α xs n hsz
  apply _root_.Array.ext'
  have hi : n ≤ xs.size := hsz ▸ Nat.le_refl _
  have hge : xs.toList.length ≤ n := hsz ▸ Nat.le_refl _
  have empty := List.drop_eq_nil_of_le (as := xs.toList) hge
  exact ((congrArg (xs.toListLitAux n hsz n hi) empty).symm.trans
    (toListLitAux_drop xs n hsz n hi)).symm

end OmegaChecks.InitPort.Alternatives
