module
public import Init.Data.Nat.Div.Basic

namespace OmegaChecks.Interface.Equations

@[expose] public noncomputable def divisionSteps (d : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ previous x => Bool.rec 0 ((previous (x - d.succ)).succ) (_root_.Nat.ble d.succ x))

private theorem divisionSteps_eq (d fuel x : Nat) (h : x < fuel) :
    divisionSteps d fuel x = x / d.succ := by
  induction fuel generalizing x with
  | zero => exact False.elim ((Nat.not_lt_zero x) h)
  | succ fuel ih =>
    change Bool.rec 0 ((divisionSteps d fuel (x - d.succ)).succ)
      (_root_.Nat.ble d.succ x) = x / d.succ
    rw [Nat.div_eq_ite x d.succ]
    by_cases le : d.succ ≤ x
    · rw [Nat.ble_eq_true_of_le le, ite_eq_left ⟨Nat.succ_pos _, le⟩]
      have smaller := Nat.sub_lt_of_pos_le (Nat.succ_pos d) le
      exact congrArg Nat.succ (ih _ (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ h)))
    · have hb : _root_.Nat.ble d.succ x = false :=
        Bool.eq_false_of_ne_true (fun ht => le (Nat.le_of_ble_eq_true ht))
      rw [hb, ite_eq_right (fun both => le both.2)]

public theorem Nat.div (x y : Nat) :
    Nat.rec 0 (fun d _ => divisionSteps d x.succ x) y = _root_.Nat.div x y := by
  cases y with
  | zero => exact (Nat.div_zero x).symm
  | succ d => exact divisionSteps_eq d _ x (Nat.lt_succ_self x)

public theorem Nat.mod (x y : Nat) :
    Nat.casesOn x 0 (fun k => if y ≤ k.succ then _root_.Nat.modCore k.succ y else k.succ) =
      _root_.Nat.mod x y := by
  cases x <;> rfl

public theorem Nat.modCore (x y : Nat) : _root_.Nat.mod x y = _root_.Nat.modCore x y :=
  (_root_.Nat.modCore_eq_mod x y).symm

@[expose] public noncomputable def euclideanSteps : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ n => n)
    (fun _ smaller m n => Nat.rec n (fun d _ => smaller (n % d.succ) d.succ) m)

private theorem euclideanSteps_eq (fuel m n : Nat) (h : m < fuel) :
    euclideanSteps fuel m n = _root_.Nat.gcd m n := by
  induction fuel generalizing m n with
  | zero => exact False.elim ((Nat.not_lt_zero m) h)
  | succ fuel ih =>
    cases m with
    | zero => exact (Nat.gcd_zero_left n).symm
    | succ m =>
      rw [Nat.gcd_succ]
      exact ih _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.succ_pos m)) (Nat.le_of_lt_succ h))

public theorem Nat.gcd (m n : Nat) : euclideanSteps m.succ m n = _root_.Nat.gcd m n :=
  euclideanSteps_eq _ m n (Nat.lt_succ_self m)

end OmegaChecks.Interface.Equations
