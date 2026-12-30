module
prelude
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Nat.Order
public import OmegaInit.Data.Nat.Dvd
public import OmegaInit.Core
public import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.Data.Nat.Basic
import all OmegaInit.Prelude

@[expose] public section

namespace Omega.Nat


theorem succ_div_of_mod_ne_zero {a b : Nat} (h : Ne (Nat.mod (Nat.add a (succ zero)) b) zero) :
    Eq (Nat.div (Nat.add a (succ zero)) b) (Nat.div a b) :=
  Nat.casesOn (motive := fun b => Ne (Nat.mod (succ a) b) zero → Eq (Nat.div (succ a) b) (Nat.div a b)) b
    (fun _ => (Nat.div_zero (succ a)).trans (Nat.div_zero a).symm)
    (fun d nonzero =>
      let k := succ d
      let q := Nat.div (succ a) k
      let r := Nat.mod (succ a) k
      have pos : Nat.lt zero k := succ_le_succ (zero_le d)
      have remPos : Nat.lt zero r := Nat.lt_of_not_ge (fun bound => nonzero (Nat.le_antisymm bound (zero_le r)))
      have small : Nat.lt (Nat.mul k q) (succ a) :=
        Eq.subst (motive := Nat.lt (Nat.mul k q)) (div_add_mod (succ a) k)
          (Nat.add_le_add_left remPos (Nat.mul k q))
      have upper : Nat.le q (Nat.div a k) := (le_div_iff_mul_le pos).mpr
        (Eq.subst (motive := fun t => Nat.le t a) (Nat.mul_comm k q) (le_of_succ_le_succ small))
      Nat.le_antisymm upper ((le_div_iff_mul_le pos).mpr (Nat.le.step (div_mul_le_self a k)))) h

theorem succ_div_of_mod_eq_zero {a b : Nat} (h : Eq (Nat.mod (Nat.add a (succ zero)) b) zero) :
    Eq (Nat.div (Nat.add a (succ zero)) b) (Nat.add (Nat.div a b) (succ zero)) :=
  Nat.casesOn (motive := fun b => Eq (Nat.mod (succ a) b) zero →
      Eq (Nat.div (succ a) b) (succ (Nat.div a b))) b
    (fun h => False.elim (succ_ne_zero a ((mod_zero (succ a)).symm.trans h)))
    (fun d h =>
      let k := succ d
      let q := Nat.div (succ a) k
      let prior := Nat.div a k
      have pos : Nat.lt zero k := succ_le_succ (zero_le d)
      have exactProd : Eq (Nat.mul q k) (succ a) :=
        (Nat.mul_comm q k).trans ((congrArg (fun r => Nat.add (Nat.mul k q) r) h.symm).trans (div_add_mod (succ a) k))
      have lower : Nat.lt prior q := (div_lt_iff_lt_mul pos).mpr
        (Eq.subst (motive := Nat.lt a) exactProd.symm (Nat.le_refl (succ a)))
      have blocked : Not (Nat.le (succ (succ prior)) q) := fun higher =>
        have productLe : Nat.le (Nat.mul (succ (succ prior)) k) (succ a) :=
          Eq.subst (motive := Nat.le (Nat.mul (succ (succ prior)) k)) exactProd (mul_le_mul_right k higher)
        have beyond : Nat.lt (Nat.mul (succ prior) k) (Nat.mul (succ (succ prior)) k) :=
          Eq.subst (motive := Nat.lt (Nat.mul (succ prior) k)) (succ_mul (succ prior) k).symm
            (Nat.add_le_add_left pos (Nat.mul (succ prior) k))
        Nat.lt_irrefl prior ((le_div_iff_mul_le pos).mpr (le_of_succ_le_succ (Nat.le_trans beyond productLe)))
      Nat.le_antisymm (le_of_succ_le_succ (Nat.lt_of_not_ge blocked)) lower) h

end Omega.Nat

public section
namespace Nat
export _root_.Omega.Nat (succ_div_of_mod_eq_zero succ_div_of_mod_ne_zero)
end Nat

namespace Omega.Nat

private theorem remainderParts (a z : Nat) :
    Eq (Nat.add (Nat.mod a z) (Nat.mul (Nat.div a z) z)) a :=
  (congrArg (Nat.add (Nat.mod a z)) (Nat.mul_comm (Nat.div a z) z)).trans (Nat.mod_add_div a z)

private theorem equalRemainders {x y z : Nat} :
    Iff (Eq (Nat.mod x z) (Nat.mod y z))
      (Exists fun m => Exists fun n => Eq (Nat.add x (Nat.mul m z)) (Nat.add y (Nat.mul n z))) :=
  Iff.intro (fun same =>
    let a := Nat.mul (Nat.div x z) z
    let b := Nat.mul (Nat.div y z) z
    Exists.intro (Nat.div y z) (Exists.intro (Nat.div x z)
      ((congrArg (fun t => Nat.add t b) (remainderParts x z).symm).trans
        ((Nat.add_right_comm (Nat.mod x z) a b).trans
          ((congrArg (fun t => Nat.add (Nat.add t b) a) same).trans
            (congrArg (fun t => Nat.add t a) (remainderParts y z)))))))
    (fun witnesses => witnesses.elim fun m inner => inner.elim fun n h =>
      (Nat.add_mul_mod_self_right x m z).symm.trans
        ((congrArg (fun t => Nat.mod t z) h).trans (Nat.add_mul_mod_self_right y n z)))

end Omega.Nat

port_proof Nat.mod_eq_mod_iff using Omega.Nat.equalRemainders

namespace Nat
export _root_.Omega.Nat (mod_eq_mod_iff)
end Nat

port_proof Nat.div_pos by_constructive_rules keeping_private_names with_pinned_visibility

namespace Nat
export _root_.Omega.Nat (div_pos)
end Nat

port_private_declaration Nat.base_induction._proof_1_1 using
  fun _ h _ neg => neg (Omega.Nat.lt_trans Omega.Nat.zero_lt_one h)
port_private_declaration Nat.base_induction._proof_1_2 using
  fun _ h _ le _ neg => neg (Omega.Nat.lt_of_lt_of_le (Omega.Nat.lt_trans Omega.Nat.zero_lt_one h) le)
port_proof Nat.base_induction by_constructive_rules keeping_private_names with_pinned_visibility

namespace Nat
export _root_.Omega.Nat (base_induction)
end Nat

private theorem dividedBelow {a b c : Nat} (h : Nat.lt a c) : Nat.lt (Nat.div a b) c :=
  Omega.Nat.lt_of_le_of_lt (Omega.Nat.div_le_self a b) h

private theorem divisionUpperBound {k x y : Nat} (h : Nat.lt 0 k) :
    Omega.Iff (Nat.le (Nat.div x k) y)
      (Nat.le x (Nat.sub (Nat.add (Nat.mul y k) k) 1)) :=
  have productBound : Omega.Iff (Nat.lt (Nat.div x k) (Nat.succ y))
      (Nat.lt x (Nat.add (Nat.mul y k) k)) :=
    Eq.subst (motive := fun t => Omega.Iff (Nat.lt (Nat.div x k) (Nat.succ y)) (Nat.lt x t))
      (Omega.Nat.succ_mul y k) (Omega.Nat.div_lt_iff_lt_mul h)
  Omega.Nat.lt_succ_iff.symm.trans
    (productBound.trans (Omega.Nat.le_sub_one_iff_lt (Omega.Nat.add_pos_right (Nat.mul y k) h)).symm)

port_proof Nat.div_lt_of_lt using dividedBelow
port_proof Nat.div_le_iff_le_mul using divisionUpperBound
port_proof Nat.div_mod_eq_div by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.div_mod_eq_mod_div_mod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.mod_mod_eq_mod_of_lt_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.mod_mod_eq_mod_mod_mod by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.mod_mod_eq_mod_mod_of_dvd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.mod_mod_of_dvd' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.mod_mod_eq_mod_mod_mod_of_dvd by_constructive_rules keeping_private_names with_pinned_visibility

namespace Nat
export _root_.Omega.Nat (div_le_iff_le_mul div_lt_of_lt div_mod_eq_div div_mod_eq_mod_div_mod mod_mod_eq_mod_of_lt_right
  mod_mod_eq_mod_mod_mod mod_mod_eq_mod_mod_of_dvd mod_mod_of_dvd' mod_mod_eq_mod_mod_mod_of_dvd)
end Nat

port_proof Nat.div_add_div_le_add_div by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.div_le_div_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.div_add_le_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.div_le_div by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.ext_div_mod by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Nat.ext_div_mod_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Nat.ext_div_mod_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Nat.succ_div_of_not_dvd from OmegaChecks.InitPort.Alternatives.NatOrder by_constructive_rules keeping_private_names
port_alternative_proof Nat.succ_div_of_dvd from OmegaChecks.InitPort.Alternatives.NatOrder by_constructive_rules keeping_private_names
port_alternative_proof Nat.succ_div from OmegaChecks.InitPort.Alternatives.NatOrder by_constructive_rules keeping_private_names

namespace Nat
export _root_.Omega.Nat (div_add_div_le_add_div div_add_le_right div_le_div div_le_div_left ext_div_mod ext_div_mod_iff succ_div succ_div_of_dvd succ_div_of_not_dvd)
end Nat
