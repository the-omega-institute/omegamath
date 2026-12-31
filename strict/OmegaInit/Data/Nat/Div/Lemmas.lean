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

port_private_declaration Nat.le_mul_iff_le_left._proof_1_1 using
  fun {z x y} pos neg =>
    have oneLe : Nat.le 1 (Nat.add (Nat.mul y z) z) :=
      Nat.le_trans (Omega.Nat.one_le_of_lt pos) (Nat.le_add_left z (Nat.mul y z))
    neg (Omega.Nat.add_le_add_iff_right.symm.trans
      (Omega.Nat.sub_le_sub_iff_right (n := Nat.add x z) oneLe).symm)
port_proof Nat.le_mul_iff_le_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.le_mul_iff_le_right by_constructive_rules keeping_private_names with_pinned_visibility

namespace Nat
export _root_.Omega.Nat (le_mul_iff_le_left le_mul_iff_le_right)
end Nat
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

namespace Omega.Nat

private theorem divisionEqualsIff {k x y : Nat} (pos : Nat.lt 0 k) :
    Iff (Eq (Nat.div x k) y)
      (And (Nat.le (Nat.mul y k) x) (Nat.le x (Nat.sub (Nat.add (Nat.mul y k) k) 1))) :=
  have endpoint : Eq (Nat.add (Nat.mul k y) (Nat.sub k 1)) (Nat.sub (Nat.add (Nat.mul y k) k) 1) :=
    (congrArg (fun n => Nat.add n (Nat.sub k 1)) (Nat.mul_comm k y)).trans
      (Omega.Nat.add_sub_assoc (Omega.Nat.one_le_of_lt pos) (Nat.mul y k)).symm
  have upper : Iff (Nat.le (Nat.div x k) y) (Nat.le x (Nat.sub (Nat.add (Nat.mul y k) k) 1)) :=
    Eq.subst (motive := fun n => Iff (Nat.le (Nat.div x k) y) (Nat.le x n))
      endpoint (Omega.Nat.div_le_iff_le_mul_add_pred pos)
  have lower : Iff (Nat.le y (Nat.div x k)) (Nat.le (Nat.mul y k) x) := Nat.le_div_iff_mul_le pos
  ⟨fun e => ⟨lower.mp (Nat.le_of_eq e.symm), upper.mp (Nat.le_of_eq e)⟩,
    fun bounds => Nat.le_antisymm (upper.mpr bounds.right) (lower.mpr bounds.left)⟩

end Omega.Nat

port_proof Nat.div_eq_iff using Omega.Nat.divisionEqualsIff

namespace Omega.Nat

private theorem ltOfZeroQuotient {k x : Nat} (pos : Nat.lt 0 k) (zero : Eq (Nat.div x k) 0) :
    Nat.lt x k :=
  have upper := ((Omega.Nat.div_eq_iff pos).mp zero).right
  have bound : Eq (Nat.sub (Nat.add (Nat.mul 0 k) k) 1) (Nat.sub k 1) :=
    congrArg (fun n => Nat.sub n 1) ((congrArg (fun n => Nat.add n k) (Nat.zero_mul k)).trans (Nat.zero_add k))
  (Omega.Nat.le_sub_one_iff_lt pos).mp (Eq.subst (motive := Nat.le x) bound upper)

private theorem quotientTimesDivisor {x k : Nat} :
    Eq (Nat.mul (Nat.div x k) k) (Nat.sub x (Nat.mod x k)) :=
  (Omega.Nat.sub_sub_self (Nat.div_mul_le_self x k)).symm.trans
    (congrArg (Nat.sub x) (Omega.Nat.mod_eq_sub_div_mul (x := x) (k := k)).symm)

end Omega.Nat

port_proof Nat.div_mul_self_eq_mod_sub_self using Omega.Nat.quotientTimesDivisor
port_proof Nat.mul_div_self_eq_mod_sub_self by_constructive_rules keeping_private_names with_pinned_visibility

namespace Omega.Nat

private theorem belowQuotientTimesDivisor {k x : Nat} (pos : Nat.lt 0 k) (fits : Nat.le k x) :
    Nat.lt (Nat.sub x k) (Nat.mul (Nat.div x k) k) :=
  Eq.subst (motive := Nat.lt (Nat.sub x k)) Omega.Nat.div_mul_self_eq_mod_sub_self.symm
    (Omega.Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Omega.Nat.mod_lt x pos) fits) (Omega.Nat.mod_lt x pos))

private theorem ltQuotientIff {k x y : Nat} (pos : Nat.lt 0 k) :
    Iff (Nat.lt x (Nat.div y k)) (Nat.lt (Nat.mul x k) (Nat.sub y (Nat.sub k 1))) :=
  have predPos : Eq (Nat.succ (Nat.sub k 1)) k := Omega.Nat.sub_one_add_one (Nat.ne_of_gt pos)
  have product : Eq (Nat.mul (Nat.succ x) k) (Nat.succ (Nat.add (Nat.mul x k) (Nat.sub k 1))) :=
    (Nat.succ_mul x k).trans
      (Eq.subst (motive := fun n => Eq (Nat.add (Nat.mul x k) n) (Nat.succ (Nat.add (Nat.mul x k) (Nat.sub k 1))))
        predPos (Nat.add_succ (Nat.mul x k) (Nat.sub k 1)))
  have bounds : Iff (Nat.le (Nat.mul (Nat.succ x) k) y) (Nat.lt (Nat.add (Nat.mul x k) (Nat.sub k 1)) y) :=
    Eq.subst (motive := fun n => Iff (Nat.le n y) (Nat.lt (Nat.add (Nat.mul x k) (Nat.sub k 1)) y))
      product.symm Omega.Nat.succ_le_iff
  Omega.Nat.succ_le_iff.symm.trans
    ((Omega.Nat.le_div_iff_mul_le pos).trans (bounds.trans Omega.Nat.lt_sub_iff_add_lt.symm))

private theorem carryQuotient {r c : Nat} (pos : Nat.lt 0 c) (small : Nat.lt r (Nat.add c c)) :
    Eq (Nat.div r c) (@ite Nat (Nat.le c r) (Nat.decLe c r) 1 0) :=
  (Nat.lt_or_ge r c).elim
    (fun lt => (Nat.div_eq_of_lt lt).trans (ite_eq_right (h := Nat.decLe c r) (Nat.not_le_of_lt lt)).symm)
    (fun le =>
      have low : Nat.le (Nat.mul 1 c) r := Eq.subst (motive := fun n => Nat.le n r) (Nat.one_mul c).symm le
      have high : Nat.lt r (Nat.add (Nat.mul 1 c) c) :=
        Eq.subst (motive := Nat.lt r) (congrArg (fun n => Nat.add n c) (Nat.one_mul c)).symm small
      have top := (Omega.Nat.le_sub_one_iff_lt (Omega.Nat.add_pos_right (Nat.mul 1 c) pos)).mpr high
      ((Omega.Nat.div_eq_iff pos).mpr ⟨low, top⟩).trans (ite_eq_left (h := Nat.decLe c r) le).symm)

private theorem divisionOfSum {a b c : Nat} (pos : Nat.lt 0 c) :
    Eq (Nat.div (Nat.add a b) c)
      (Nat.add (Nat.add (Nat.div a c) (Nat.div b c))
        (@ite Nat (Nat.le c (Nat.add (Nat.mod a c) (Nat.mod b c))) (Nat.decLe c (Nat.add (Nat.mod a c) (Nat.mod b c))) 1 0)) :=
  let qa := Nat.div a c
  let qb := Nat.div b c
  let r := Nat.add (Nat.mod a c) (Nat.mod b c)
  have parts : Eq (Nat.add a b) (Nat.add (Nat.mul c (Nat.add qa qb)) r) :=
    (congr (congrArg Nat.add (Nat.div_add_mod a c).symm) (Nat.div_add_mod b c).symm).trans
      ((Omega.Nat.add_add_add_comm (Nat.mul c qa) (Nat.mod a c) (Nat.mul c qb) (Nat.mod b c)).trans
        (congrArg (fun n => Nat.add n r) (Nat.mul_add c qa qb).symm))
  ((congrArg (fun n => Nat.div n c) parts).trans (Omega.Nat.mul_add_div pos (Nat.add qa qb) r)).trans
    (congrArg (Nat.add (Nat.add qa qb)) (carryQuotient pos (Nat.add_lt_add (Nat.mod_lt a pos) (Nat.mod_lt b pos))))

end Omega.Nat

port_proof Nat.lt_of_div_eq_zero using Omega.Nat.ltOfZeroQuotient
port_proof Nat.div_eq_zero_iff_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Nat.lt_div_mul_self using Omega.Nat.belowQuotientTimesDivisor
port_proof Nat.lt_div_iff_mul_lt using Omega.Nat.ltQuotientIff
port_proof Nat.add_div using Omega.Nat.divisionOfSum

namespace Nat
export _root_.Omega.Nat (add_div div_eq_iff lt_of_div_eq_zero div_eq_zero_iff_lt div_mul_self_eq_mod_sub_self
  mul_div_self_eq_mod_sub_self lt_div_mul_self lt_div_iff_mul_lt)
end Nat

namespace Omega.Nat

private theorem remainderSumUpper (a b : Nat) {c : Nat} (pos : Nat.lt 0 c) :
    Nat.lt (Nat.add (Nat.mod a c) (Nat.mod b c)) (Nat.sub (Nat.mul 2 c) 1) :=
  have step : Nat.lt (Nat.add (Nat.add (Nat.mod a c) (Nat.mod b c)) 1) (Nat.add c c) :=
    Eq.subst (motive := fun n => Nat.lt n (Nat.add c c))
      (Nat.add_right_comm (Nat.mod a c) (Nat.mod b c) 1).symm
      (Nat.add_lt_add_of_le_of_lt (Nat.mod_lt a pos) (Nat.mod_lt b pos))
  Omega.Nat.lt_sub_iff_add_lt.mpr (Eq.subst (motive := Nat.lt _) (Nat.two_mul c).symm step)

private theorem remainderSum {a b c : Nat} :
    let r := Nat.add (Nat.mod a c) (Nat.mod b c)
    Eq r (Nat.add (Nat.mod (Nat.add a b) c) (@ite Nat (Nat.lt r c) (Nat.decLt r c) 0 c)) :=
  let r := Nat.add (Nat.mod a c) (Nat.mod b c)
  have reduced : Eq (Nat.mod (Nat.add a b) c) (Nat.mod r c) := Nat.add_mod a b c
  (Nat.lt_or_ge r c).elim
    (fun small =>
      (Nat.add_zero r).symm.trans
        (congr (congrArg Nat.add (reduced.trans (Nat.mod_eq_of_lt small)).symm)
          (ite_eq_left (h := Nat.decLt r c) small).symm))
    (fun fits =>
      have alreadyReduced : Eq (Nat.mod (Nat.sub r c) c) (Nat.sub r c) :=
        (Nat.eq_zero_or_pos c).elim
          (fun z =>
            Eq.subst (motive := fun n => Eq (Nat.mod (Nat.sub r n) n) (Nat.sub r n))
              z.symm (Nat.mod_zero (Nat.sub r 0)))
          (fun pos =>
            Nat.mod_eq_of_lt
              (Omega.Nat.sub_lt_left_of_lt_add fits (Nat.add_lt_add (Nat.mod_lt a pos) (Nat.mod_lt b pos))))
      have rem := (reduced.trans (Omega.Nat.mod_eq_sub_mod fits)).trans alreadyReduced
      (Nat.sub_add_cancel fits).symm.trans
        (congr (congrArg Nat.add rem.symm)
          (ite_eq_right (h := Nat.decLt r c) (Nat.not_lt_of_le fits)).symm))

end Omega.Nat

port_proof Nat.mod_add_mod_lt using Omega.Nat.remainderSumUpper

port_proof Nat.mod_add_mod_eq using Omega.Nat.remainderSum

namespace Omega.Nat

private theorem remainderSumBelowDivisor {c a b : Nat} (pos : Nat.lt 0 c)
    (last : Eq (Nat.mod (Nat.add a b) c) (Nat.sub c 1)) :
    Nat.lt (Nat.add (Nat.mod a c) (Nat.mod b c)) c :=
  let r := Nat.add (Nat.mod a c) (Nat.mod b c)
  (Nat.lt_or_ge r c).elim (fun small => small) (fun fits =>
    have endpoint : Eq (Nat.sub (Nat.mul 2 c) 1) (Nat.add (Nat.sub c 1) c) :=
      (congrArg (fun n => Nat.sub n 1) (Nat.two_mul c)).trans
        ((Nat.add_sub_assoc (Omega.Nat.one_le_of_lt pos) c).trans (Nat.add_comm c (Nat.sub c 1)))
    have sum : Eq r (Nat.add (Nat.sub c 1) c) :=
      Omega.Nat.mod_add_mod_eq.trans
        (congr (congrArg Nat.add last) (ite_eq_right (h := Nat.decLt r c) (Nat.not_lt_of_le fits)))
    False.elim (Nat.lt_irrefl r
      (Eq.subst (motive := Nat.lt r) (endpoint.trans sum.symm) (Omega.Nat.mod_add_mod_lt a b pos))))

end Omega.Nat

port_proof Nat.mod_add_mod_lt_of_add_mod_eq_sub_one using Omega.Nat.remainderSumBelowDivisor

namespace Omega.Nat

private theorem divisionOfDvdSumSucc {c a b : Nat} (dvd : Omega.Dvd.dvd c (Nat.succ (Nat.add a b))) :
    Eq (Nat.div (Nat.add a b) c) (Nat.add (Nat.div a c) (Nat.div b c)) :=
  let r := Nat.add (Nat.mod a c) (Nat.mod b c)
  have pos : Nat.lt 0 c := (Nat.eq_zero_or_pos c).elim
    (fun z => False.elim (Nat.succ_ne_zero (Nat.add a b)
      (Omega.Nat.zero_dvd.mp (Eq.subst (motive := fun n => Omega.Dvd.dvd n (Nat.succ (Nat.add a b))) z dvd))))
    (fun positive => positive)
  have last := (Omega.Nat.mod_eq_sub_iff Nat.zero_lt_one (Omega.Nat.one_le_of_lt pos)).mpr dvd
  have small := Omega.Nat.mod_add_mod_lt_of_add_mod_eq_sub_one pos last
  (Omega.Nat.add_div pos).trans
    ((congrArg (Nat.add (Nat.add (Nat.div a c) (Nat.div b c)))
      (ite_eq_right (h := Nat.decLe c r) (Nat.not_le_of_lt small))).trans (Nat.add_zero _))

end Omega.Nat

port_proof Nat.add_div_of_dvd_add_add_one using Omega.Nat.divisionOfDvdSumSucc

namespace Nat
export _root_.Omega.Nat (add_div_of_dvd_add_add_one mod_add_mod_eq mod_add_mod_lt mod_add_mod_lt_of_add_mod_eq_sub_one)
end Nat
