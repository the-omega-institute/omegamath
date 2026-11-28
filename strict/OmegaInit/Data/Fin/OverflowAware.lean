/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Fin.Basic
import OmegaInit.Data.Fin.Lemmas

port_definition Fin.addNat? with_native_code
port_proof Fin.addNat?.eq_1 by_reflexivity
port_proof Fin.addNat?_eq_dite by_reflexivity
port_proof Fin.addNat?_eq_dif by_reflexivity

namespace Omega.Fin

public theorem addNat?_eq_some {n m : Nat} {i : Fin n} (h : Nat.lt (Nat.add i.val m) n) :
    Eq (i.addNat? m) (Option.some (Fin.mk (Nat.add i.val m) h)) :=
  dite_eq_left (h := Nat.decLt (Nat.add i.val m) n) h

private theorem overflow {n m : Nat} {i : Fin n} (h : Not (Nat.lt (Nat.add i.val m) n)) :
    Eq (i.addNat? m) Option.none :=
  dite_eq_right (h := Nat.decLt (Nat.add i.val m) n) h

private theorem noneSome {α : Type u} {x : α} (h : Eq (@Option.none α) (Option.some x)) : False :=
  Eq.mp (congrArg (fun o => Option.rec (motive := fun _ => Prop) True (fun _ => False) o) h) True.intro

public theorem addNat?_eq_some_iff {n m : Nat} {j i : Fin n} :
    Iff (Eq (i.addNat? m) (Option.some j))
      (And (Nat.lt (Nat.add i.val m) n) (Eq j.val (Nat.add i.val m))) :=
  Iff.intro (fun eq => Decidable.byCases (dec := Nat.decLt (Nat.add i.val m) n)
    (fun h => And.intro h (Fin.val_eq_of_eq (Option.some.inj ((addNat?_eq_some h).symm.trans eq)).symm))
    (fun h => False.elim (noneSome ((overflow h).symm.trans eq))))
    (fun h => (addNat?_eq_some h.left).trans (congrArg Option.some (Fin.ext h.right.symm)))

public theorem addNat?_zero {n : Nat} {i : Fin n} : Eq (i.addNat? 0) (Option.some i) :=
  addNat?_eq_some (n := n) (m := Nat.zero) (i := i) i.isLt

end Omega.Fin

port_proof Fin.addNat?_eq_none_iff by_constructive_casts
