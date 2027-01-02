/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.Vector.Basic
public import OmegaInit.Data.Ord.Basic
import OmegaInit.Data.Nat.Div.Lemmas
import OmegaInit.Data.Nat.MinMax

port_proof Vector.swap.congr_simp by_constructive_casts

port_definition Array.qpartition._auto_1 with_meta_code with_pinned_visibility
port_definition Array.qpartition._auto_3 with_meta_code with_pinned_visibility
port_definition Array.qpartition._auto_5 with_meta_code with_pinned_visibility
port_private_declaration Array.qpartition._auto_2
port_private_declaration Array.qpartition._auto_4
port_private_declaration Array.qpartition._auto_6

namespace Omega.Array.qpartition.loop._unary

private theorem _proof_1 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (_ : Nat) (k : Nat) (h : Nat.lt k hi) :
    Nat.lt k n := Nat.lt_trans h hhi
private theorem _proof_2 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (i k : Nat) (ik : Nat.le i k)
    (h : Nat.lt k hi) : Nat.lt i n := Nat.lt_of_le_of_lt ik (Nat.lt_trans h hhi)
private theorem _proof_3 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (_ : Nat) (k : Nat) (h : Nat.lt k hi) :
    Nat.lt k n := Nat.lt_trans h hhi
private theorem _proof_4 {_ : Nat} (lo : Nat) (_ : Nat) (i : Nat) (_ : Nat) (ilo : Nat.le lo i) : Nat.le lo i.succ := Nat.le.step ilo
private theorem _proof_5 {_ : Nat} (_ _ : Nat) (i k : Nat) (ik : Nat.le i k) : Nat.le i.succ k.succ := Nat.succ_le_succ ik
private theorem _proof_6 {_ : Nat} (_ : Nat) (hi : Nat) (_ : Nat) (k : Nat) (h : Nat.lt k hi) : Nat.le k.succ hi := h
private theorem _proof_7 {α : Type u} {n : Nat} (lo hi : Nat) (_ : Nat.lt hi n) (_ : Vector α n) (i k : Nat)
    (_ : Nat.le lo i) (_ : Nat.le i k) (_ : Nat.le k hi) (h : Nat.lt k hi) :
    Nat.lt (Nat.sub hi k.succ) (Nat.sub hi k) := Nat.sub_succ_lt_self _ _ h
private theorem _proof_8 {_ : Nat} (_ _ : Nat) (i k : Nat) (ik : Nat.le i k) : Nat.le i k.succ := Nat.le.step ik
private theorem _proof_9 {_ : Nat} (_ : Nat) (hi : Nat) (_ : Nat) (k : Nat) (h : Nat.lt k hi) : Nat.le k.succ hi := h
private theorem _proof_10 {α : Type u} {n : Nat} (lo hi : Nat) (_ : Vector α n) (i k : Nat)
    (_ : Nat.le lo i) (_ : Nat.le i k) (_ : Nat.le k hi) (h : Nat.lt k hi) :
    Nat.lt (Nat.sub hi k.succ) (Nat.sub hi k) := Nat.sub_succ_lt_self _ _ h
private theorem _proof_11 {n : Nat} (lo hi i k : Nat) (ilo : Nat.le lo i) (ik : Nat.le i k)
    (w : Nat.le k hi) (_ : Not (Nat.lt k hi)) : And (Nat.le lo i) (Nat.le i hi) := ⟨ilo, Nat.le_trans ik w⟩
private theorem _proof_12 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (i k : Nat) (ik : Nat.le i k)
    (w : Nat.le k hi) (_ : Not (Nat.lt k hi)) : Nat.lt i n := Nat.lt_of_le_of_lt (Nat.le_trans ik w) hhi

end Omega.Array.qpartition.loop._unary

port_private_declaration Array.qpartition.loop._unary keeping_private_names
port_private_declaration Array.qpartition.loop keeping_private_names

namespace Omega.Array.qpartition

private theorem _proof_1 {n : Nat} (lo hi : Nat) (hlo : Nat.lt lo n) (hhi : Nat.lt hi n) :
    Nat.lt (Nat.div (Nat.add lo hi) 2) n :=
  (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr ((Nat.mul_two n).symm ▸
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlo hi) (Nat.add_le_add_left (Nat.le_of_lt hhi) n))
private theorem _proof_2 {_ : Nat} (lo : Nat) (_ : Nat) : Nat.le lo lo := Nat.le_refl _

end Omega.Array.qpartition

port_definition Array.qpartition with_native_code keeping_private_names with_pinned_visibility
port_proof Array.qpartition.congr_simp by_constructive_casts
port_congr_kinds Array.qpartition.congr_simp
port_congr_kinds Vector.swap.congr_simp

port_definition Array.qsort._auto_1 with_meta_code with_pinned_visibility
port_private_declaration Array.qsort._auto_2
port_private_declaration Array.qsort._auto_4
port_private_declaration Array.qsort._auto_6
port_private_declaration Array.qsort.match_8 keeping_private_names
port_private_declaration Array.qsort.sort._unary._proof_1

namespace Omega.Array.qsort.sort._unary

private theorem _proof_2 {_ : Nat} (lo hi mid : Nat) (hmid : And (Nat.le lo mid) (Nat.le mid hi)) :
    Nat.le lo mid := hmid.left
private theorem _proof_3 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (mid : Nat) (h₂ : Not (Nat.le hi mid)) :
    Nat.lt mid n := Nat.lt_trans (Nat.lt_of_not_ge h₂) hhi
private theorem _proof_4 {α : Type u} {n : Nat} (_ : Vector α n) (lo hi : Nat) (_ : Nat.le lo hi)
    (_ : Nat.lt lo n) (_ : Nat.lt hi n) (mid : Nat) (hmid : And (Nat.le lo mid) (Nat.le mid hi))
    (as : Vector α n) (h₂ : Not (Nat.le hi mid)) :
    Prod.Lex Nat.lt Nat.lt (Prod.mk mid (Nat.sub mid lo)) (Prod.mk hi (Nat.sub hi lo)) :=
  Prod.Lex.left _ _ (Nat.lt_of_not_ge h₂)
private theorem _proof_5 {_ : Nat} (_ : Nat) (hi mid : Nat) (h₂ : Not (Nat.le hi mid)) : Nat.le mid.succ hi :=
  Nat.lt_of_not_ge h₂
private theorem _proof_6 {n : Nat} (_ : Nat) (hi : Nat) (hhi : Nat.lt hi n) (mid : Nat) (h₂ : Not (Nat.le hi mid)) :
    Nat.lt mid.succ n := Nat.lt_of_le_of_lt (Nat.lt_of_not_ge h₂) hhi

private theorem _proof_8 {α : Type u} {n : Nat} (as : Vector α n) (lo hi : Nat) (w : Nat.le lo hi)
    (hlo : Nat.lt lo n) (hhi : Nat.lt hi n)
    (_ : (y : PSigma (fun _ : Vector α n => PSigma (fun lo : Nat => PSigma (fun hi : Nat =>
          PSigma (fun _ : Nat.le lo hi => PSigma (fun _ : Nat.lt lo n => Nat.lt hi n)))))) →
      Prod.Lex Nat.lt Nat.lt
        (PSigma.casesOn y (fun _ t => PSigma.casesOn t (fun lo t => PSigma.casesOn t (fun hi t =>
          PSigma.casesOn t (fun _ t => PSigma.casesOn t (fun _ _ => Prod.mk hi (Nat.sub hi lo)))))))
        (Prod.mk hi (Nat.sub hi lo)) → Vector α n)
    (h₁ : Nat.lt lo hi) (mid : Nat) (hmid : And (Nat.le lo mid) (Nat.le mid hi)) (_ : Vector α n)
    (_ : Not (Nat.le hi mid)) :
    Prod.Lex Nat.lt Nat.lt (Prod.mk hi (Nat.sub hi mid.succ)) (Prod.mk hi (Nat.sub hi lo)) :=
  Prod.Lex.right hi (Nat.sub_lt_sub_left h₁ (Nat.succ_le_succ hmid.left))

end Omega.Array.qsort.sort._unary

port_private_declaration Array.qsort.sort._unary keeping_private_names
port_private_declaration Array.qsort.sort keeping_private_names

namespace Omega.Array.qsort

private theorem _proof_1 {α : Type u} (as : Array α) (lo hi : Nat) :
    Nat.le (Nat.min lo (Nat.sub as.size 1))
      (Nat.max (Nat.min lo (Nat.sub as.size 1)) (Nat.min hi (Nat.sub as.size 1))) := Nat.le_max_left _ _
private theorem _proof_2 {α : Type u} (as : Array α) (lo : Nat) (h : Not (Eq as.size 0)) :
    Nat.lt (Nat.min lo (Nat.sub as.size 1)) as.size := Nat.lt_of_le_of_lt (Nat.min_le_right ..) (Nat.sub_one_lt h)
private theorem _proof_3 {α : Type u} (as : Array α) (lo hi : Nat) (h : Not (Eq as.size 0)) :
    Nat.lt (Nat.max (Nat.min lo (Nat.sub as.size 1)) (Nat.min hi (Nat.sub as.size 1))) as.size :=
  Nat.max_lt.mpr ⟨_proof_2 as lo h, _proof_2 as hi h⟩

end Omega.Array.qsort

port_definition Array.qsort with_native_code keeping_private_names with_pinned_visibility
port_definition Array.qsortOrd with_native_code with_pinned_visibility
