/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import Init
import OmegaBuild.Commands

compile_only_with_mathlib

/-! Omega original.

Binary word factorization by right-to-left insertion, following Algorithm 1
of Charlier, Philibert and Stipulanti, Nyldon words (arXiv:1804.09735v2).
The merge step consumes a prefix of the previous factors without changing the letters.
-/

set_option autoImplicit false

@[expose] public section

namespace Omega.BinaryWords

abbrev Word := List (Fin 2)
def lexLess : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true else if b < a then false else lexLess as bs

def push (w : Word) : List Word → List Word
  | [] => [w]
  | x :: xs => if lexLess x w then push (w ++ x) xs else w :: x :: xs

def nf : Word → List Word
  | [] => []
  | a :: as => push [a] (nf as)

theorem push_preserves_prefix (w : Word) (fs : List Word) :
    ∃ s rs, push w fs = (w ++ s) :: rs := by
  induction fs generalizing w with
  | nil => exact ⟨[], [], by simp [push]⟩
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · obtain ⟨s, rs, e⟩ := ih (w ++ x)
      exact ⟨x ++ s, rs, by simpa [push, h, List.append_assoc] using e⟩
    · exact ⟨[], x :: xs, by simp [push, h]⟩

theorem push_flatten (w : Word) (fs : List Word) :
    (push w fs).flatten = w ++ fs.flatten := by
  induction fs generalizing w with
  | nil => simp [push]
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · simp [push, h, ih, List.append_assoc]
    · simp [push, h]

theorem nf_flatten (w : Word) : (nf w).flatten = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [nf, push_flatten, ih]

theorem push_partition (w : Word) (fs : List Word) :
    ∃ pre suffix : List Word, fs = pre ++ suffix ∧
      push w fs = (w ++ pre.flatten) :: suffix ∧
      push w pre = [w ++ pre.flatten] := by
  induction fs generalizing w with
  | nil => exact ⟨[], [], by simp [push]⟩
  | cons x xs ih =>
    by_cases h : lexLess x w = true
    · obtain ⟨p, s, e, e₁, e₂⟩ := ih (w ++ x)
      exact ⟨x :: p, s, by simp [e], by simpa [push, h, List.append_assoc] using e₁,
        by simpa [push, h, List.append_assoc] using e₂⟩
    · exact ⟨[], x :: xs, by simp [push, h]⟩

end Omega.BinaryWords
