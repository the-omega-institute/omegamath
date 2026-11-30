module
prelude
import OmegaInit.Data.Array.Perm

open Omega
section
open scoped Omega.Array

example {α : Type u} (xs : Omega.Array α) : xs ~ xs := Omega.Array.Perm.refl xs
example {α : Type u} {xs ys : Omega.Array α} (h : xs ~ ys) : ys ~ xs := Omega.Array.Perm.symm h
example {α : Type u} {xs ys zs : Omega.Array α} (a : xs ~ ys) (b : ys ~ zs) : xs ~ zs :=
  Omega.Trans.trans a b

variable {α : Type u} (xs ys : Omega.Array α)
#check Omega.Array.Perm xs ys
end

variable {α : Type u} (xs ys : Omega.Array α)
#check Omega.Array.Perm xs ys
