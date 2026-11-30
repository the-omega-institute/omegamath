module
prelude
public import OmegaInit.Data.Slice.Operations
public import OmegaInit.Data.String.Iter.Basic
public import OmegaInit.Data.String.Iter.Intercalate
public import OmegaInit.Data.Array.Perm

/-! Finite slice collectors, string folds and scoped array permutation on both backends. -/

public section
namespace OmegaChecks.Portable.FiniteCollectors

open Omega
open scoped Omega.Array

def sliceList {γ : Type u} {α β : Type v} [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] := Std.Slice._finiteToList s

def sliceArray {γ : Type u} {α β : Type v} [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] := Std.Slice._finiteToArray s

def sliceReverse {γ : Type u} {α β : Type v} [Std.ToIterator (Std.Slice γ) Id α β] [Std.Iterator α Id β]
    (s : Std.Slice γ) [Std.Iterators.Finite α Id] := Std.Slice._finiteToListRev s

def stringList {α β : Type} [Std.Iterator α Id β] [ToString β] (it : Std.Iter (α := α) β)
    [Std.Iterators.Finite α Id] := Std.Iter._finiteToStringList it

def stringArray {α β : Type} [Std.Iterator α Id β] [ToString β] (it : Std.Iter (α := α) β)
    [Std.Iterators.Finite α Id] := Std.Iter._finiteToStringArray it

def joined {α β : Type} [Std.Iterator α Id β] [ToString β] (it : Std.Iter (α := α) β)
    [Std.Iterators.Finite α Id] := Std.Iter._finiteJoinString it

def intercalated {α β : Type} [Std.Iterator α Id β] [ToString β] (s : String.Slice) (it : Std.Iter (α := α) β)
    [Std.Iterators.Finite α Id] := Std.Iter._finiteIntercalateString s it

def arrayPermutation (a b : Array Nat) := a ~ b
end OmegaChecks.Portable.FiniteCollectors
