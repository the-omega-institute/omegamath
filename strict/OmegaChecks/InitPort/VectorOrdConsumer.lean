module
prelude
public import OmegaInit.Data.Ord.Vector

namespace Omega

set_option checkBinderAnnotations false in
private theorem inferred {p : Prop} [proof : p] : p := proof

private example {α : Type u} {n : Nat} {cmp : α → α → Ordering} [Std.ReflCmp cmp] :
    Std.ReflCmp (Vector.compareLex cmp (n := n)) := inferred

private example {α : Type u} {n : Nat} [Ord α] [Std.ReflOrd α] :
    Std.ReflOrd (Vector α n) := inferred

private example {α : Type u} {n : Nat} {cmp : α → α → Ordering} [Std.LawfulEqCmp cmp] :
    Std.LawfulEqCmp (Vector.compareLex cmp (n := n)) := inferred

private example {α : Type u} {n : Nat} [Ord α] [Std.LawfulEqOrd α] :
    Std.LawfulEqOrd (Vector α n) := inferred

private example {α : Type u} {n : Nat} {cmp : α → α → Ordering} [BEq α] [Std.LawfulBEqCmp cmp] :
    Std.LawfulBEqCmp (Vector.compareLex cmp (n := n)) := inferred

private example {α : Type u} {n : Nat} [Ord α] [BEq α] [Std.LawfulBEqOrd α] :
    Std.LawfulBEqOrd (Vector α n) := inferred

private example {α : Type u} {n : Nat} {cmp : α → α → Ordering} [Std.OrientedCmp cmp] :
    Std.OrientedCmp (Vector.compareLex cmp (n := n)) := inferred

private example {α : Type u} {n : Nat} [Ord α] [Std.OrientedOrd α] :
    Std.OrientedOrd (Vector α n) := inferred

private example {α : Type u} {n : Nat} {cmp : α → α → Ordering} [Std.TransCmp cmp] :
    Std.TransCmp (Vector.compareLex cmp (n := n)) := inferred

private example {α : Type u} {n : Nat} [Ord α] [Std.TransOrd α] :
    Std.TransOrd (Vector α n) := inferred

private def comparePair (f : {n : Nat} → Vector Nat n → Vector Nat n → Ordering)
    (xs ys : List Nat) : Nat :=
  let a := xs.toArray
  let b := ys.toArray
  dite (Eq b.size a.size)
    (fun h => (f (Vector.mk a (Eq.refl _)) (Vector.mk b h)).ctorIdx) (fun _ => 3)

@[export omega_test_vector_ord]
public def vectorOrd (xs ys : List Nat) : Nat := comparePair Ord.compare xs ys

@[export omega_test_vector_reverse_ord]
public def vectorReverseOrd (xs ys : List Nat) : Nat :=
  comparePair (Vector.compareLex (fun a b => Ord.compare b a)) xs ys

@[extern "omega_test_counted_cmp"]
private opaque countedCompare (a b : Nat) : Ordering := Ord.compare a b

@[export omega_test_vector_counted_ord]
public def vectorCountedOrd (xs ys : List Nat) : Nat :=
  comparePair (Vector.compareLex countedCompare) xs ys

@[export omega_test_array_ord]
public def arrayOrd (xs ys : List Nat) : Nat :=
  (Array.compareLex Ord.compare xs.toArray ys.toArray).ctorIdx

end Omega
