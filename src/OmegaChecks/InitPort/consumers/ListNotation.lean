module
prelude
public import OmegaInit.NotationExtra
public import OmegaInit.Data.List.Basic

namespace ListNotationConsumer

public theorem empty {α : Type} : Omega.Eq ([] : Omega.List α) Omega.List.nil := Omega.rfl
public theorem singleton (x : α) : Omega.Eq [x,] (Omega.List.cons x .nil) := Omega.rfl

public theorem nonemptyTail (x y : α) (xs : Omega.List α) :
    Omega.Eq %[x,y|xs] (Omega.List.cons x (Omega.List.cons y xs)) := Omega.rfl

public theorem longTail (x y : α) (xs : Omega.List α) :
    Omega.Eq %[x,y,x,y,x,y,x,y|xs]
      (Omega.List.cons x (Omega.List.cons y (Omega.List.cons x (Omega.List.cons y
        (Omega.List.cons x (Omega.List.cons y (Omega.List.cons x (Omega.List.cons y xs)))))))) := Omega.rfl

public theorem inferredNumerals : Omega.Eq (Omega.List.length [1, 2, 3]) 3 := Omega.rfl

public def firstOfPair (fallback : α) : Omega.List α → α
  | [x, _] => x
  | _ => fallback

public theorem pairPattern (x y : α) : Omega.Eq (firstOfPair y [x,y]) x := Omega.rfl
public theorem shortPattern (x y : α) : Omega.Eq (firstOfPair y [x]) y := Omega.rfl

end ListNotationConsumer
