import OmegaInit.Grind.Ext

example (x y : Omega.Prod Nat Bool) (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y := by
  grind only

example {p : Nat → Prop} (x y : Omega.Subtype p) (h : x.val = y.val) : x = y := by
  grind only

example (x y : Omega.Sigma (fun _ : Nat => Bool)) (h : x.fst = y.fst) (k : x.snd = y.snd) :
    x = y := by grind only

example (x y : Omega.PSigma (fun _ : Nat => Bool)) (h : x.fst = y.fst) (k : x.snd = y.snd) :
    x = y := by grind only

example (x y : Omega.Prod Nat Bool) (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y := by
  ext1 <;> assumption
