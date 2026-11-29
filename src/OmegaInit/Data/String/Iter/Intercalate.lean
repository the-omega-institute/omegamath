module
public import Init.Data.String.Iter.Intercalate
public import OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap
public import OmegaInit.Data.String.Basic

/-! Namespace aliases to the pinned public interface. -/
public section

namespace Omega.Std.Iter
public abbrev _finiteJoinString {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (it : _root_.Std.Iter (α := α) β) [_root_.Std.Iterators.Finite α Id] : String :=
  _root_.Std.Iter.joinString it
public abbrev _finiteIntercalateString {α β : Type} [_root_.Std.Iterator α Id β] [ToString β]
    (s : String.Slice) (it : _root_.Std.Iter (α := α) β)
    [_root_.Std.Iterators.Finite α Id] : String :=
  _root_.Std.Iter.intercalateString s it
end Omega.Std.Iter
