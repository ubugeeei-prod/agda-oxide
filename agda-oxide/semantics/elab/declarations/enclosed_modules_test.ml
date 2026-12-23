let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that modules qualify and parameterise their contents"
    (fun () ->
      accepts
        {|
module Outer where
  module Inner where
    x : ℕ
    x = 1
  y : ℕ
  y = Inner.x
a : Outer.Inner.x + Outer.y ≡ 2
a = refl
open Outer
open Inner
b : x + y ≡ 2
b = refl
module With (n : ℕ) where
  add : ℕ → ℕ
  add m = m + n
c : With.add 2 3 ≡ 5
c = refl
|};
      rejects "module M where\n  x : ℕ\n  x = 1\ny : ℕ\ny = x\n"
        "not in scope: x";
      rejects "open Missing\n" "no module Missing in scope";
      rejects "module M where\n  x : ℕ\ny : ℕ\ny = 0\n"
        "missing definition of x");
  it "should ensure that private names stay inside their module" (fun () ->
      accepts
        {|
module M where
  private
    hidden : ℕ
    hidden = 1
  shown : ℕ
  shown = hidden
a : M.shown ≡ 1
a = refl
|};
      rejects
        {|
module M where
  private
    hidden : ℕ
    hidden = 1
a : ℕ
a = M.hidden
|}
        "not in scope");
  it "should carry parent and member privacy into the module exports" (fun () ->
      let parent =
        {|
module Parent where
  private
    f : ℕ → ℕ
    f n = hidden
      module Internal where
        private
          hidden : ℕ
          hidden = n

        shown : ℕ
        shown = hidden

  module Public = Internal 3
|}
      in
      accepts (parent ^ "test : Parent.Public.shown ≡ 3\ntest = refl\n");
      rejects
        (parent ^ "test : ℕ\ntest = Parent.Internal.shown 3\n")
        "not in scope: Parent.Internal.shown";
      rejects
        (parent ^ "test : ℕ\ntest = Parent.Public.hidden\n")
        "not in scope: Parent.Public.hidden")
