let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should scope telescope module aliases over later parameters and the body"
    (fun () ->
      let source access arg =
        Printf.sprintf
          {|module Def (A : Set) where
  T : Set
  T = A
module Use (A : Set) (let %smodule D = Def %s) (x : D.T) where
  get : D.T
  get = x
|}
          access arg
      in
      List.iter
        (fun access ->
          let valid = source access "A" in
          accepts (valid ^ "test : Use.get ℕ 5 ≡ 5\ntest = refl\n");
          rejects
            (valid ^ "leak : Set\nleak = Use.D.T\n")
            "not in scope: Use.D.T";
          rejects (valid ^ "leak : Set\nleak = D.T\n") "not in scope: D.T";
          rejects (source access "Set") "Set₁ !=< Set")
        [ ""; "private " ]);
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
  it "should ensure that a module can be given another name" (fun () ->
      let m =
        "module M where\n\
        \  x : ℕ\n\
        \  x = 1\n\
        \  y : ℕ\n\
        \  y = 2\n\
        \  module Inner where\n\
        \    z : ℕ\n\
        \    z = 3\n"
      in
      accepts
        (m
       ^ {|
module N = M renaming (x to one) hiding (y)
a : N.one ≡ 1
a = refl
b : N.Inner.z ≡ 3
b = refl
open module O = M using (y)
c : y + O.y ≡ 4
c = refl
module P = M.Inner
d : P.z ≡ 3
d = refl
|}
        );
      rejects
        (m ^ "module N = M hiding (y)\na : ℕ\na = N.y\n")
        "not in scope: N.y";
      rejects (m ^ "module N = Missing\n") "no module Missing in scope";
      (* A new module may take parameters of its own, which the arguments may
     mention; what it holds takes them first. *)
      accepts
        {|
module M (n : ℕ) where
  x : ℕ
  x = n
module N (k : ℕ) = M (suc k)
a : N.x 2 ≡ 3
a = refl
record R : Set where
  field
    get : ℕ
  next : ℕ
  next = suc get
module Again (r : R) = R r
b : Again.next (record { get = 1 }) ≡ 2
b = refl
|});
  it "should filter an opening without filtering its qualified alias" (fun () ->
      let definitions =
        {|
module M (n : ℕ) where
  value : ℕ
  value = n
  next : ℕ
  next = suc n

module Outer where
  open module Applied = M 2 public using () renaming (value to selected)
|}
      in
      accepts
        (definitions
       ^ {|
qualified : Outer.Applied.next ≡ 3
qualified = refl
original : Outer.Applied.value ≡ 2
original = refl
exported : Outer.selected ≡ 2
exported = refl
|}
        );
      rejects
        (definitions ^ "bad : ℕ\nbad = Outer.next\n")
        "not in scope: Outer.next";
      rejects
        (definitions ^ "bad : ℕ\nbad = Outer.Applied.selected\n")
        "not in scope: Outer.Applied.selected";
      accepts
        {|
module M (n : ℕ) where
  next : ℕ
  next = suc n

private
  open module Applied = M 4 using ()

local : Applied.next ≡ 5
local = refl
|});
  it "should ensure that a module may be opened in a telescope" (fun () ->
      let definitions =
        {|
module Definitions (A : Set) (x : A) where
  Self : Set
  Self = x ≡ x
  twice : A → A
  twice y = y
|}
      in
      (* What it brings into scope is known to the parameters after it and to
     the body, *)
      accepts
        (definitions
       ^ {|
module Use (A : Set) (x : A) (open Definitions A x) (p : Self) where
  it : Self
  it = p
  again : A
  again = twice x
t : Use.it ℕ 3 refl ≡ refl
t = refl
u : Use.again ℕ 3 refl ≡ 3
u = refl
|}
        );
      (* and is not among what the module exports. *)
      rejects
        (definitions
       ^ {|
module Use (A : Set) (x : A) (open Definitions A x) (p : Self) where
  it : Self
  it = p
leak : Set
leak = Use.Self ℕ 3 refl
|}
        )
        "not in scope: Use.Self";
      rejects "f : (open M) → ℕ\nf = 0\n" "no module M in scope");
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
  it "should ensure that a definition cannot reuse the name of a bound variable"
    (fun () ->
      rejects "f : ℕ → ℕ\nf n = n\n  where\n  n : ℕ\n  n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = m\n  where\n  m = n\n  n = 7\n"
        "duplicate definition of n";
      rejects "module M (n : ℕ) where\n  n : ℕ\n  n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = 0\n  where\n  data D : Set where\n    n : D\n"
        "duplicate definition of n";
      rejects
        "f : ℕ → ℕ\nf n = 0\n  where\n  module L where\n    n : ℕ\n    n = 7\n"
        "duplicate definition of n";
      rejects "f : ℕ → ℕ\nf n = 0\n  where\n  private\n    n : ℕ\n    n = 7\n"
        "duplicate definition of n";
      (* A hidden argument that the clause does not bind is not a variable. *)
      accepts "f : {n : ℕ} → ℕ → ℕ\nf m = n\n  where\n  n : ℕ\n  n = m\n");
  it "should turn clause captures into parameters of the named module"
    (fun () ->
      accepts
        {|
module Parent (base : ℕ) where
  f : {A : Set} → (x : A) → ℕ → A
  f {A} x _ = helper
    module Captured where
      helper : A
      helper = x

  local : Captured.helper {ℕ} 2 91 ≡ 2
  local = refl

outside : Parent.Captured.helper 7 {ℕ} 2 91 ≡ 2
outside = refl

module Applied = Parent.Captured 7 {ℕ} 2 91
applied : Applied.helper ≡ 2
applied = refl

inferred = helper
  module Inferred where
    helper : ℕ
    helper = 5

computed : Inferred.helper ≡ inferred
computed = refl
|});
  it "should limit an exported where block to its qualified names" (fun () ->
      let parent =
        {|
f : ℕ → ℕ
f n = helper
  module Named where
    helper : ℕ
    helper = n
|}
      in
      rejects (parent ^ "bad : ℕ\nbad = helper\n") "not in scope: helper";
      rejects
        {|
f : ℕ → ℕ
f n = Named.helper
  module Named where
    helper : ℕ
    helper = n
|}
        "not in scope: Named.helper";
      rejects (parent ^ parent) "duplicate definition of f";
      rejects
        ("module Named where\n  value = 0\n" ^ parent)
        "duplicate definition of module Named";
      rejects "f : ℕ → ℕ\nf n = n\n  module Named where\n    missing : ℕ\n"
        "missing definition of missing";
      rejects
        "f : ℕ → ℕ\nf n = n\n  module Named where\n    bad : ℕ\n    bad = Set\n"
        "!=<");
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
        "not in scope: Parent.Public.hidden");
  it "should export only the pattern variables of each named where module"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = helper
  module AtZero where
    helper = 7
f (suc n) = AtZero.helper
g : ℕ → ℕ
g zero = 0
g (suc n) = helper
  module AtSuccessor where
    helper = n
zero-case : AtZero.helper ≡ 7
zero-case = refl
later-clause : f 3 ≡ 7
later-clause = refl
successor-case : AtSuccessor.helper 5 ≡ 5
successor-case = refl
|};
      rejects
        {|
f : ℕ → ℕ
f (suc n) = AtZero.helper
f zero = helper
  module AtZero where
    helper = 7
|}
        "not in scope: AtZero.helper");
  it "should open public anonymous where names over the pattern variables"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f zero = base
  module _ where
    base = 7
f (suc n) = helper
  module _ where
    helper = n + base
check : helper 2 ≡ 9
check = refl
|};
      rejects
        {|
f : ℕ → ℕ
f zero = base
f (suc n) = base
  module _ where
    base = 7
|}
        "not in scope: base");
  it "should infer a local module parameter from its enclosing clause"
    (fun () ->
      let source name body result =
        Printf.sprintf
          {|
postulate F : ℕ → Set
test : F 0 → F %d
test = %s
  where
  module %s (n : F _) where
    f : F _
    f = n
|}
          result body name
      in
      accepts (source "_" "f" 0);
      accepts (source "M" "M.f" 0);
      rejects (source "_" "f" 1) "!=<";
      rejects (source "_" "λ n → n" 0) "unsolved metavariable");
  it "should infer codomain dependencies only for accessible arguments"
    (fun () ->
      rejects "identity : ℕ → _\nidentity n = refl {x = n}\n"
        "unsolved metavariable";
      accepts
        {|
identity : (n : ℕ) → _
identity n = refl {x = n}

example : identity 3 ≡ refl {x = 3}
example = refl
|})
