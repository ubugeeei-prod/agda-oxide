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
