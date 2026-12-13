let describe, require, equal_int = Test.(describe, require, equal_int)
let failf = Test.failf
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let () =
  describe "session" @@ fun it ->
  let diagnostic body =
    match check body with
    | Error diagnostic -> diagnostic
    | Ok _ -> failf "accepted:\n%s" body
  in
  it "should ensure that names are declared once per block" (fun () ->
      rejects {|
f : ℕ
f = 0
f : ℕ
f = 1
|} "duplicate definition of f";
      rejects {|
data D : Set where
  c : D
c : ℕ
c = 0
|}
        "duplicate definition of c";
      (* Nor may a nested block reuse a name that is in scope around it, *)
      rejects {|
f : ℕ
f = g
  where
  g : ℕ
  g = 0
  f : ℕ
  f = 1
|}
        "duplicate definition of f";
      rejects "x : ℕ\nx = 0\nmodule M where\n  x : ℕ\n  x = 1\n"
        "duplicate definition of x";
      (* whatever kind of declaration it is, *)
      rejects "x : ℕ\nx = 0\ndata x : Set where\n" "duplicate definition of x";
      rejects "x : ℕ\nx = 0\ndata D : Set where\n  x : D\n"
        "duplicate definition of x";
      rejects "x : ℕ\nx = 0\nvariable\n  x : ℕ\n" "duplicate definition of x";
      rejects "x : ℕ\nx = 0\npattern x = zero\n" "duplicate definition of x";
      rejects "x : ℕ\nx = 0\nrecord R : Set where\n  field\n    x : ℕ\n"
        "duplicate definition of x";
      rejects "zero : ℕ\nzero = 0\n" "duplicate definition of zero";
      (* and however the name came into scope. *)
      rejects "module M where\n  x : ℕ\n  x = 0\nopen M\nx : ℕ\nx = 1\n"
        "duplicate definition of x";
      (* A name that is only reachable through a module is free, as is one whose
     block has ended. *)
      accepts
        {|
module M where
  x : ℕ
  x = 0
x : ℕ
x = M.x
f : ℕ
f = h
  where
  h : ℕ
  h = 1
h : ℕ
h = 2
|};
      (* A let may shadow a name. *)
      accepts "x : ℕ\nx = 0\ny : ℕ\ny = let x = 1 in x\n";
      (* Datatypes may share a constructor name. *)
      accepts
        {|
data A : Set where
  c : A
data B : Set where
  c : B
a : A
a = c
b : B
b = c
|});
  it "should ensure that unbound and qualified names are resolved or reported"
    (fun () ->
      rejects "x : ℕ\nx = y\n" "not in scope: y";
      rejects "x : ℕ\nx = M.y\n" "not in scope: M.y";
      accepts
        {|
module M where
  module N where
    y : ℕ
    y = 3
x : ℕ
x = M.N.y
|};
      rejects {|
module M where
  y : ℕ
  y = 3
x : ℕ
x = y
|} "not in scope: y");
  it "should use a refined first projection when inferring the second's type"
    (fun () ->
      let declaration =
        {|
open import Agda.Builtin.Sigma

module _ {I : Set} {A : I → Set}
         (R : {i j : I} → A i → A j → Set)
         (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  f : {x y : Σ I A} → fst x ≡ fst y → R (snd x) (snd y) → R (snd x) (snd y)
|}
      in
      accepts (declaration ^ "  f refl p = g p\n");
      accepts
        (declaration ^ "  f {x} {y} refl p = g {x = snd x} {y = snd y} p\n");
      rejects (declaration ^ "  f q p = g p\n") "!=<";
      rejects
        (declaration ^ "  f {x} {y} refl p = g {x = snd y} {y = snd x} p\n")
        "!=<");
  it "should ensure that diagnostics point at the offending token" (fun () ->
      let found = diagnostic "x : ℕ\nx = missing\n" in
      equal_int ~expected:8 found.line;
      equal_int ~expected:5 found.column;
      equal_int ~expected:7 found.length;
      require (found.kind = Check.Typing) "the wrong category";
      require (found.file = None) "a failure in the checked source named a file");
  it "should ensure that unsupported constructs are named" (fun () ->
      rejects "macro\n  postulate m : ℕ\n" "unsupported");
  it "should require the builtin type of a text literal" (fun () ->
      rejects "x : ℕ\nx = \"text\"\n" "needs the STRING builtin");
  it "should ensure that builtins are bound by the modules that declare them"
    (fun () ->
      (* Literals need NATURAL, which the prelude's import binds. *)
      accepts "x : ℕ\nx = 42\n";
      rejects ~bare:true "data N : Set where\n  z : N\nx : N\nx = 0\n" "NATURAL");
  it "should record the definitions that applying a module copies" (fun () ->
      let session = Elab.session () in
      let copied_from = Session.copied_from session in
      equal_int ~expected:(-1) (copied_from 0);
      (* The table starts empty and grows to the first copy, *)
      Session.record_copy session 5 2;
      (* takes an id within its length in place, *)
      Session.record_copy session 1 0;
      (* doubles for a copy just past its end, *)
      Session.record_copy session 7 5;
      (* and grows to a copy beyond twice its length. *)
      Session.record_copy session 40 7;
      equal_int ~expected:2 (copied_from 5);
      equal_int ~expected:0 (copied_from 1);
      equal_int ~expected:5 (copied_from 7);
      equal_int ~expected:7 (copied_from 40);
      equal_int ~expected:(-1) (copied_from 3);
      equal_int ~expected:(-1) (copied_from 41);
      equal_int ~expected:(-1) (copied_from 1_000))
