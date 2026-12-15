let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
|})
