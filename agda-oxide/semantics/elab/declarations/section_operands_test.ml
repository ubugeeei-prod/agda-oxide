let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let register it =
  it "should resolve closed operators before counting module arguments"
    (fun () ->
      let source =
        {|
[_] : ℕ → ℕ
[ n ] = suc n
module Take {x : ℕ} (a b : ℕ) where
  result = x + (a + b)
|}
      in
      accepts
        (source
       ^ {|
module Left = Take {x = 1} [ 2 ] 4
module Right = Take {x = 1} 2 [ [ 3 ] ]
module Both n = Take {1} [ n ] [ 3 ]
open Take {x = 2} [ 1 ] [ 2 ] using (result)
a : Left.result ≡ 8
a = refl
b : Right.result ≡ 8
b = refl
c : Both.result 5 ≡ 11
c = refl
d : result ≡ 7
d = refl
|}
        );
      rejects
        (source ^ "module Extra = Take {1} [ 2 ] 4 5\n")
        "the module takes 3 arguments, hidden ones included, but is given 4";
      rejects
        (source ^ "module Short = Take {1} [ 2 4\n")
        "could not parse module arguments";
      rejects (source ^ "module Wrong = Take {1} [ Set ] 4\n") "Set₁ !=< Nat");
  it "should bound nested module arguments by the caller's step budget"
    (fun () ->
      let source =
        Source.of_string
          ("module Test where\n" ^ prelude
         ^ {|
[_] : ℕ → ℕ
[ n ] = suc n
module Take (x : ℕ) where
  result = x
module Use = Take [ [ [ [ 0 ] ] ] ]
eq : Use.result ≡ 4
eq = refl
|}
          )
      in
      let check max_steps = Check.run ~max_steps source in
      let steps = Source_cases.least_steps ~limit:10_000 check in
      ignore (Result.get_ok (check steps));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind);
  it "should resolve a qualified opening delimiter with an unqualified tail"
    (fun () ->
      accepts
        {|
module Wrap where
  [_] : ℕ → ℕ
  [ n ] = suc n
module Take (x y : ℕ) where
  result = x + y
module Use = Take 3 Wrap.[ 4 ]
eq : Use.result ≡ 8
eq = refl
|});
  it "should discard operator readings that consume the module head" (fun () ->
      let source =
        {|
_t_ : ℕ → ℕ → ℕ
a t b = a + b
module Take (x y z : ℕ) where
  result = y
module Use = Take 1 t 3
eq : Use.result ≡ 4
eq = refl
|}
      in
      accepts ("t : ℕ\nt = 4\n" ^ source);
      rejects source "could not parse module arguments");
  it "should reject two argument readings before consulting arity" (fun () ->
      rejects
        {|
first last : ℕ
first = 1
last = 2
first_last : ℕ → ℕ
first n last = n
module Take (x y z : ℕ) where
  result = y
module Use = Take first 1 last
|}
        "ambiguous module arguments")
