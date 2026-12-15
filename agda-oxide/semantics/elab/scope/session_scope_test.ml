let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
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
|} "not in scope: y")
