let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that blocks accept only what belongs in them" (fun () ->
      rejects "postulate\n  x : ℕ\n  x = 0\n"
        "only type signatures can be postulated";
      (* A private block in a postulate block keeps its names to the module,
         as pinned Agda 2.8.0 does. *)
      let hidden =
        "module M where\n  postulate\n    a : ℕ\n    private\n      b : ℕ\n"
      in
      accepts (hidden ^ "x : ℕ\nx = M.a\n");
      rejects (hidden ^ "x : ℕ\nx = M.b\n") "not in scope: M.b";
      rejects "postulate\n  private\n    x : ℕ\n    x = 0\n"
        "only type signatures can be postulated";
      rejects "variable\n  x = 0\n"
        "only type signatures can declare generalizable variables";
      rejects "field\n  x : ℕ\n" "a field block belongs in a record declaration";
      rejects "{x} : ℕ\n" "only record fields can be declared hidden";
      rejects "constructor c\n" "this directive belongs in a record declaration")
