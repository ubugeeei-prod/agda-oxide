let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, failf = Test.(equal_string, failf)
let resolve = Mixfix_fixture_test.resolve

let () =
  describe "mixfix notation" @@ fun it ->
  it "should ensure that names split into parts and holes" (fun () ->
      let parts name =
        match Mixfix.notation name Mixfix.default_fixity with
        | Some notation ->
            ( Array.to_list notation.parts,
              notation.leading,
              notation.trailing,
              Mixfix.holes notation )
        | None -> failf "%s is not an operator" name
      in
      require (parts "_+_" = ([ "+" ], true, true, 2)) "infix";
      require
        (parts "if_then_else_" = ([ "if"; "then"; "else" ], false, true, 3))
        "mixfix";
      require (parts "[_]" = ([ "["; "]" ], false, false, 1)) "closed";
      require (parts "_!" = ([ "!" ], true, false, 1)) "postfix";
      require (parts "¬_" = ([ "¬" ], false, true, 1)) "prefix";
      require
        (parts "each_in_end with_"
        = ([ "each"; "in"; "end"; "with" ], false, true, 3))
        "consecutive parts";
      require (parts "_[_]≔_" = ([ "["; "]≔" ], true, true, 3)) "inner holes";
      List.iter
        (fun name ->
          require
            (Mixfix.notation name Mixfix.default_fixity = None)
            (name ^ " was treated as an operator"))
        [
          "_";
          "plain";
          "a__b";
          "__";
          "";
          "a  b_";
          "a _";
          "a_ b";
          "_ _end";
          "begin_ _";
        ]);
  it "should count and consume each atom in an inner run" (fun () ->
      let notation =
        Option.get (Mixfix.notation "bind_ _in_" Mixfix.default_fixity)
      in
      equal_int ~expected:3 (Mixfix.holes notation);
      equal_string ~expected:"[bind_ _in_ a b (f x)]"
        (resolve "bind a b in f x");
      equal_string ~expected:"[bind_ _ _in_ a b c x]"
        (resolve "bind a b c in x");
      equal_string ~expected:"error at 2" (resolve "bind a in x");
      equal_string ~expected:"error at 4" (resolve "bind a b c d in x"));
  it "should consume consecutive parts without inserting a hole" (fun () ->
      equal_string ~expected:"[each_in_end with_ a b c]"
        (resolve "each a in b end with c");
      equal_string ~expected:"error at 5" (resolve "each a in b end c");
      equal_string ~expected:"error at 5" (resolve "each a in b end x with c"))
