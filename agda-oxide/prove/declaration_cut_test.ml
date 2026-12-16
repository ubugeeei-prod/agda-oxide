let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "declaration cut" @@ fun it ->
  (* The text before the cut around the first [?] of [text]. *)
  let prefix text =
    let tokens = Result.get_ok (Check.scan (Source.of_string text)) in
    let rec goal index =
      if index = Lex.count tokens then Test.fail "no goal in the test source"
      else if Lex.kind tokens index = Lex.Hole then index
      else goal (index + 1)
    in
    Option.map
      (fun cut -> String.sub text 0 cut)
      (Declaration_cut.cut tokens ~token:(goal 0))
  in
  it "should end the unit before the next signature" (fun () ->
      assert_eq ~expected:(Some "f : A\nf x = ?\nf y = y\n")
        (prefix "f : A\nf x = ?\nf y = y\ng : B\ng = f\n"));
  (* A first declaration keeps [module M] from being the file's header. *)
  it "should cut inside a module and close it at its end" (fun () ->
      assert_eq ~expected:(Some "x : A\nmodule M where\n  f : A\n  f = ?\n")
        (prefix
           "x : A\nmodule M where\n  f : A\n  f = ?\n  g : A\n  g = f\nh : A\n");
      assert_eq ~expected:(Some "x : A\nmodule M where\n  f : A\n  f = ?\n")
        (prefix "x : A\nmodule M where\n  f : A\n  f = ?\nh : A\n"));
  it "should keep a mutual block and a where block whole" (fun () ->
      assert_eq ~expected:(Some "mutual\n  f : A\n  f = ?\n  g : A\n  g = f\n")
        (prefix "mutual\n  f : A\n  f = ?\n  g : A\n  g = f\nh : A\n");
      assert_eq ~expected:(Some "f : A\nf = ?\n  where\n  g : A\n  g = f\n")
        (prefix "f : A\nf = ?\n  where\n  g : A\n  g = f\nh : A\n"));
  it "should have no cut at the end or before a fixity declaration" (fun () ->
      assert_eq ~expected:None (prefix "f : A\nf = ?\n");
      assert_eq ~expected:None
        (prefix "f : A\nf = ?\ng : A\ng = f\ninfixl 6 _+_\n"))
