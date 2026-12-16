let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "recursion" @@ fun it ->
  (* The clause around the first [?] of [text]. *)
  let around text =
    let tokens = Result.get_ok (Check.scan (Source.of_string text)) in
    let rec goal index =
      if index = Lex.count tokens then Test.fail "no goal in the test source"
      else if Lex.kind tokens index = Lex.Hole then index
      else goal (index + 1)
    in
    let clause = Recursion.around tokens ~token:(goal 0) in
    (clause.defined, clause.smaller)
  in
  (* Constructors are names under a constructor pattern too; the search
     keeps only names of its context. *)
  it "should keep names under a constructor pattern" (fun () ->
      assert_eq
        ~expected:(Some "map", [ "x"; "∷"; "xs" ])
        (around "map : X\nmap f (x ∷ xs) = ?\n"));
  it "should read hidden and nested constructor patterns" (fun () ->
      assert_eq
        ~expected:(Some "h", [ "suc"; "n"; "cons"; "x"; "σ" ])
        (around "h : X\nh {suc n} (cons x σ) = ?\n");
      assert_eq
        ~expected:(Some "f", [ "c"; "d"; "a"; "b" ])
        (around "f : X\nf (c (d a) b) = ?\n"));
  it "should not count a bare, braced or dot pattern variable" (fun () ->
      assert_eq ~expected:(Some "f", [])
        (around "f : X\nf {n} m (k) .(g y) = ?\n"));
  it "should find the clause inside modules and where blocks" (fun () ->
      assert_eq
        ~expected:(Some "go", [ "s"; "y" ])
        (around
           "module M where\n\
           \  f : X\n\
           \  f (s x) = go x\n\
           \    where\n\
           \    go : X\n\
           \    go (s y) = ?\n");
      assert_eq
        ~expected:(Some "f", [ "s"; "x" ])
        (around
           "module M where\n\
           \  f : X\n\
           \  f (s x) = ?\n\
           \    where\n\
           \    go : X\n\
           \    go (s y) = y\n"));
  it "should give nothing outside a clause or for an unparsed source" (fun () ->
      assert_eq ~expected:(None, []) (around "f : ?\n");
      assert_eq ~expected:(None, []) (around "f x = ( ?\n"))
