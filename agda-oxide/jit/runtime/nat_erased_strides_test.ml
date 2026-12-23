module Support = Nat_erased_support_test

let run () =
  Test.describe "strides of fold parameters" @@ fun it ->
  let agree, refused, main = Support.(agree, refused, main) in
  let fold step =
    "walk : N.Nat → N.Nat → N.Nat → N.Nat\n\
     walk a s N.zero = a\n\
     walk a s (N.suc n) = N._+_ (walk " ^ step ^ " s n) 1\n"
  in
  it "should move a parameter by a literal, a successor or a fixed local"
    (fun () ->
      let expected = [ Ok 100; Ok 104; Ok 112 ] in
      List.iter
        (fun step ->
          agree (fold step ^ main "walk 100 3 x") [ 0; 1; 3 ] expected)
        [
          "(N._+_ a 3)";
          "(N._+_ 3 a)";
          "(N.suc (N.suc (N.suc a)))";
          "(N._+_ a s)";
          "(N._+_ s a)";
        ]);
  it "should keep a decreasing parameter at zero" (fun () ->
      agree
        (fold "(N._-_ a 3)" ^ main "walk 7 0 x")
        [ 0; 2; 3; 5 ] [ Ok 7; Ok 3; Ok 3; Ok 5 ]);
  it "should refuse a parameter that grows by multiplication" (fun () ->
      refused (fold "(N._*_ a 2)" ^ main "walk 1 0 x") "changes a parameter")
