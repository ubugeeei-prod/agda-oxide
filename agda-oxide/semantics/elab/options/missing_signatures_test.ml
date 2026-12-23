let assert_eq = Test.assert_eq

let register it ~warnings =
  it "should report a clause without a signature before an earlier type error"
    (fun () ->
      (* Pinned Agda 2.8.0 reports [MissingTypeSignature] while it scope
         checks the module, before the coverage of [p]. *)
      let data = "data N : Set where\n  z : N\n  s : N → N\n" in
      assert_eq ~expected:(Error "missing type signature for h")
        (warnings (data ^ "p : N → N\np z = z\nh (s n) = n\n"));
      assert_eq ~expected:(Error "missing type signature for k")
        (warnings
           (data
          ^ "p : N → N\np z = z\n  where\n  j : N\n  j = z\n  k (s n) = n\n")));
  it "should give a clause to a signature that its left-hand side names"
    (fun () ->
      (* An infix clause, a separated signature, a definition without
         patterns and a let function are all accepted by Agda. *)
      assert_eq ~expected:(Ok [])
        (warnings
           "data N : Set where\n\
           \  z : N\n\
           \  s : N → N\n\
            _+_ : N → N → N\n\
            d : N → N\n\
            z + m = m\n\
            s n + m = s (n + m)\n\
            d n = n + n\n\
            two = s (s z)\n\
            f : N\n\
            f = let t x = x + x in t two\n"))
