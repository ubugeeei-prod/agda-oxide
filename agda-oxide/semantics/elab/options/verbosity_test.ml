let assert_eq = Test.assert_eq

let register it ~options ~unsupported ~error =
  it "should use the nearest verbosity setting and replace only the same key"
    (fun () ->
      let check flags =
        let settings = options flags in
        assert_eq ~expected:true (Options.has_verbosity settings);
        assert_eq ~expected:None (Options.unsupported settings);
        let emits = Options.verbose settings in
        assert_eq ~expected:true (emits "tc.foo" 1);
        assert_eq ~expected:false (emits "tc.foo" 2);
        assert_eq ~expected:false (emits "tc:foo.bar" 2);
        assert_eq ~expected:true (emits "tc.foobar" 2);
        assert_eq ~expected:true (emits ".tc::other." 2);
        assert_eq ~expected:false (emits "tc" 3);
        assert_eq ~expected:true (emits "other" 1)
      in
      check [ "-v tc.foo:1 -v tc:2" ];
      check [ "--verbose=tc:2"; "-vtc.foo.4"; "--verbose tc::foo:1:" ]);
  it "should distinguish explicit verbosity from the default threshold"
    (fun () ->
      assert_eq ~expected:false (Options.has_verbosity Options.default);
      assert_eq ~expected:true (Options.verbose Options.default "" 1);
      assert_eq ~expected:false (Options.verbose Options.default "tc" 2);
      let settings = options [ "-v allTactics:100 -v0" ] in
      assert_eq ~expected:true (Options.has_verbosity settings);
      let emits = Options.verbose settings in
      assert_eq ~expected:true (emits "allTactics.child" 100);
      assert_eq ~expected:false (emits "allTactics" 101);
      assert_eq ~expected:false (emits "allTacticsOther" 1);
      assert_eq ~expected:true (emits "tc" 0);
      assert_eq ~expected:false (emits "tc" 1);
      let signed = options [ "-v3 -v trace:-1 -v detail:(0x4)" ] in
      assert_eq ~expected:false (Options.verbose signed "trace" 0);
      assert_eq ~expected:true (Options.verbose signed "detail" 4);
      assert_eq ~expected:true (Options.verbose signed "other" 3));
  it "should reject malformed verbosity levels before later overrides"
    (fun () ->
      List.iter
        (fun word ->
          assert_eq
            ~expected:
              (Some "argument to verbose should be on the form x.y.z:N or N")
            (error [ word ^ " -v0" ]))
        [
          "--verbose=";
          "-v .:";
          "-vtc:";
          "-v tc:x";
          "-v tc:+3";
          "-v tc:1_0";
          "-v tc:0b10";
          "-v=3";
        ]);
  it "should bound retained settings without truncating matching components"
    (fun () ->
      let keys = List.init 64 (fun n -> "-vk" ^ string_of_int n ^ ":2") in
      assert_eq ~expected:None (unsupported (keys @ [ "-vk0:1" ]));
      assert_eq ~expected:(Some "--verbose") (unsupported (keys @ [ "-v0" ]));
      let key = String.make 1022 'x' in
      let settings = options [ "-v" ^ key ^ ":2" ] in
      assert_eq ~expected:None (Options.unsupported settings);
      let suffix = String.make 4096 'y' in
      assert_eq ~expected:true (Options.verbose settings (key ^ "." ^ suffix) 2);
      assert_eq ~expected:false (Options.verbose settings (key ^ suffix) 2);
      assert_eq ~expected:(Some "--verbose")
        (unsupported [ "-v" ^ key ^ "x:2" ]))
