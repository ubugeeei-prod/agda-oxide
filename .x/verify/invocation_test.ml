let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "invocation" @@ fun it ->
  let verify ?(agda = "agda") ?(mode = Native_build.Incremental)
      ?(scope = { Invocation.selection = All_cases; jobs = 4 }) action =
    Some (Invocation.Verify { action; agda; mode; scope })
  in
  it "should read an action with its default options" (fun () ->
      assert_eq ~expected:(verify All) (Invocation.parse [ "all" ]);
      assert_eq ~expected:(verify Help) (Invocation.parse [ "--help" ]);
      assert_eq
        ~expected:(verify ~agda:"/opt/agda" Proofs)
        (Invocation.parse [ "proofs"; "--agda"; "/opt/agda" ]));
  it "should select the strict source line audit" (fun () ->
      assert_eq ~expected:(verify Lines) (Invocation.parse [ "lines" ]);
      assert_eq ~expected:None (Invocation.parse [ "lines"; "--full" ]));
  it "should select the audit of the test modules" (fun () ->
      assert_eq ~expected:(verify Test_modules)
        (Invocation.parse [ "test-modules" ]));
  it "should let --no-cache win over --full in either order" (fun () ->
      assert_eq ~expected:(verify ~mode:Full Native)
        (Invocation.parse [ "native"; "--full" ]);
      List.iter
        (fun flags ->
          assert_eq
            ~expected:(verify ~mode:Uncached All)
            (Invocation.parse ("all" :: flags)))
        [
          [ "--no-cache" ];
          [ "--full"; "--no-cache" ];
          [ "--no-cache"; "--full" ];
        ]);
  it "should select oracle suites and bound the jobs" (fun () ->
      assert_eq
        ~expected:
          (verify
             ~scope:{ selection = Features (Some "ch08"); jobs = 8 }
             Oracle)
        (Invocation.parse [ "oracle"; "--features"; "ch08"; "--jobs"; "8" ]);
      assert_eq
        ~expected:(verify ~scope:{ selection = Features None; jobs = 4 } Oracle)
        (Invocation.parse [ "oracle"; "--features"; "--jobs"; "4" ]);
      assert_eq
        ~expected:
          (verify ~scope:{ selection = Proof_controls; jobs = 4 } Oracle)
        (Invocation.parse [ "oracle"; "--proof-controls" ]);
      List.iter
        (fun jobs ->
          assert_eq ~expected:None
            (Invocation.parse [ "oracle"; "--jobs"; jobs ]))
        [ "0"; "65"; "many" ]);
  it "should refuse unknown actions and options an action does not take"
    (fun () ->
      List.iter
        (fun arguments -> assert_eq ~expected:None (Invocation.parse arguments))
        [
          [];
          [ "frob" ];
          [ "naming"; "--full" ];
          [ "all"; "--features" ];
          [ "import-audit" ];
          [ "help"; "--no-cache" ];
        ]);
  it "should give the per-file audits their paths" (fun () ->
      assert_eq
        ~expected:(Some (Invocation.Import_audit [ "a.ml"; "b.agda" ]))
        (Invocation.parse [ "import-audit"; "a.ml"; "b.agda" ]);
      assert_eq ~expected:(Some (Invocation.Io_audit [ "a.ml" ]))
        (Invocation.parse [ "io-audit"; "a.ml" ]))
