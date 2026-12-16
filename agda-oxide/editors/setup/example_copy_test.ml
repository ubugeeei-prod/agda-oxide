module Copy = Editor_setup.Example_copy
module Plan = Editor_setup.Setup_plan

let describe, assert_eq, equal_int = Test.(describe, assert_eq, equal_int)

let bundled =
  [
    ("emacs/ag2o.el", "(provide 'ag2o)\n");
    ("examples/absurd_patterns.agda", "module absurd_patterns where\n");
    ("examples/examples.json", "{}\n");
    ("examples/holes_and_give.agda", "module holes_and_give where\n");
    ("examples/nested/inner.agda", "module inner where\n");
  ]

let host existing : Plan.files =
  {
    read = (fun path -> Ok (List.assoc_opt path existing));
    exists = (fun path -> List.mem_assoc path existing);
  }

let targets (plan : Copy.plan) =
  List.map
    (function
      | Plan.Write { path; backup; _ } -> (path, backup)
      | _ -> Test.fail "only writes are planned")
    plan.changes

let () =
  describe "example copy" @@ fun it ->
  it "should pick the example modules directly below examples/" (fun () ->
      assert_eq
        ~expected:[ "absurd_patterns.agda"; "holes_and_give.agda" ]
        (List.map fst (Copy.modules bundled)));
  it "should write every module into an empty directory" (fun () ->
      let plan = Copy.plan ~destination:"/w" ~force:false (host []) bundled in
      assert_eq
        ~expected:
          [
            ("/w/absurd_patterns.agda", false); ("/w/holes_and_give.agda", false);
          ]
        (targets plan);
      assert_eq ~expected:[] plan.problems);
  it "should keep identical copies and refuse edited ones without force"
    (fun () ->
      let existing =
        [
          ("/w/absurd_patterns.agda", "module absurd_patterns where\n");
          ("/w/holes_and_give.agda", "-- my answers\n");
        ]
      in
      let plan =
        Copy.plan ~destination:"/w" ~force:false (host existing) bundled
      in
      assert_eq ~expected:[] (targets plan);
      assert_eq ~expected:[ "/w/absurd_patterns.agda" ] plan.unchanged;
      equal_int ~expected:1 (List.length plan.problems);
      let forced =
        Copy.plan ~destination:"/w" ~force:true (host existing) bundled
      in
      assert_eq ~expected:[ ("/w/holes_and_give.agda", true) ] (targets forced);
      assert_eq ~expected:[] forced.problems);
  it "should report a file it cannot read" (fun () ->
      let failing : Plan.files =
        { read = (fun _ -> Error "denied"); exists = (fun _ -> true) }
      in
      let plan = Copy.plan ~destination:"/w" ~force:true failing bundled in
      assert_eq ~expected:[ "denied"; "denied" ] plan.problems)
