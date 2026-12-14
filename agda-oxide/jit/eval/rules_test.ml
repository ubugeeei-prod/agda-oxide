let describe, assert_eq = Test.(describe, assert_eq)

module Rules = Eval_jit.Rules

let create, register, find, cubical = Rules.(create, register, find, cubical)

let () =
  describe "EvalJIT rule index" @@ fun it ->
  it "should isolate adjacent heads, pages and application lengths" (fun () ->
      let t = create () in
      List.iter
        (fun head ->
          assert_eq ~expected:Rules.Added
            (register t ~head ~arguments:4 Rules.Neutral);
          assert_eq ~expected:Rules.Duplicate
            (register t ~head ~arguments:4 Rules.Transport);
          assert_eq ~expected:(Some Rules.Neutral) (find t ~head ~arguments:4);
          assert_eq ~expected:None (find t ~head ~arguments:5))
        [ 0; 63; 64; 127; 128; Rules.max_head ];
      assert_eq ~expected:None (find t ~head:65 ~arguments:4);
      assert_eq ~expected:None (find t ~head:256 ~arguments:4));
  it "should refuse invalid keys without disturbing existing entries" (fun () ->
      let t = create () in
      List.iter
        (fun (head, arguments) ->
          assert_eq ~expected:Rules.Out_of_range
            (register t ~head ~arguments Rules.Neutral);
          assert_eq ~expected:None (find t ~head ~arguments))
        [
          (-1, 1);
          (max_int, 1);
          (Rules.max_head + 1, 1);
          (0, min_int);
          (0, 0);
          (0, Rules.max_arguments + 1);
        ];
      assert_eq ~expected:Rules.Out_of_range
        (register t ~head:0 ~arguments:3 Rules.Transport);
      assert_eq ~expected:Rules.Out_of_range
        (register t ~head:0 ~arguments:3 Rules.Apply);
      assert_eq ~expected:None (find t ~head:0 ~arguments:3));
  it "should address every head without an eviction chain" (fun () ->
      let t = create () in
      for head = 0 to Rules.max_head do
        let arguments = 1 + (head mod Rules.max_arguments) in
        assert_eq ~expected:Rules.Added
          (register t ~head ~arguments Rules.Neutral)
      done;
      for head = 0 to Rules.max_head do
        assert_eq ~expected:(Some Rules.Neutral)
          (find t ~head ~arguments:(1 + (head mod Rules.max_arguments)));
        assert_eq ~expected:None
          (find t ~head ~arguments:(1 + ((head + 1) mod Rules.max_arguments)))
      done);
  it "should use the face bindings of this checker only" (fun () ->
      let st = Term.create () in
      let empty = cubical st in
      st.faces <- { st.faces with path = 25; transport = 23 };
      let active = cubical st in
      assert_eq ~expected:None (find empty ~head:25 ~arguments:4);
      assert_eq ~expected:(Some Rules.Neutral)
        (find active ~head:25 ~arguments:4);
      assert_eq ~expected:(Some Rules.Transport)
        (find active ~head:23 ~arguments:4))
