let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "positivity graph" @@ fun it ->
  it "should combine occurrences as upstream's semiring" (fun () ->
      let all =
        Session.[ Mixed; Just_neg; Just_pos; Strict_pos; Guard_pos; Unused ]
      in
      let plus, times = Positivity.(plus, times) in
      List.iter
        (fun a ->
          assert_eq ~expected:a (plus Session.Unused a);
          assert_eq ~expected:a (times Session.Strict_pos a);
          assert_eq ~expected:Session.Unused (times Session.Unused a);
          assert_eq ~expected:a (plus a a);
          List.iter
            (fun b ->
              assert_eq ~expected:(plus a b) (plus b a);
              assert_eq ~expected:(times a b) (times b a);
              List.iter
                (fun c ->
                  assert_eq ~expected:(plus (plus a b) c) (plus a (plus b c));
                  assert_eq
                    ~expected:(times (times a b) c)
                    (times a (times b c));
                  assert_eq
                    ~expected:(plus (times a b) (times a c))
                    (times a (plus b c)))
                all)
            all)
        all;
      (* A negative occurrence under a negative one is positive, but not
         strictly. *)
      assert_eq ~expected:Session.Just_pos
        (times Session.Just_neg Session.Just_neg);
      assert_eq ~expected:Session.Mixed
        (plus Session.Just_neg Session.Strict_pos);
      assert_eq ~expected:Session.Strict_pos
        (plus Session.Guard_pos Session.Strict_pos));
  it "should merge parallel edges as their sum" (fun () ->
      (* Upstream's [mergeEdges] agrees with [oplus] on labels and keeps the
         trail of the edge that decides the label. *)
      let all =
        Session.[ Mixed; Just_neg; Just_pos; Strict_pos; Guard_pos; Unused ]
      in
      List.iter
        (fun existing ->
          List.iter
            (fun added ->
              let edge =
                {
                  Positivity.source = 0;
                  target = 0;
                  label = existing;
                  before = [];
                  after = [ Positivity.Is_index ];
                  site = 1;
                }
              in
              Positivity.merge edge added [] [ Positivity.Matched ] 2;
              assert_eq ~expected:(Positivity.plus existing added) edge.label;
              let decided_by_added =
                edge.site = 2 && edge.after = [ Positivity.Matched ]
              in
              assert_eq
                ~expected:
                  (match (existing, added) with
                  | Session.Mixed, _ | _, Session.Unused -> false
                  | _, Session.Mixed | Session.Unused, _ -> true
                  | Session.Just_neg, Session.Just_neg -> false
                  | _, Session.Just_neg -> true
                  | Session.Just_neg, _ -> false
                  | _, Session.Just_pos -> true
                  | Session.Just_pos, _ -> false
                  | _, Session.Strict_pos -> true
                  | _ -> false)
                decided_by_added)
            all)
        all)
