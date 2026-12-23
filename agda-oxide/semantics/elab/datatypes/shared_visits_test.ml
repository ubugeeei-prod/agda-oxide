let run () =
  Test.describe "visits of shared terms" @@ fun it ->
  it "should find a later member after a run of shared subtrees" (fun () ->
      let core = Term.create ~max_steps:4096 () in
      let rec repeat n id =
        if n = 0 then Term.Def id
        else
          let child = repeat (n - 1) id in
          Term.App (child, child)
      in
      let clause =
        List.fold_right
          (fun term rest -> Term.App (term, rest))
          (List.init 40 (repeat 17))
          (Term.Def 40)
      in
      Test.assert_eq ~expected:[ 40; 0 ]
        (Termination.mentioned_members core
           [ (0, (), (), ()); (40, (), (), ()) ]
           [] clause));
  it "should count a shared solved argument once without losing later calls"
    (fun () ->
      let core = Term.create ~max_steps:256 () in
      let rec repeat n =
        if n = 0 then Term.Def 7
        else
          let child = repeat (n - 1) in
          Term.App (child, child)
      in
      let functions = [ (7, (), (), ()); (9, (), (), ()) ] in
      let shared = repeat 28 in
      let clause = Term.App (shared, Term.App (shared, Term.Def 9)) in
      Test.assert_eq ~expected:[ 9; 7 ]
        (Termination.mentioned_members core functions [] clause);
      Test.assert_eq ~expected:[ 7 ]
        (Termination.mentioned_members core functions [] shared));
  it "should bound table work on a tree of distinct applications" (fun () ->
      let rec tree depth start =
        if depth = 0 then Term.Def start
        else
          let half = 1 lsl (depth - 1) in
          Term.App (tree (depth - 1) start, tree (depth - 1) (start + half))
      in
      let depth = 17 in
      let last = (1 lsl depth) - 1 in
      let functions = [ (0, (), (), ()); (last, (), (), ()) ] in
      let term = tree depth 0 in
      let scan max_steps =
        let core = Term.create ~max_steps () in
        Termination.mentioned_members core functions [] term
      in
      Test.assert_eq ~expected:[ last; 0 ] (scan 4096);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)));
  it "should scan every argument without probing each application prefix"
    (fun () ->
      let rec spine n head =
        if n = 0 then head else spine (n - 1) (Term.App (head, Term.Var 0))
      in
      let rec tree depth =
        if depth = 0 then spine 48 (Term.Def 0)
        else Term.App (tree (depth - 1), tree (depth - 1))
      in
      let prefix = Term.App (spine 12 (Term.Def 1), Term.Def 2) in
      let clause = Term.App (tree 12, spine 12 prefix) in
      let scan max_steps =
        let core = Term.create ~max_steps () in
        Termination.clause_members core 1
          [ (1, (), (), ()); (2, (), (), ()) ]
          1 [] clause
      in
      Test.assert_eq ~expected:[ 2; 1 ] (scan 3500);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)))
