let require, fail, assert_eq = Test.(require, fail, assert_eq)

let register it =
  it "should keep primary reads when a face quotation rotates its collisions"
    (fun () ->
      let values =
        Array.init
          (Eval.Quoted.max_probes + Eval.Recent.ways + 1)
          (fun i -> Term.VRigid (i, []))
      in
      let fill faces =
        let table =
          Eval.Quoted.create
            ~policy:(if faces then Eval.Quoted.Faces else Eval.Quoted.Primary)
            ()
        in
        Array.iteri
          (fun i v -> Eval.Quoted.add table ~hash:0 v 1 (Term.Var i))
          values;
        table
      in
      let ordinary = fill false and faces = fill true in
      let present table i =
        match Eval.Quoted.find table ~hash:0 values.(i) 1 with
        | This term ->
            assert_eq ~expected:(Term.Var i) term;
            true
        | Null -> false
      in
      let last = Array.length values - 1 in
      for i = 0 to Eval.Quoted.max_probes - 1 do
        require (present ordinary i && present faces i) "lost a primary read"
      done;
      require (not (present ordinary last)) "rotated an ordinary read";
      require
        (not (present faces Eval.Quoted.max_probes))
        "kept an expired collision";
      require (present faces last) "dropped the most recent read";
      let miss v level =
        match Eval.Quoted.find faces ~hash:0 v level with
        | Null -> ()
        | This _ -> fail "shared a different value or binder level"
      in
      miss values.(last) 2;
      miss (Term.VRigid (last, [])) 1)
