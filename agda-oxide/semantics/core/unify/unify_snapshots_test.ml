let require, equal_int = Test.(require, equal_int)

module Snapshots = Unify.Transport.Snapshots

let register it =
  it "should notice every effect of a comparison except its steps" (fun () ->
      let st = Term.create () in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let type_ = Term.VSort (Term.VUniverse Term.zero_level) in
      let after perform =
        let before = Snapshots.take st in
        perform ();
        Snapshots.undisturbed st before
      in
      require (after ignore) "no effect";
      require (after (fun () -> Term.charge st 7)) "steps alone";
      require
        (not (after (fun () -> ignore (Term.fresh_meta st))))
        "new metavariable";
      require
        (not
           (after (fun () ->
                Unify.postpone st Unify.Solve 1 (Term.VRigid (0, [])) hole)))
        "postponed equation";
      require
        (not
           (after (fun () ->
                let scope = st.scope in
                scope.argument_reads <- scope.argument_reads + 1)))
        "argument depth";
      require
        (not
           (after (fun () ->
                let solve_and_fail () =
                  Unify.equate st 0 hole type_;
                  raise Term.Mismatch
                in
                let result = Unify.trial ~commit:true st solve_and_fail in
                require (result = Unify.Different) "failed trial")))
        "rolled back trial");
  it "should count steps and solutions since the snapshot" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let before = Snapshots.take st in
      Term.charge st 7;
      equal_int ~expected:7 (Snapshots.cost st before);
      require (Snapshots.unsolved st before) "nothing solved";
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (Term.VSort (Term.VUniverse Term.zero_level));
      require (not (Snapshots.unsolved st before)) "solved metavariable")
