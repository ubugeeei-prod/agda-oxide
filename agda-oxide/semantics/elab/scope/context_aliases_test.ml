let register ~three ~set it =
  it "should retain a rigid call only on live unchanged variables" (fun () ->
      let core = Term.create () in
      core.Term.call_inference <- Term.Lossy;
      core.retain_calls <- true;
      let ctx : Context.t = three core in
      let id =
        Term.add_global core ~name:"alias"
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:set Term.Axiom
      in
      let arg i = Term.EApp { Term.operand_raw = Term.VRigid (i, []) } in
      let rigid = Term.VRigid (0, [ arg 1 ]) in
      let call args = Term.VCall (id, args, rigid) in
      let keep (c : Context.t) args =
        Context.Aliases.unchanged core c.level c.env c.bound c.binders
          (call args)
      in
      let args = [ arg 2; arg 1; arg 0 ] in
      Test.require (keep ctx args) "lost the unchanged spine";
      let reject c args =
        Test.require
          (not (keep c args))
          "retained a stale or inaccessible argument"
      in
      reject (Context.erase_from 2 ctx) args;
      reject { ctx with bound = [ false; true; true ] } args;
      reject
        {
          ctx with
          env = { Term.operand_raw = Term.VRigid (1, []) } :: List.tl ctx.env;
        }
        args;
      reject ctx [ arg 3 ];
      reject ctx [ arg (-1) ];
      reject ctx [ Term.EProj (0, id) ];
      Test.require
        (keep ctx (List.init 32 (fun _ -> arg 1)))
        "rejected the last supported arity";
      reject ctx (List.init 33 (fun _ -> arg 1));
      core.call_inference <- Term.Unique;
      reject ctx args)
