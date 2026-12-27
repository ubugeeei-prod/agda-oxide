let require, equal_int, assert_eq = Test.(require, equal_int, assert_eq)
let binder = Term.explicit "x"
let set = Term.Sort (Term.Omega 0)
let cell operand_raw = { Term.operand_raw }

let add core name definition =
  Term.add_global core ~name ~type_:set ~type_value:(Term.VSort (Term.VOmega 0))
    definition

let function_ tree = Term.Function { tree; constant = None; builtin = None }

(* Everything that the walk of [value] reports, in order of discovery. A spine
   keeps its last argument first. *)
let reported ?(opened = fun _ -> false) core value =
  let events = ref [] in
  let report event = events := event :: !events in
  Value_graph.iter core
    {
      definition =
        (fun id ->
          report ("definition " ^ (Term.global core id).Term.name);
          opened id);
      variable = (fun level -> report ("variable " ^ string_of_int level));
      open_meta = (fun id -> report ("meta " ^ string_of_int id));
      lambda = (fun binder -> report ("lambda " ^ binder.Term.name));
    }
    value;
  List.rev !events

(* A term of [2 ^ depth] leaves in [depth] nodes. *)
let shared leaf depth =
  let rec double term depth =
    if depth = 0 then term else double (Term.App (term, term)) (depth - 1)
  in
  double leaf depth

let captured env body = Term.VLam (binder, { Term.env; body })

let () =
  Test.describe "value graph" @@ fun it ->
  it "should report every kind of part, discarded ones included" (fun () ->
      let core = Term.create () in
      let head = add core "head" Term.Axiom in
      let field = add core "field" Term.Axiom in
      let hole = Term.fresh_meta core in
      (* The body uses neither of its captures. *)
      let closed =
        captured
          [ cell (Term.VRigid (3, [])); cell (Term.VFlex (hole, [])) ]
          (Term.Def head)
      in
      assert_eq
        ~expected:
          [
            "definition field";
            "lambda x";
            "variable 3";
            "meta " ^ string_of_int hole;
            "definition head";
            "variable 0";
          ]
        (reported core
           (Term.VDef (field, Term.spine_of [ Term.VRigid (0, []); closed ]))));
  it "should read a solution once and in place of its metavariable" (fun () ->
      let core = Term.create () in
      let first = add core "first" Term.Axiom in
      let solved = Term.fresh_meta core in
      core.metas.(solved).solution <- Some (Term.VDef (first, []));
      let flex = Term.VFlex (solved, []) in
      assert_eq
        ~expected:[ "variable 0"; "definition first" ]
        (reported core (Term.VRigid (0, Term.spine_of [ flex; flex ]))));
  it "should read the clauses of the functions that the visitor opens"
    (fun () ->
      let core = Term.create () in
      let target = add core "target" Term.Axiom in
      let call =
        add core "call"
          (function_ (Some (Term.Bind (Term.Body (Term.Def target)))))
      in
      let value = Term.VDef (call, []) in
      assert_eq ~expected:[ "definition call" ] (reported core value);
      assert_eq
        ~expected:[ "definition call"; "definition target" ]
        (reported ~opened:(fun id -> id = call) core value);
      (* A recursive call ends the walk. *)
      (Term.global core call).definition <-
        function_ (Some (Term.Body (Term.Def call)));
      assert_eq
        ~expected:[ "definition call"; "definition call" ]
        (reported ~opened:(fun id -> id = call) core value));
  it "should visit a shared part once" (fun () ->
      let core = Term.create () in
      let leaf = add core "leaf" Term.Axiom in
      let before = core.fuel in
      Value_graph.iter core Value_graph.ignore_all
        (captured [] (shared (Term.Def leaf) 200));
      require (before - core.fuel < 1_000) "read a shared part again");
  it "should tell apart more nodes than a bucket holds" (fun () ->
      let core = Term.create () in
      let leaf = add core "leaf" Term.Axiom in
      (* The first parts of all these nodes are the same. *)
      let node index =
        let rec under count term =
          if count = 0 then term else under (count - 1) (Term.App (term, set))
        in
        under 300 (shared (Term.App (Term.Def leaf, Term.Var index)) 8)
      in
      let nodes = List.init 40 node in
      let found = ref 0 in
      Value_graph.iter core
        {
          Value_graph.ignore_all with
          definition =
            (fun _ ->
              incr found;
              false);
        }
        (Term.VRigid
           (0, Term.spine_of (List.map (fun node -> captured [] node) nodes)));
      require (!found >= 40) "took two nodes for one");
  it "should forget unfinished solutions when a visitor ends the walk"
    (fun () ->
      let core = Term.create () in
      let first = add core "first" Term.Axiom in
      let solved = Term.fresh_meta core in
      core.metas.(solved).solution <- Some (Term.VDef (first, []));
      let stop = ref true and found = ref 0 in
      let definition _ =
        incr found;
        if !stop then raise_notrace Exit;
        false
      in
      let walk =
        Value_graph.start core { Value_graph.ignore_all with definition }
      in
      let read () = Value_graph.read walk (Term.VFlex (solved, [])) in
      (match read () with () -> Test.fail "went on" | exception Exit -> ());
      equal_int ~expected:0 core.depth;
      stop := false;
      read ();
      equal_int ~expected:2 !found;
      read ();
      equal_int ~expected:2 !found);
  it "should end at the depth limit" (fun () ->
      let core = Term.create ~max_depth:64 () in
      let rec nest count term =
        if count = 0 then term else nest (count - 1) (Term.App (term, set))
      in
      match reported core (captured [] (nest 100 set)) with
      | _ -> Test.fail "read a value that is too deep"
      | exception Value_graph.Unread -> equal_int ~expected:0 core.depth);
  it "should find a metavariable that evaluation can still meet" (fun () ->
      let core = Term.create () in
      let hole = Term.fresh_meta core in
      let body = function_ (Some (Term.Body (Term.Meta hole))) in
      let completed = add core "completed" body in
      core.scope.completed_globals <- Term.global_count core;
      let current = add core "current" body in
      let unfinished = add core "unfinished" (function_ None) in
      let expect expected id =
        assert_eq ~expected
          (Value_graph.may_hold_meta core (Term.VDef (id, [])))
      in
      expect false completed;
      expect true current;
      expect true unfinished;
      core.metas.(hole).solution <- Some (Term.VSort (Term.VOmega 0));
      expect false current);
  it "should leave out the metavariables that are already known" (fun () ->
      let core = Term.create () in
      let known = Term.fresh_meta core and other = Term.fresh_meta core in
      let flex id = Term.VFlex (id, []) in
      let expect expected metas =
        let value = Term.VRigid (0, Term.spine_of (List.map flex metas)) in
        assert_eq ~expected
          (Value_graph.may_hold_meta ~known:(( = ) known) core value)
      in
      expect false [ known; known ];
      expect true [ known; other ];
      core.metas.(other).solution <- Some (flex known);
      expect false [ known; other ]);
  it "should not decide about a graph that takes too long" (fun () ->
      let core = Term.create () in
      let rec tree depth =
        if depth = 0 then set
        else
          (* Build both sides so that the walk cannot share them. *)
          Term.App (tree (depth - 1), tree (depth - 1))
      in
      let search depth =
        let before = core.fuel in
        let found = Value_graph.may_hold_meta core (captured [] (tree depth)) in
        (found, before - core.fuel)
      in
      assert_eq ~expected:false (fst (search 10));
      assert_eq ~expected:(true, Value_graph.search_steps) (search 17);
      equal_int ~expected:0 core.depth)
