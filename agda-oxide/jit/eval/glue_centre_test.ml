module Fixture = Glue_fixture_test

let describe, require, fail, assert_eq =
  Test.(describe, require, fail, assert_eq)

module Glue = Eval_jit.Glue

let cell, lam, app, point = Fixture.(cell, lam, app, point)

let fixture, ordinary, install, measure, check_hit, check_miss =
  Fixture.(fixture, ordinary, install, measure, check_hit, check_miss)

(* Projecting the proof calls a two-argument copattern. Its result is
   the partial function [fibre x]. The solved meta determines which
   argument survives the two centre projections. *)
let endpoints ?(forward = lam point) ?(discard = fun x -> x) selected st add
    pair =
  let function_ name tree =
    add name
      (Term.Function { tree = Some tree; builtin = None; constant = None })
  in
  let define name body =
    function_ name (Term.Bind (Term.Bind (Term.Body body)))
  in
  let meta = Term.fresh_meta st in
  st.metas.(meta).solution <- Some (Eval.eval st [] (lam (lam selected)));
  let x = Term.Var 1 in
  let centre = Term.App (Term.App (Term.Meta meta, x), point) in
  let fibre = define "fibre" (pair (pair centre x) (discard x)) in
  let auxiliary = define "proof" (app fibre [ point ]) in
  let tree = Term.Copattern { record = auxiliary; fields = [: auxiliary :] } in
  let owner = function_ "equivalence" (Term.Bind (Term.Bind tree)) in
  let ty = Term.Var 2 in
  let right = pair ty (pair ty (app owner [ ty; ty ])) in
  let eq = Eval.eval st [] (pair forward (lam point)) in
  (cell eq, right)

let () =
  describe "EvalJIT Glue fibre centres" @@ fun it ->
  it "should forward a fresh record transport through the checked fibre proof"
    (fun () ->
      let st, transport, names, size, family =
        fixture ~endpoints:(endpoints point) ()
      in
      let t = Glue.create () in
      (* The first evaluation discovers demand sites. Never skip that effect. *)
      install t st transport names size family;
      assert_eq ~expected:0 (Glue.endpoint_plans t);
      let base = Term.VFlex (Term.fresh_meta st, []) in
      let run () =
        match Glue.run t st ~transport ~names ~size ~family ~base with
        | This value -> value
        | Null -> fail "miss on witnessed branch inputs"
      in
      let expected =
        measure st 128 0 (fun () ->
            ordinary st transport names size family base)
      in
      install t st transport names size family;
      assert_eq ~expected:1 (Glue.endpoint_plans t);
      assert_eq ~expected (measure st 128 0 run);
      (match (run (), run ()) with
      | ( Term.VDef (id, (Term.EApp x :: Term.EApp _ :: Term.EApp a :: _ as xs)),
          Term.VDef (_, (Term.EApp _ :: Term.EApp _ :: Term.EApp b :: _ as ys))
        ) ->
          assert_eq ~expected:transport id;
          require (base == Eval.force_operand st x) "lost the live blocker";
          require (xs != ys && a != b) "shared neutral transport or type line"
      | _ -> fail "lost the neutral transport");
      check_hit t st transport names size family;
      Glue.clear t;
      assert_eq ~expected:0 (Glue.endpoint_plans t));
  it "should preserve every resource exit around the forward call and the proof"
    (fun () ->
      let forward = lam (Term.App (lam point, point)) in
      let st, transport, names, size, family =
        fixture ~endpoints:(endpoints ~forward point) ()
      in
      let t = Glue.create () and base = Term.VRigid (2, []) in
      let ordinary () = ordinary st transport names size family base in
      ignore (ordinary ());
      let resumed () =
        match Glue.run t st ~transport ~names ~size ~family ~base with
        | This x -> x
        | Null -> ordinary ()
      in
      for available = 0 to 16 do
        let depth = st.max_depth - available in
        Glue.clear t;
        ignore
          (measure st 128 depth (fun () ->
               install t st transport names size family));
        if available = 16 then assert_eq ~expected:1 (Glue.endpoint_plans t);
        for fuel = 0 to 24 do
          assert_eq
            ~expected:(measure st fuel depth ordinary)
            (measure st fuel depth resumed)
        done
      done);
  it "should use the centre alone when transport reduces to its image"
    (fun () ->
      let st, transport, names, size, family =
        fixture ~endpoints:(endpoints point) ~applied_record:false ()
      in
      let base = Term.VRigid (8, []) in
      let result = ordinary st transport names size family base in
      require (result == base) "expected transport at a base type";
      let t = Glue.create () in
      install t st transport names size family;
      assert_eq ~expected:1 (Glue.endpoint_plans t);
      check_hit t st transport names size family;
      st.solved <- st.solved + 1;
      check_miss t st transport names size family);
  it "should bound analysis of discarded fields including solved metas"
    (fun () ->
      let deep st add pair =
        let id = Term.fresh_meta st in
        st.metas.(id).solution <- Some (Eval.eval st [] (lam point));
        let rec wrap n x =
          if n = 0 then x else wrap (n - 1) (Term.App (Term.Meta id, x))
        in
        endpoints ~discard:(wrap 256) point st add pair
      in
      let st, transport, names, size, family = fixture ~endpoints:deep () in
      ignore (ordinary st transport names size family Term.zero_level);
      let t = Glue.create () in
      install t st transport names size family;
      assert_eq ~expected:0 (Glue.endpoint_plans t);
      check_hit t st transport names size family);
  it "should decline an unrelated centre and a discarded unsolved call"
    (fun () ->
      let unresolved st add pair =
        let id = Term.fresh_meta st in
        endpoints
          ~discard:(fun x -> Term.App (Term.Meta id, x))
          point st add pair
      in
      List.iter
        (fun endpoints ->
          let st, transport, names, size, family = fixture ~endpoints () in
          ignore (ordinary st transport names size family Term.zero_level);
          let t = Glue.create () in
          install t st transport names size family;
          assert_eq ~expected:0 (Glue.endpoint_plans t);
          check_hit t st transport names size family)
        [ endpoints (Term.Var 1); unresolved ])
