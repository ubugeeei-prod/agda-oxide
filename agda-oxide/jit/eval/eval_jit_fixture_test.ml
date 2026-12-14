let apply k args =
  List.fold_left (fun fn x -> Term.App (fn, x)) (Term.Def k) args

let binder = Term.explicit "x"

let fixture ?(captured = []) ?(definition = Term.Axiom) make =
  let st = Term.create ~eval_mode:Term.Native () in
  let head =
    Term.add_global st ~name:"candidate" ~type_:(Term.Def Term.level_zero)
      ~type_value:Term.zero_level definition
  in
  let meta = Term.fresh_meta st in
  let observed =
    Some
      (Eval.eval st captured (Term.Lam (binder, Term.Lam (binder, make head))))
  in
  st.metas.(meta).solution <- observed;
  st.scope.opening_at <- st.solved;
  st.faces <- { st.faces with path = head };
  (st, head, meta, observed)

let env =
  [
    { Term.operand_raw = Term.VRigid (0, []) };
    { Term.operand_raw = Term.VRigid (1, []) };
  ]

let path h =
  apply h [ Term.Var 1; Term.Lam (binder, Term.Var 2); Term.Var 0; Term.Var 1 ]

let prepare ?(slot_calls = false) st meta observed =
  match
    Eval_jit.prepare ~slot_calls
      (Eval_jit.Rules.cubical st)
      st ~meta ~arity:2 ~observed
  with
  | None -> failwith "missing specializable solution"
  | Some p -> p

(* The generator and its consumer build independent, matching checkers. *)
let cases =
  let plain k = apply k [ Term.Var 0; Term.Var 0; Term.Var 1; Term.Var 0 ] in
  let names : Term.kan_names =
    { interval = 0; endpoints = Term.no_faces.endpoints; negation = 0 }
  in
  let transport = Term.Primitive (Term.Kan (Term.Transport, names)) in
  [:
    ("neutral variables", Term.Axiom, plain);
    ("neutral expression", Term.Axiom, path);
    ("transport variables", transport, plain);
    ("transport expression", transport, path);
    ("direct slot calls", Term.Axiom, fun _ -> Term.App (Term.Var 1, Term.Var 0));
    ( "aliased slot calls",
      Term.Axiom,
      fun _ -> Term.App (Term.Var 0, Term.Var 0) );
    ( "nested slot calls",
      Term.Axiom,
      fun _ -> Term.App (Term.Var 0, Term.App (Term.Var 1, Term.Var 0)) );
  :]

let make (_, definition, body) =
  let st, head, meta, observed = fixture ~definition body in
  (match definition with
  | Term.Primitive _ ->
      st.faces <- { st.faces with path = -1; transport = head }
  | _ -> ());
  (st, meta, prepare ~slot_calls:true st meta observed)

module Edge = Eval_jit.Edge

let edge_cases =
  [:
    ("forward a read", false, 0);
    ("drop a read", false, 1);
    ("forward a call", true, 0);
    ("drop a spine extension", true, 1);
  :]

let make_edge ~nested ~capture =
  let argument =
    if nested then Term.App (Term.Var 0, Term.Var 0) else Term.Var 0
  in
  let st, h, meta, solution =
    fixture (fun _ -> Term.App (Term.Var 1, argument))
  in
  let base = prepare ~slot_calls:true st meta solution in
  let profile = Option.get (Edge.create ~limit:1 base) in
  let outer = Eval.eval st env (Term.Lam (binder, Term.Var capture)) in
  let input =
    [ { Term.operand_raw = Term.VDef (h, []) }; { Term.operand_raw = outer } ]
  in
  if not (Edge.record profile st input) then failwith "open window";
  match
    Edge.select profile ~windows:1 ~saving_per_hit:1 ~extra_per_miss:0 ~setup:0
  with
  | None -> failwith "missing edge version"
  | Some (plan, _) -> (st, h, meta, base, plan)
