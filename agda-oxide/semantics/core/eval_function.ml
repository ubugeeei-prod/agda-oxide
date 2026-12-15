module Build = Eval_operands.Build

let rec transport_field (engine : Eval_operands.engine) st id size face level
    arg field =
  Term.charge st size;
  let outer =
    List.init size (fun i ->
        { Term.operand_raw = Term.VRigid (size - 1 - i, []) })
  in
  let line value =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = outer;
          Term.body = Eval_readback.quote_line engine st (size + 1) value;
        } )
  in
  engine.apply_global st id
    [ line level; line arg; face; Eval_operands.force_operand st field ]

(* Abstract the fresh point of a line once for all its components. *)
and abstract_line (engine : Eval_operands.engine) st size =
  let env =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  fun value ->
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = Eval_readback.quote engine st (size + 1) value }
      )

(* Rebuild the part of a line that reads the fresh interval variable.
   Keep independent values in the environment so closing a line does
   not unfold their proofs. *)
and close_transport_line (engine : Eval_operands.engine) st size ordinary value
    =
  if not (Eval_deferred.demand_enabled st) then ordinary value
  else
    let exception Unsupported in
    let captures = Build.create () in
    let binder = Term.explicit "i" in
    let remaining = ref 256 in
    let rec read depth value =
      if depth > 6 || captures.count >= 64 || !remaining = 0 then
        raise Unsupported;
      decr remaining;
      match value with
      | Term.VRigid (i, []) when i = size -> Term.Var 0
      | _ when Eval_limits.transport_bound engine st value <= size ->
          Build.capture captures value 1
      | Term.VDef (head, spine) -> apply depth head 0 spine
      | Term.VLam (p, { Term.env; body })
        when List.compare_length_with env 40 <= 0 ->
          close depth env (Term.Lam (p, body)) None
      | Term.VPi (p, domain, { Term.env; body })
        when List.compare_length_with env 40 <= 0 ->
          close depth env
            (Term.Pi (p, Term.Var (List.length env), body))
            (Some domain)
      | Term.VCon (c, fields) when List.compare_length_with fields 8 <= 0 ->
          List.fold_right
            (fun v f ->
              let v = Eval_operands.force_operand st v in
              Term.App (f, read (depth + 1) v))
            fields (Term.Con c)
      | _ -> raise Unsupported
    and close depth env body domain =
      (* Each wrapper binds one captured value. The oldest capture
         comes first in the application. A Pi binds its domain outside
         all the captures, leaving the original binder terms in scope. *)
      let f = List.fold_left (fun t _ -> Term.Lam (binder, t)) body env in
      let f =
        match domain with
        | None -> f
        | Some v -> Term.App (Term.Lam (binder, f), read (depth + 1) v)
      in
      List.fold_right
        (fun x f ->
          Term.App (f, read (depth + 1) (Eval_operands.force_operand st x)))
        env f
    and apply depth head n = function
      | [] -> Term.Def head
      | Term.EApp arg :: rest when n < 20 ->
          let fn = apply depth head (n + 1) rest in
          Term.App (fn, read (depth + 1) (Eval_operands.force_operand st arg))
      | _ -> raise Unsupported
    in
    try
      let body = read 0 value in
      Term.VLam (binder, { Term.env = Build.environment captures; body })
    with Unsupported -> ordinary value

and endpoint_faces (engine : Eval_operands.engine) st size face =
  let positive v =
    match engine.force st v with Term.VRigid (i, []) -> i = size | _ -> false
  in
  let negative v =
    match Eval_interval.interval_view st (engine.force st v) with
    | Eval_interval.Interval_complement i -> positive i
    | _ -> false
  in
  match Eval_interval.interval_view st (engine.force st face) with
  | Eval_interval.Interval_join (x, y) ->
      (positive x && negative y) || (negative x && positive y)
  | _ -> false

(* What [transp] does on a line whose value at the fresh variable [size] is
   [line]. *)
and transport_line (engine : Eval_operands.engine) st names size line =
  match line with
  | Term.VSort (Term.VUniverse _) -> `Base
  | Term.VDef (head, (Term.EApp _ :: _ as parameters))
    when match (Term.global st head).Term.definition with
         | Term.Datatype data ->
             data.Term.defined && (not data.record) && data.indices = 0
             && List.compare_length_with parameters data.parameters = 0
             && List.for_all
                  (function Term.EApp _ -> true | _ -> false)
                  parameters
             && type_in_universe engine st (size + 1) line
         | _ -> false ->
      `Data (head, parameters)
  | Term.VDef
      ( head,
        [ Term.EApp a; Term.EApp sides; Term.EApp face; Term.EApp type_; _ ] )
    when let face = Eval_operands.force_operand st face in
         st.Term.transp_proof
         && (match (Term.global st head).Term.definition with
            | Term.Primitive (Term.Kan (Term.Homogeneous_composition, system))
              ->
                system = names
            | _ -> false)
         && endpoint_faces engine st size face -> (
      let a = Eval_operands.force_operand st a in
      let sides = Eval_operands.force_operand st sides in
      let type_ = Eval_operands.force_operand st type_ in
      match engine.force st type_ with
      | Term.VSort (Term.VUniverse la) -> (
          (* Opening a dependent function on all three edges substitutes a
             fresh transport filler into the codomain each time. Nested
             compositions can expand that work exponentially. Keep the
             original neutral transport until we can share those fillers. *)
          match engine.force st a with
          | Term.VPi (_, _, codomain) when Term.free_in 0 codomain.Term.body ->
              `Stuck
          | _ -> `Universe (la, sides, a))
      | _ -> `Stuck)
  | Term.VDef
      ( head,
        [
          Term.EApp equiv;
          Term.EApp side;
          Term.EApp face;
          Term.EApp a;
          Term.EApp lt;
          Term.EApp la;
        ] ) -> (
      let equiv = Eval_operands.force_operand st equiv in
      let side = Eval_operands.force_operand st side in
      let face = Eval_operands.force_operand st face in
      let a = Eval_operands.force_operand st a in
      let lt = Eval_operands.force_operand st lt in
      let la = Eval_operands.force_operand st la in
      match st.globals.(head).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue_type kit, _))
        when endpoint_faces engine st size face ->
          `Glue (kit, la, lt, a, side, equiv)
      | _ -> `Stuck)
  | Term.VDef (head, []) when not st.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype
          { Term.parameters = 0; Term.indices = 0; Term.record = false; _ } ->
          `Base
      | Term.Datatype
          {
            Term.parameters = 0;
            Term.record = true;
            Term.projections = [||];
            _;
          } ->
          `Base
      | Term.Primitive (Term.Text_type _ | Term.Word_type) -> `Base
      | Term.Primitive Term.Level_type when not st.level_universe -> `Base
      | _ -> `Stuck)
  | Term.VPi (binder, domain, codomain) -> (
      let domain = engine.force st domain in
      match domain with
      | Term.VDef (head, []) when head = names.Term.interval ->
          `Function (binder, `Interval, codomain)
      | _
        when binder.Term.transport_levels <> Term.Unknown_levels
             || type_in_universe engine st (size + 1) domain ->
          `Function (binder, `Fibrant domain, codomain)
      | _ -> `Stuck)
  | _ -> `Stuck

(* Whether the type [value] is known to live in [Set ℓ] for some [ℓ].
   Upstream transports a function's argument only along such a domain or
   along the interval. Without checked levels a variable or a stuck
   application counts as unknown. [level] is a fresh level for the codomain of a
   function type. *)
and type_in_universe (engine : Eval_operands.engine) st level value =
  Term.tick st;
  match engine.force st value with
  | Term.VSort (Term.VUniverse _) -> true
  | Term.VDef (head, spine) when not st.Term.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> (
          (* A saturated Glue type lives in the universe of its side. *)
          match spine with
          | [
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
          ] ->
              true
          | _ -> false)
      | Term.Datatype _ | Term.Axiom
      | Term.Primitive (Term.Text_type _ | Term.Word_type | Term.Level_type) ->
          let rec target type_ = function
            | [] -> (
                match engine.force st type_ with
                | Term.VSort (Term.VUniverse _) ->
                    not
                      (st.level_universe
                      && st.globals.(head).Term.definition
                         = Term.Primitive Term.Level_type)
                | _ -> false)
            | argument :: rest -> (
                match engine.force st type_ with
                | Term.VPi (_, _, closure) ->
                    target (engine.instantiate st closure argument) rest
                | _ -> false)
          in
          target st.globals.(head).Term.type_value
            (Eval_operands.arguments_of st spine)
      | Term.Primitive Term.Path_apply -> (
          (* [p r] for [p : PathP A x y] is in [A r]. *)
          match spine with
          | [
           Term.EApp point;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp line;
           Term.EApp _;
          ] -> (
              let point = Eval_operands.force_operand st point in
              let line = Eval_operands.force_operand st line in
              match engine.force st (engine.apply st line point) with
              | Term.VSort (Term.VUniverse _) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | Term.VPi (_, domain, closure) -> (
      let codomain = engine.instantiate st closure (Term.VRigid (level, [])) in
      type_in_universe engine st (level + 1) codomain
      &&
      match engine.force st domain with
      | Term.VDef (head, []) -> (
          match st.globals.(head).Term.definition with
          | Term.Primitive Term.Interval_type -> true
          | _ -> type_in_universe engine st (level + 1) domain)
      | domain -> type_in_universe engine st (level + 1) domain)
  | _ -> false

(* Upstream's [doPiKanOp] for [transp], with [i] the fresh variable [size]
   and [A] and [B] the domain and codomain of the line there:
     transp (λ i → (x : A i) → B i x) φ f u
       = transp (λ i → B i (v i)) φ (f (v i0))
     where v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u.
   Along the interval, [v i] is [u]. Abstract the two checked Set levels
   over the same fresh point. Keep the whole level for structural fallback. *)
and transport_function (engine : Eval_operands.engine) st id
    (names : Term.kan_names) size level levels face base
    (domain : [ `Fibrant of Term.value | `Interval ]) codomain argument =
  let outer =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  let { Term.zero; Term.max; _ } = names.Term.endpoints in
  let binder = Term.explicit in
  let domain_level, codomain_level =
    match levels with
    | Term.Unknown_levels -> (level, level)
    | Term.Open_levels (d, c) ->
        let line term =
          let value = engine.eval st codomain.Term.env term in
          Term.VLam
            ( binder "i",
              {
                Term.env = outer;
                Term.body = Eval_readback.quote engine st (size + 1) value;
              } )
        in
        (line d, line c)
    | Term.Closed_levels (d, c) ->
        let constant n =
          Term.VLam
            ( binder "i",
              {
                Term.env = [ { Term.operand_raw = Term.VLevel (n, []) } ];
                Term.body = Term.Var 1;
              } )
        in
        (constant d, constant c)
  in
  let applied fn arguments =
    List.fold_left (fun fn argument -> Term.App (fn, argument)) fn arguments
  in
  (* Closures below see the [size] outer variables and then the extra
     values listed after them, so under [depth] binders extra [k] is
     [Var (depth + size + k)]. *)
  let extra depth k = Term.Var (depth + size + k) in
  let filler =
    match domain with
    | `Interval -> None
    | `Fibrant domain ->
        let line =
          Term.VLam
            ( binder "i",
              {
                Term.env = outer;
                Term.body = Eval_readback.quote_line engine st (size + 1) domain;
              } )
        in
        (* [i ∨ ~ j] under [λ i] and [λ j]. *)
        let point =
          Term.App
            ( Term.App (Term.Def max, Term.Var 1),
              Term.App (Term.Def names.negation, Term.Var 0) )
        in
        let along k = Term.Lam (binder "j", Term.App (extra 2 k, point)) in
        Some
          (Term.VLam
             ( binder "i",
               {
                 Term.env =
                   outer
                   @ [
                       { Term.operand_raw = line };
                       { Term.operand_raw = face };
                       { Term.operand_raw = argument };
                       { Term.operand_raw = domain_level };
                     ];
                 Term.body =
                   applied (Term.Def id)
                     [
                       along 3;
                       along 0;
                       Term.App (Term.App (Term.Def max, extra 1 1), Term.Var 0);
                       extra 1 2;
                     ];
               } ))
  in
  (* Domain and codomain can contain many copies of the same graph.
     Share completed reads as for field lines. The codomain is under
     the interval point and the function argument. *)
  let codomain =
    Term.Lam
      ( binder "x",
        Eval_readback.quote_line engine st (size + 2)
          (engine.instantiate st codomain (Term.VRigid (size + 1, []))) )
  in
  let line, start =
    match filler with
    | None ->
        ( Term.VLam
            ( binder "i",
              {
                Term.env = outer @ [ { Term.operand_raw = argument } ];
                Term.body = Term.App (codomain, extra 1 0);
              } ),
          argument )
    | Some filler ->
        ( Term.VLam
            ( binder "i",
              {
                Term.env = outer @ [ { Term.operand_raw = filler } ];
                Term.body = Term.App (codomain, Term.App (extra 1 0, Term.Var 0));
              } ),
          engine.apply st filler (Term.VDef (zero, [])) )
  in
  engine.apply_global st id
    [ codomain_level; line; face; engine.apply st base start ]
