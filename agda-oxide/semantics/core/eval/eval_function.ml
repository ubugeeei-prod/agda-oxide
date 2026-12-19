module Deferred = Eval_deferred
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Readback = Eval_readback
module Build = Operands.Build

(* Both syntax and values may describe an applied record. Check the
   complete visible head and ordinary arguments without forcing them. *)
let applied_record st id arity =
  arity > 0 && id >= 0 && id < st.Term.global_count && id <> st.faces.path
  &&
  let global = st.globals.(id) in
  match global.Term.definition with
  | Term.Datatype data ->
      data.record && data.defined && (not global.sealed)
      && data.parameters = arity
  | _ -> false

let record_spine st id limit spine =
  let rec arguments n = function
    | Term.EApp _ :: rest when n < limit -> arguments (n + 1) rest
    | [] -> applied_record st id n
    | _ -> false
  in
  arguments 0 spine

let glue_domain st = function
  | Term.VDef
      ( head,
        [
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
        ] ) -> (
      head >= 0
      && head < st.Term.global_count
      && (not st.globals.(head).sealed)
      &&
      match st.globals.(head).definition with
      | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
      | _ -> false)
  | _ -> false

let line_arguments = 20

let rec transport_field (engine : Operands.engine) st id size face level arg
    field =
  Term.charge st size;
  let outer = Operands.Identity_environment.make size in
  let line value =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = outer;
          Term.body = Readback.quote_line engine st (size + 1) value;
        } )
  in
  (* Quoting the field can unfold a whole partial equivalence or the
     family of a dependent pair before we need a single projection.
     Preserve independent parts even when the record is the domain
     of a function. The level still uses ordinary quotation. *)
  let argument =
    match arg with
    | Term.VDef (p, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
      when p = st.faces.path && p >= 0 && p < st.global_count
           && not st.globals.(p).sealed ->
        close_transport_line engine st size line arg
    | (Term.VDef (head, spine) | Term.VPi (_, Term.VDef (head, spine), _))
      when record_spine st head line_arguments spine ->
        close_transport_line engine st size line arg
    | _ when glue_domain st arg -> close_transport_line engine st size line arg
    | _ -> line arg
  in
  engine.apply_global st id
    [ line level; argument; face; Operands.force_operand st field ]

(* Abstract the fresh point of a line once for all its components. *)
and abstract_line ?(quote = Readback.quote) (engine : Operands.engine) st size =
  let env = Operands.Identity_environment.make size in
  fun value ->
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = quote engine st (size + 1) value } )

(* Rebuild the part of a line that reads the fresh interval variable.
   Keep independent values in the environment so closing a line does
   not unfold their proofs. *)
and close_transport_line (engine : Operands.engine) st size ordinary value =
  if Deferred.demand_enabled st then
    close_component engine st size ordinary value
  else ordinary value

and retained_lines st =
  st.Term.call_inference = Term.Lossy
  && st.operand_capture = None
  && not (Operands.rewriting_active st)

(* The same bounded abstraction works for the fields of a dependent pair
   and the result of a function. Preserve the original call on an independent
   subtree. Fall back to readback if a dependent call cannot be closed. *)
and close_dependent_line engine st size ordinary value =
  if retained_lines st then close_component engine st size ordinary value
  else close_transport_line engine st size ordinary value

and close_component (engine : Operands.engine) st size ordinary value =
  let exception Unsupported in
  let captures = Build.create () in
  let binder = Term.explicit "i" in
  let remaining = ref 256 in
  let max_environment = 40 in
  (* A dependent function can carry nested families with the same
     independent arguments. Give its closure more depth within the same
     visit and capture budgets. Captures are newest first until the
     environment is reversed. Slot zero belongs to the interval. *)
  let nested = match value with Term.VLam _ -> true | _ -> false in
  let max_depth = if nested then 16 else 6 in
  let capture value =
    let rec find cells index left =
      match cells with
      | [] -> Build.capture captures value 1
      | cell :: rest ->
          if cell.Term.operand_raw == value then Term.Var index
          else if left = 1 then Build.capture captures value 1
          else find rest (index - 1) (left - 1)
    in
    if (not nested) || captures.count < 8 then Build.capture captures value 1
    else find captures.captured captures.count 8
  in
  let rec read depth value =
    if depth > max_depth || captures.count >= 64 || !remaining = 0 then
      raise Unsupported;
    decr remaining;
    match value with
    | Term.VRigid (i, []) when i = size -> Term.Var 0
    | _ when Limits.component_fits engine st size value -> capture value
    | Term.VDef (head, spine) -> apply depth head 0 spine
    | Term.VLam (p, { Term.env; body }) ->
        let env = environment p body env in
        close depth env (Term.Lam (p, body)) None
    | Term.VPi (p, domain, { Term.env; body }) ->
        let env = environment p body env in
        close depth env
          (Term.Pi (p, Term.Var (List.length env), body))
          (Some domain)
    | Term.VCon (c, fields) when List.compare_length_with fields 8 <= 0 ->
        List.fold_right
          (fun v f ->
            let v = Operands.force_operand st v in
            Term.App (f, read (depth + 1) v))
          fields (Term.Con c)
    | _ -> raise Unsupported
  and environment p body env =
    if List.compare_length_with env max_environment <= 0 then env
    else
      (* Retain the prefix through the highest read. The Pi domain
           is already a value. Both open levels are scoped outside
           the binder, whereas the body has one additional variable. *)
      let mask =
        if Option.is_some p.Term.tactic then raise Unsupported;
        let slots = Limits.closure_slots body in
        match p.transport_levels with
        | Term.Open_levels (d, k) ->
            slots lor Limits.term_slots 0 d lor Limits.term_slots 0 k
        | Term.Unknown_levels | Term.Closed_levels _ -> slots
      in
      let rec prefix fuel mask cells =
        if mask = 0 then []
        else
          match cells with
          | x :: rest when fuel > 0 -> x :: prefix (fuel - 1) (mask lsr 1) rest
          | _ -> raise Unsupported
      in
      if mask < 0 then raise Unsupported;
      prefix max_environment mask env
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
      (fun x f -> Term.App (f, read (depth + 1) (Operands.force_operand st x)))
      env f
  and apply depth head n = function
    | [] -> Term.Def head
    | Term.EApp arg :: rest when n < line_arguments ->
        let fn = apply depth head (n + 1) rest in
        Term.App (fn, read (depth + 1) (Operands.force_operand st arg))
    | _ -> raise Unsupported
  in
  try
    let body = read 0 value in
    Term.VLam (binder, { Term.env = Build.environment captures; body })
  with Unsupported -> ordinary value

(* A lattice expression in the fresh coordinate and its complement
   has empty uniform extent. Record which endpoints it covers, with
   one shared visit budget even for repeated subexpressions. *)
and endpoint_faces (engine : Operands.engine) st size face =
  let rec collect fuel value =
    if fuel = 0 then #(0, 0)
    else
      match engine.force st value with
      | Term.VRigid (i, []) when i = size -> #(fuel, 1)
      | value -> (
          match Interval.interval_view st value with
          | Interval.Interval_complement x -> (
              match engine.force st x with
              | Term.VRigid (i, []) when i = size -> #(fuel, 2)
              | _ -> #(0, 0))
          | Interval.Interval_join (x, y) -> combine fuel true x y
          | Interval.Interval_meet (x, y) -> combine fuel false x y
          | _ -> #(0, 0))
  and combine fuel join x y =
    Term.tick st;
    let #(fuel, left) = collect (fuel - 1) x in
    let #(fuel, right) = collect fuel y in
    #(fuel, if join then left lor right else left land right)
  in
  let #(fuel, mask) = collect 32 face in
  fuel > 0 && mask = 3

(* What [transp] does on a line whose value at the fresh variable [size] is
   [line]. *)
and transport_line (engine : Operands.engine) st names size line =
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
    when let face = Operands.force_operand st face in
         st.Term.transp_proof
         && (match (Term.global st head).Term.definition with
            | Term.Primitive (Term.Kan (Term.Homogeneous_composition, system))
              ->
                system = names
            | _ -> false)
         && endpoint_faces engine st size face -> (
      let a = Operands.force_operand st a in
      let sides = Operands.force_operand st sides in
      let type_ = Operands.force_operand st type_ in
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
      let equiv = Operands.force_operand st equiv in
      let side = Operands.force_operand st side in
      let face = Operands.force_operand st face in
      let a = Operands.force_operand st a in
      let lt = Operands.force_operand st lt in
      let la = Operands.force_operand st la in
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
and type_in_universe (engine : Operands.engine) st level value =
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
            (Operands.arguments_of st spine)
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
              let point = Operands.force_operand st point in
              let line = Operands.force_operand st line in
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

(* Replace live references to the very same Glue value by a fresh
   level. Rebuild only the prefix through the last match. The slot
   mask bounds the walk, and a speculative match never forces a cell. *)
and bind_domain st size slots domain env =
  if slots <= 1 || slots land 1 = 0 || not (glue_domain st domain) then env
  else
    let rec bind mask env =
      match env with
      | cell :: rest when mask <> 0 ->
          let tail = bind (mask lsr 1) rest in
          if
            mask land 1 <> 0
            &&
            match Operands.peek_operand cell with
            | This v -> v == domain
            | Null -> false
          then { Term.operand_raw = Term.VRigid (size + 1, []) } :: tail
          else if tail == rest then env
          else cell :: tail
      | _ -> env
    in
    bind (slots lsr 1) env

(* The coordinate, family and Kan primitives determine the closed
   lines. A later use can have a different face, base and argument.
   The enclosing comparison owns the entries. Retractions distinguish
   different solutions at the same solve count. *)
let[@zero_alloc] find_function st id names family point =
  let rec find rows i =
    if i = Array.length rows then Null
    else
      match rows.(i) with
      | This entry
        when entry.Term.source_line == family
             && entry.coordinate = point && entry.transport_id = id
             && entry.kan == names ->
          rows.(i)
      | _ -> find rows (i + 1)
  in
  match st.Term.scope.function_lines with
  | This (solved, epoch, rows) when solved = st.solved && epoch = st.retractions
    ->
      find rows 0
  | _ -> Null

let remember_function st entry =
  let rows =
    match st.Term.scope.function_lines with
    | This (solved, epoch, rows)
      when solved = st.solved && epoch = st.retractions ->
        rows
    | _ ->
        let rows = Array.make 4 Null in
        st.scope.function_lines <- This (st.solved, st.retractions, rows);
        rows
  in
  Array.blit rows 0 rows 1 (Array.length rows - 1);
  rows.(0) <- This entry

let function_filler domain_line domain_level body face argument =
  Term.VLam
    ( Term.explicit "i",
      {
        Term.env =
          [
            domain_line;
            { Term.operand_raw = face };
            { Term.operand_raw = argument };
            domain_level;
          ];
        body;
      } )

let move_result (engine : Operands.engine) st id face base start line level =
  engine.apply_global st id [ level; line; face; engine.apply st base start ]

let resume_function (engine : Operands.engine) st (entry : Term.function_line)
    face base argument =
  Term.tick st;
  let filler =
    function_filler entry.domain_line entry.domain_level entry.filler_body face
      argument
  in
  let start =
    engine.apply st filler (Term.VDef (entry.kan.endpoints.zero, []))
  in
  move_result engine st entry.transport_id face base start entry.result_line
    entry.result_level

(* Upstream's [doPiKanOp] for [transp], with [i] the fresh variable [size]
   and [A] and [B] the domain and codomain of the line there:
     transp (λ i → (x : A i) → B i x) φ f u
       = transp (λ i → B i (v i)) φ (f (v i0))
     where v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u.
   Along the interval, [v i] is [u]. Abstract the two checked Set levels
   over the same fresh point. Keep the whole level for structural fallback. *)
let transport_function ?(prepare = Null) (engine : Operands.engine) st id
    (names : Term.kan_names) size level levels face base
    (domain : [ `Fibrant of Term.value | `Interval ]) codomain argument =
  let outer = Operands.Identity_environment.make size in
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
                Term.body = Readback.quote engine st (size + 1) value;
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
  (* Only [line] reads the outer variables. The filler itself names
     four captures, starting immediately after its own binders. *)
  let extra depth k = Term.var (depth + k) in
  let slots =
    if
      st.call_inference = Term.Unique
      && st.operand_capture = None
      && not (Operands.rewriting_active st)
    then Limits.term_slots 0 codomain.Term.body
    else -1
  in
  let close body = Term.VLam (binder "i", { Term.env = outer; body }) in
  let #(filler, shared, template) =
    match domain with
    | `Interval -> #(None, Null, Null)
    | `Fibrant domain ->
        let ordinary value =
          close (Readback.quote_line engine st (size + 1) value)
        in
        let env = bind_domain st size slots domain codomain.env in
        let #(line, shared) =
          if env == codomain.env then #(ordinary domain, Null)
          else
            let line = close_component engine st size ordinary domain in
            #(line, This (line, { codomain with Term.env }))
        in
        (* [i ∨ ~ j] under [λ i] and [λ j]. *)
        let point =
          Term.App
            ( Term.App (Term.Def max, Term.Var 1),
              Term.App (Term.Def names.negation, Term.Var 0) )
        in
        let along k = Term.Lam (binder "j", Term.App (extra 2 k, point)) in
        let body =
          applied (Term.Def id)
            [
              along 3;
              along 0;
              Term.App (Term.App (Term.Def max, extra 1 1), Term.Var 0);
              extra 1 2;
            ]
        in
        let domain_line = { Term.operand_raw = line } in
        let domain_level = { Term.operand_raw = domain_level } in
        let filler =
          function_filler domain_line domain_level body face argument
        in
        (* An unknown level would read the caller's level argument.
           A dependent result would capture this particular filler. *)
        let template =
          match prepare with
          | This _ when slots land 1 = 0 && levels <> Term.Unknown_levels ->
              This (domain_line, domain_level, body)
          | _ -> Null
        in
        #(Some filler, shared, template)
  in
  let line =
    (* If B ignores x, the result line is just [λ i → B i]. Quote it
       under i alone. An unknown slot mask keeps the full application.
       The base still needs the filler at the initial endpoint. *)
    if slots land 1 = 0 then
      close
        (Readback.quote_line engine st (size + 1)
           (engine.instantiate st codomain (Term.VDef (Term.erased, []))))
    else
      let abstract level closure =
        Term.Lam
          ( binder "x",
            Readback.quote_line engine st (level + 1)
              (engine.instantiate st closure (Term.VRigid (level, []))) )
      in
      let ordinary () = abstract (size + 1) codomain in
      let at index = Term.App (Term.var index, Term.Var 0) in
      let #(fn, captures) =
        match shared with
        | This (domain_line, closure) ->
            (* Quote under i, A and x. Supply the same A i as the
               filler uses, leaving all other dependencies under i. *)
            let family =
              close (Term.Lam (binder "A", abstract (size + 2) closure))
            in
            #( Term.App (at 2, at 3),
               [
                 { Term.operand_raw = family };
                 { Term.operand_raw = domain_line };
               ] )
        | Null ->
            let retain = retained_lines st in
            if size = 0 && not retain then #(ordinary (), [])
            else
              let family =
                if retain then
                  close_component engine st size
                    (fun _ -> close (ordinary ()))
                    (Term.VLam (binder "x", codomain))
                else close (ordinary ())
              in
              #(at 2, [ { Term.operand_raw = family } ])
      in
      let #(arg, body) =
        match filler with
        | None -> #(argument, Term.Var 1)
        | Some filler -> #(filler, Term.App (Term.Var 1, Term.Var 0))
      in
      Term.VLam
        ( binder "i",
          {
            Term.env = { Term.operand_raw = arg } :: captures;
            Term.body = Term.App (fn, body);
          } )
  in
  let start =
    match filler with
    | None -> argument
    | Some filler -> engine.apply st filler (Term.VDef (zero, []))
  in
  let result = move_result engine st id face base start line codomain_level in
  (match (prepare, template) with
  | ( This (source_line, coordinate, solved, epoch),
      This (domain_line, domain_level, filler_body) )
    when solved = st.solved && epoch = st.retractions ->
      remember_function st
        {
          Term.source_line;
          coordinate;
          transport_id = id;
          kan = names;
          domain_line;
          domain_level;
          filler_body;
          result_level = codomain_level;
          result_line = line;
        }
  | _ -> ());
  result
