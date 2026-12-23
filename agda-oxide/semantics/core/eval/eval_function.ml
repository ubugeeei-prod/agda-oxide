module Interval = Eval_interval
module Limits = Eval_limits
module Lines = Eval_lines
module Operands = Eval_operands
module Readback = Eval_readback

(* A lattice expression in the fresh coordinate and its complement
   has empty uniform extent. Record which endpoints it covers, with
   one shared visit budget even for repeated subexpressions. *)
let endpoint_faces (engine : Operands.engine) st size face =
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
let rec transport_line (engine : Operands.engine) st names size line =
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
  if slots <= 1 || slots land 1 = 0 || not (Lines.glue_domain st domain) then
    env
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

(* One transport of a function along a line whose codomain at the fresh
   point [size] is [codomain]. [outer] binds the variables below [size].
   [slots] is the mask of variables the codomain reads, or -1. *)
type transported = {
  engine : Operands.engine;
  st : Term.t;
  size : int;
  outer : Term.operand list;
  slots : int;
  codomain : Term.closure;
}

let close_outer t body =
  Term.VLam (Term.explicit "i", { Term.env = t.outer; body })

let quote_line t value = Readback.quote_line t.engine t.st (t.size + 1) value

(* Abstract the two checked Set levels over the same fresh point. Keep the
   whole level for structural fallback. *)
let component_levels t level levels =
  match levels with
  | Term.Unknown_levels -> #(level, level)
  | Term.Open_levels (d, c) ->
      let line term =
        let value = t.engine.eval t.st t.codomain.Term.env term in
        close_outer t (Readback.quote t.engine t.st (t.size + 1) value)
      in
      let codomain_level = line c in
      let domain_level = line d in
      #(domain_level, codomain_level)
  | Term.Closed_levels (d, c) ->
      let constant n =
        Term.VLam
          ( Term.explicit "i",
            {
              Term.env = [ { Term.operand_raw = Term.VLevel (n, []) } ];
              Term.body = Term.Var 1;
            } )
      in
      #(constant d, constant c)

(* transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u, under [λ i]. The body names the four
   captures of [function_filler], starting immediately after its binders. *)
let filler_body id (names : Term.kan_names) =
  let max = Term.Def names.Term.endpoints.max in
  let extra depth k = Term.var (depth + k) in
  let point =
    Term.App
      ( Term.App (max, Term.Var 1),
        Term.App (Term.Def names.negation, Term.Var 0) )
  in
  let along k = Term.Lam (Term.explicit "j", Term.App (extra 2 k, point)) in
  List.fold_left
    (fun fn argument -> Term.App (fn, argument))
    (Term.Def id)
    [
      along 3;
      along 0;
      Term.App (Term.App (max, extra 1 1), Term.Var 0);
      extra 1 2;
    ]

(* The line of domains. When the codomain captures the same domain, return
   that line with the codomain rebound to its fresh level. *)
let domain_line t domain =
  let ordinary value = close_outer t (quote_line t value) in
  let env = bind_domain t.st t.size t.slots domain t.codomain.env in
  if env == t.codomain.env then #(ordinary domain, Null)
  else
    let line = Lines.close_component t.engine t.st t.size ordinary domain in
    #(line, This (line, { t.codomain with Term.env }))

(* The codomain as a family under [λ i] and [λ x], with the captures that the
   family reads after the argument. *)
let codomain_family t shared =
  let engine = t.engine and st = t.st and size = t.size in
  let abstract level closure =
    Term.Lam
      ( Term.explicit "x",
        Readback.quote_line engine st (level + 1)
          (engine.instantiate st closure (Term.VRigid (level, []))) )
  in
  let ordinary () = abstract (size + 1) t.codomain in
  let at index = Term.App (Term.var index, Term.Var 0) in
  match shared with
  | This (domain_line, closure) ->
      (* Quote under i, A and x. Supply the same A i as the
         filler uses, leaving all other dependencies under i. *)
      let family =
        close_outer t
          (Term.Lam (Term.explicit "A", abstract (size + 2) closure))
      in
      #( Term.App (at 2, at 3),
         [ { Term.operand_raw = family }; { Term.operand_raw = domain_line } ]
       )
  | Null ->
      let retain = Lines.retained_lines st in
      if size = 0 && not retain then #(ordinary (), [])
      else
        let family =
          if retain then
            Lines.close_component engine st size
              (fun _ -> close_outer t (ordinary ()))
              (Term.VLam (Term.explicit "x", t.codomain))
          else close_outer t (ordinary ())
        in
        #(at 2, [ { Term.operand_raw = family } ])

(* λ i → B i (v i), where v is the argument's filler, or the argument itself
   along the interval. *)
let result_line t shared filler argument =
  (* If B ignores x, the result line is just [λ i → B i]. Quote it
     under i alone. An unknown slot mask keeps the full application.
     The base still needs the filler at the initial endpoint. *)
  if t.slots land 1 = 0 then
    close_outer t
      (quote_line t
         (t.engine.instantiate t.st t.codomain (Term.VDef (Term.erased, []))))
  else
    let #(fn, captures) = codomain_family t shared in
    let #(arg, body) =
      match filler with
      | Null -> #(argument, Term.Var 1)
      | This filler -> #(filler, Term.App (Term.Var 1, Term.Var 0))
    in
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = { Term.operand_raw = arg } :: captures;
          Term.body = Term.App (fn, body);
        } )

(* Upstream's [doPiKanOp] for [transp], with [i] the fresh variable [size]
   and [A] and [B] the domain and codomain of the line there:
     transp (λ i → (x : A i) → B i x) φ f u
       = transp (λ i → B i (v i)) φ (f (v i0))
     where v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u.
   Along the interval, [v i] is [u]. [prepare] identifies the line when a
   later call may reuse it at another argument. *)
let transport_function ?(prepare = Null) (engine : Operands.engine) st id
    (names : Term.kan_names) size level levels face base
    (domain : [ `Fibrant of Term.value | `Interval ]) codomain argument =
  let outer = Operands.Identity_environment.make size in
  let slots =
    if
      st.Term.call_inference = Term.Unique
      && st.operand_capture = None
      && not (Operands.rewriting_active st)
    then Limits.term_slots 0 codomain.Term.body
    else -1
  in
  let t = { engine; st; size; outer; slots; codomain } in
  let #(domain_level, codomain_level) = component_levels t level levels in
  let #(filler, shared, template) =
    match domain with
    | `Interval -> #(Null, Null, Null)
    | `Fibrant domain ->
        let #(line, shared) = domain_line t domain in
        let body = filler_body id names in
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
        #(This filler, shared, template)
  in
  let line = result_line t shared filler argument in
  let start =
    match filler with
    | Null -> argument
    | This filler ->
        engine.apply st filler (Term.VDef (names.Term.endpoints.zero, []))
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
