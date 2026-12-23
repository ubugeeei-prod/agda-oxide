module Fields = Copatterns_path_fields

(* One endpoint of a path into a record that copatterns define. *)
type face = {
  state : Session.state;
  (* Where to report a difference. *)
  head : int;
  endpoint : string;
  (* The scope at the endpoint. It ends with the arguments and intervals that
     follow the interval of the path. *)
  ctx : Session.ctx;
  interval : int;
  (* Field helpers that were already checked at both endpoints. *)
  by_clause : int list;
}

(* A field to compare: the value that its helper computes, and the one that
   the declared endpoint has. *)
type field = {
  helper : int;
  domain : Term.value;
  actual : Term.value;
  expected : Term.value;
}

let equate_typed (e : Session.state) (ctx : Session.ctx) domain actual expected
    =
  Unify.equate_argument e.core
    ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
    ctx.level domain actual expected [@nontail]

let equate_field face { domain; actual; expected; _ } =
  equate_typed face.state face.ctx domain actual expected

let refresh_field (e : Session.state) scope field =
  let domain = Session.refresh e scope field.domain in
  let actual = Session.refresh e scope field.actual in
  let expected = Session.refresh e scope field.expected in
  { field with domain; actual; expected }

let equate_untyped face { actual; expected; _ } =
  Unify.equate face.state.Session.core face.ctx.level actual expected

(* Compare two functions at one argument. *)
let equate_applied (e : Session.state) scope field codomain argument =
  equate_typed e scope codomain
    (Eval.apply e.core field.actual argument)
    (Eval.apply e.core field.expected argument)

let compare_cells (e : Session.state) ctx head data spine branches
    (check_at @ local) =
  let cases = Indices.path_cases e ctx head ~direct:true data spine in
  if Array.length cases = 0 || Array.length cases <> Iarray.length branches then
    raise Term.Mismatch;
  for ordinal = 0 to Array.length cases - 1 do
    let _, count, outcome = cases.(ordinal) in
    Term.tick e.core;
    match (Iarray.get branches ordinal, outcome) with
    | Some (fields, _), Indices.Refined (scope, value) when fields = count ->
        check_at scope value
    | _ -> raise Term.Mismatch
  done

(* Whether a split on the datatype can be compared constructor by
   constructor. *)
let has_plain_cells (e : Session.state) data =
  Fields.replay_cells e data
  && (Term.datatype_info e.core data).Term.indices = 0

(* Compare a function-valued field where the natural at [slot] is [value].
   The outer split can reveal a different field domain in each branch.
   Only replay cells if the helper actually splits the field argument in this
   branch. An unsplit function still needs ordinary conversion. *)
let compare_refined face field (binder : Term.binder) input slot
    (inner : Session.ctx) value =
  let e = face.state in
  let input = Session.refresh e inner input in
  match Fields.refutation e (inner.level + 1) inner.level input with
  | Some _ -> ()
  | None -> (
      let field = refresh_field e inner field in
      let compare_whole () =
        equate_typed e inner field.domain field.actual field.expected
      in
      match Eval.force e.core input with
      | Term.VDef (data, spine)
        when (not binder.irrelevant) && has_plain_cells e data -> (
          let constructor =
            match value with
            | Term.VLit (Term.Nat 0) -> e.core.nat_zero
            | Term.VCon (id, _) -> id
            | _ -> raise Term.Mismatch
          in
          match
            Fields.field_split ~under:(slot, constructor) e field.helper
              (face.ctx.level + 1) data
          with
          | None -> compare_whole ()
          | Some branches ->
              compare_cells e inner face.head data spine branches
                (fun scope argument ->
                  let codomain =
                    Session.instantiate_pi e field.domain argument
                  in
                  equate_applied e scope field codomain argument))
      | _ -> compare_whole ())

let compare_function face field (binder : Term.binder) input codomain =
  let { state = e; ctx; _ } = face in
  let check_at scope argument =
    let codomain = Eval.instantiate e.core codomain argument in
    equate_applied e scope field codomain argument
  in
  let is_natural data = Session.builtin e "NATURAL" = Some data in
  let split =
    match Eval.force e.core input with
    | Term.VDef (data, spine)
      when (not binder.irrelevant)
           && (is_natural data || Fields.replay_cells e data) ->
        Option.map
          (fun branches -> (data, spine, branches))
          (Fields.field_split e field.helper (ctx.level + 1) data)
    | _ -> None
  in
  match split with
  | Some (data, [], branches)
    when is_natural data && Fields.covers_naturals e data branches ->
      let predecessor = { Term.operand_raw = Term.VRigid (ctx.level, []) } in
      check_at ctx (Term.VLit (Term.Nat 0));
      check_at
        (Session.bind e ctx "" binder input)
        (Term.VCon (e.core.nat_suc, [ predecessor ]))
  | Some (data, spine, branches) when has_plain_cells e data ->
      compare_cells e ctx face.head data spine branches check_at
  | _ -> (
      match Fields.outer_natural e ctx face.interval field.helper with
      | None -> equate_field face field
      | Some slot ->
          Fields.refine_natural e ctx slot (fun inner value ->
              compare_refined face field binder input slot inner value))

let compare_path face field =
  let { state = e; ctx; _ } = face in
  let compare_at (scope : Session.ctx) actual expected =
    let fresh = Term.VRigid (scope.level, []) in
    Unify.equate e.core (scope.level + 1)
      (Eval.apply e.core actual fresh)
      (Eval.apply e.core expected fresh)
  in
  (* Replay only a complete split on a natural before the outer path. Compare
     the entire inner path in each branch, keeping its interval fresh even
     under suc. *)
  match Fields.outer_split ~complete:true e ctx face.interval field.helper with
  | None -> compare_at ctx field.actual field.expected
  | Some (slot, count) ->
      Fields.refine_cases e ctx slot count (fun inner _ ->
          compare_at inner
            (Session.refresh e inner field.actual)
            (Session.refresh e inner field.expected))

(* The helpers of a field that copatterns define in turn. A whole no-eta value
   at the same type still needs conversion. *)
let nested_helpers (e : Session.state) helper record =
  let rec leaf = function
    | Term.Bind tree -> leaf tree
    | Term.Copattern { record = id; fields } when id = record ->
        Some (Iarray.to_array fields)
    | _ -> None
  in
  match Session.Ids.find_opt e.session.copattern_fields helper with
  | Some (id, fields) when id = record -> Some fields
  | _ -> (
      match (Term.global e.core helper).Term.definition with
      | Term.Function { Term.tree = Some tree; _ } -> leaf tree
      | _ -> None)

let is_glue_type (e : Session.state) data =
  match (Term.global e.core data).Term.definition with
  | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
  | _ -> false

let refuse_field face { actual; expected; _ } =
  let { state = e; ctx; head; endpoint; _ } = face in
  Session.fail e head
    (Printf.sprintf "%s != %s at the endpoint %s of the path"
       (Session.show e ctx actual)
       (Session.show e ctx expected)
       (if endpoint = "IZERO" then "i0" else "i1"))

(* Compare two values of a record field by field, in telescope order. *)
let rec compare_record face (info : Term.datatype) helpers parameters actual
    expected =
  let e = face.state in
  let constructor = Term.global e.core info.constructors.(0) in
  let telescope =
    ref
      (List.fold_left (Session.instantiate_pi e) constructor.Term.type_value
         parameters)
  in
  let rec is_checked helper = function
    | [] -> false
    | checked :: rest ->
        Term.tick e.core;
        checked = helper || is_checked helper rest
  in
  Array.iteri
    (fun index projection ->
      Term.tick e.core;
      let helper = helpers.(index) in
      let actual = Eval.project e.core actual index projection in
      let domain =
        match Eval.force e.core !telescope with
        | Term.VPi (_, domain, _) -> domain
        | _ -> raise (Term.Internal "record constructor telescope")
      in
      telescope := Session.instantiate_pi e !telescope actual;
      if
        not
          (Term.irrelevant_field info index || is_checked helper face.by_clause)
      then (
        let expected = Eval.project e.core expected index projection in
        let field = { helper; domain; actual; expected } in
        Term.set_origin e.core face.head;
        try compare_field face field
        with Term.Mismatch -> refuse_field face field))
    info.projections

and compare_field face field =
  let { state = e; ctx; _ } = face in
  let paired = Fields.paired_naturals e ctx face.interval field.helper in
  match (paired, Session.path_type e field.domain) with
  | Some (first, second, zero, successor), _ ->
      Fields.refine_natural e ctx second (fun inner value ->
          let count = match value with Term.VLit _ -> zero | _ -> successor in
          Fields.refine_cases e inner first count (fun scope _ ->
              let { domain; actual; expected; _ } =
                refresh_field e scope field
              in
              equate_typed e scope domain actual expected))
  | None, Some _ -> compare_path face field
  | None, None -> (
      match Eval.force e.core field.domain with
      | Term.VDef (data, spine) -> compare_data face field data spine
      | Term.VPi (binder, input, codomain) ->
          compare_function face field binder input codomain
      | _ -> equate_untyped face field)

and compare_data face field data spine =
  let e = face.state in
  match Session.datatype_of e data with
  | Some ({ Term.record = true; _ } as info) -> (
      match nested_helpers e field.helper data with
      | None -> equate_untyped face field
      | Some helpers ->
          let depth = Term.depth e.core in
          Term.enter e.core;
          let parameters =
            Context.take info.parameters (Session.arguments_of_spine e spine)
          in
          compare_record face info helpers parameters field.actual
            field.expected;
          Term.restore_depth e.core depth)
  (* Compare the partial arguments of glued values on each face of their
     common extent. *)
  | _ when is_glue_type e data -> equate_field face field
  | _ -> equate_untyped face field

(* Bind the [remaining] arguments and intervals after the endpoint. A path
   between functions still takes arguments before projection. *)
let rec open_face (e : Session.state) head (ctx : Session.ctx) env result
    expected remaining =
  if remaining = 0 then (ctx, env, result, expected)
  else
    let fresh = Term.VRigid (ctx.level, []) in
    Term.tick e.core;
    let binder, domain, target =
      match Eval.force e.core result with
      | Term.VPi (binder, domain, closure) ->
          (binder, domain, Eval.instantiate e.core closure fresh)
      | result -> (
          match Session.path_type e result with
          | None ->
              Session.unsupported e head
                "a varying path head at a record boundary"
          | Some (_, family, _, _) ->
              let interval = Session.interval_type e head in
              (Term.explicit "", interval, Eval.apply e.core family fresh))
    in
    open_face e head
      (Session.bind e ctx "" binder domain)
      ({ Term.operand_raw = fresh } :: env)
      target
      (Eval.apply e.core expected fresh)
      (remaining - 1)

let check_endpoint (e : Session.state) head
    (boundary : Session.Record_boundary.t) endpoint expected =
  let { Session.Record_boundary.outer; later; record; info; _ } = boundary in
  let point =
    match Session.builtin e endpoint with
    | Some id -> Term.VDef (id, [])
    | None -> Session.fail e head ("a path needs the " ^ endpoint ^ " builtin")
  in
  (* Check a whole face, leaving later arguments and intervals generic. *)
  let ctx, env, result, expected =
    open_face e head outer
      ({ Term.operand_raw = point } :: outer.env)
      (Eval.apply e.core boundary.family point)
      expected later
  in
  let actual = Eval.eval e.core env boundary.body in
  let parameters =
    match Eval.force e.core result with
    | Term.VDef (id, spine) when id = record ->
        Context.take info.parameters (Session.arguments_of_spine e spine)
    | _ -> Session.unsupported e head "a varying record head at a path endpoint"
  in
  let face =
    {
      state = e;
      head;
      endpoint;
      ctx;
      interval = ctx.level - later;
      by_clause = boundary.by_clause;
    }
  in
  compare_record face info boundary.auxiliaries parameters actual expected

(* Check the value that copatterns define for a path against its declared
   endpoints. Evaluate the compiled clauses directly: path application at an
   endpoint would return the declared value without consulting any clause. *)
let check_boundary e head (boundary : Session.Record_boundary.t) =
  check_endpoint e head boundary "IZERO" boundary.left;
  check_endpoint e head boundary "IONE" boundary.right
