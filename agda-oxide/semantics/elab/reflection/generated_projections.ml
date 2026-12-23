(* Clauses that a metaprogram defines by projections of their result. *)

module Values = Reflection_values

let operand, view = Values.(operand, view)

let placeholder token =
  { Parse.first = token; last = token; form = Parse.Underscore }

(* The field that a reflected argument projects to with the pattern
   constructor [pattern_proj], if it does. *)
let projection (r : Tc_run.t) pattern_proj value =
  match view r value with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg -> (
      let info = operand r info in
      let item = operand r item in
      match view r item with
      | Term.VCon (tag, [ field ]) when tag = pattern_proj ->
          let field = operand r field in
          if Values.argument_info r info <> Term.Explicit then
            Session.unsupported r.e r.token "a hidden generated projection";
          let field = Values.name r field in
          if not (Session.Ids.mem r.e.session.fields field) then
            raise (Tc_run.Failed "proj applied to a name that is not a field");
          Some field
      | _ -> None)
  | _ -> None

(* The left-hand side [lhs] below its projections, each with the patterns
   that follow it. *)
let rec project (r : Tc_run.t) lhs = function
  | [] -> lhs
  | (field, after) :: rest ->
      let core = r.e.core in
      Term.tick core;
      let depth = Term.depth core in
      Term.enter core;
      let atom =
        { Parse.first = r.token; last = r.token; form = Parse.Ident }
      in
      let lhs =
        project r (Patterns.Lhs_field (lhs, [ field ], atom, after)) rest
      in
      Term.restore_depth core depth;
      lhs

let define_projected (r : Tc_run.t) ctx id spelling clauses =
  let clause ((before, fields), rhs) =
    if fields = [] then
      Session.unsupported r.e r.token
        "generated clauses with and without projections";
    let lhs =
      project r (Patterns.Lhs_name (spelling, r.token, before)) fields
    in
    let clause : Parse.clause =
      {
        lhs = placeholder r.token;
        catchall = None;
        with_patterns = [];
        rewrites = [];
        using_ = [];
        withs = [];
        rhs;
        where_ = None;
      }
    in
    (r.token, clause, lhs)
  in
  Definitions.define_group ~allow_named:false r.e ctx id spelling r.token
    (List.map clause clauses)
