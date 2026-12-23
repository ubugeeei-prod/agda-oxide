(* The clauses of [defineFun] and of a reflected pattern lambda as written
   ones, which the clause compiler checks. *)

module Values = Reflection_values
module Projections = Generated_projections
module Patterns = Reflected_patterns

(* The names of a reflected clause telescope, outermost first, made
   distinct: a written clause binds each variable by its name. *)
let telescope_names (r : Tc_run.t) telescope =
  let used = Hashtbl.create 8 in
  let rec fresh base count =
    let candidate = if count = 0 then base else base ^ string_of_int count in
    if Hashtbl.mem used candidate then fresh base (count + 1)
    else (
      Hashtbl.replace used candidate ();
      candidate)
  in
  let name entry =
    match Values.view r entry with
    | Term.VCon (_, [ text; _ ]) -> (
        match Values.text_of r (Values.operand r text) with
        | "" | "_" -> fresh "z" 0
        | written -> fresh written 0)
    | value -> Values.non_canonical r ~value "telescope"
  in
  Values.items r telescope |> List.map name |> Array.of_list

(* [inner] in front of [outer]. *)
let prepend_slots core inner outer =
  if Array.length outer = 0 then inner
  else if Array.length inner = 0 then outer
  else (
    Term.charge core (Array.length outer);
    Array.append inner outer)

(* A nested pattern lambda sees the ordinary binders since the previous
   clause, followed by that clause's telescope. Inserted hidden lambdas
   and local definitions have no reflected index. *)
let captured (r : Tc_run.t) (outer : Session.ctx) =
  let core = r.e.core in
  let base, slots =
    match r.clause with
    | None -> (r.origin.level, [||])
    | Some scope -> (scope.base, scope.slots)
  in
  let rec collect level env binders =
    match env with
    | cell :: rest when level > base -> (
        Term.tick core;
        let slot = level - 1 in
        match Eval.force_operand core cell with
        | Term.VRigid (variable, [])
          when variable = slot && not (List.mem slot r.inserted) ->
            collect slot rest (Some slot :: binders)
        | _ -> collect slot rest binders)
    | _ -> Array.of_list (List.rev binders)
  in
  prepend_slots core (collect outer.level outer.env []) slots

(* The numbers of a clause's variables in the context [ctx] of its body: its
   own telescope by de Bruijn index, then [inherited]. *)
let clause_scope (r : Tc_run.t) ~(outer : Session.ctx) names inherited
    (ctx : Session.ctx) : Tc_run.clause_scope =
  let count = Array.length names in
  let slot index =
    let position = Context.lookup ctx names.(count - 1 - index) in
    let level = ctx.level - 1 - position in
    if position >= 0 && level >= outer.level then Some level else None
  in
  let slots = prepend_slots r.e.core (Array.init count slot) inherited in
  { slots; base = ctx.level; outer = r.origin }

(* The telescope, patterns and body of a clause. An absurd one has no body. *)
let parts (r : Tc_run.t) value =
  let clause = Values.need r.e r.token "AGDACLAUSECLAUSE" in
  let absurd = Values.need r.e r.token "AGDACLAUSEABSURD" in
  match Values.view r value with
  | Term.VCon (id, [ telescope; patterns; body ]) when id = clause ->
      let telescope = Values.operand r telescope in
      let patterns = Values.operand r patterns in
      (telescope, patterns, Some (Values.operand r body))
  | Term.VCon (id, [ telescope; patterns ]) when id = absurd ->
      let telescope = Values.operand r telescope in
      (telescope, Values.operand r patterns, None)
  | value -> Values.non_canonical r ~value "clause"

(* An expression that stands for a generated [item]. *)
let register (r : Tc_run.t) (generation : Tc_run.generation) item : Parse.expr =
  let key = generation.next_key in
  generation.next_key <- key + 1;
  r.e.generated <- Session.Generated.add key item r.e.generated;
  { first = r.token; last = r.token; form = Parse.Generated key }

let copattern_argument r generation reader value =
  let ({ visibility; pattern; _ } : Session.arg_pattern) =
    Patterns.argument r reader value
  in
  let expr = register r generation (Session.Generated_pattern pattern) in
  Mixfix.Leaf
    (match visibility with
    | Term.Explicit -> expr
    | Term.Implicit -> { expr with form = Parse.Braces expr }
    | Term.Instance -> { expr with form = Parse.Double_braces expr })

(* The arguments before the first projection, and each projection with the
   arguments after it. The ordinary copattern planner peels one field at a
   time and checks that segment against the field's type, retaining its
   telescope bindings. *)
let copattern_path r generation (reader : Patterns.reader) arguments =
  let prepend (after, fields) value =
    match Projections.projection r reader.constructors.proj value with
    | Some field -> ([], (field, after) :: fields)
    | None -> (copattern_argument r generation reader value :: after, fields)
  in
  List.fold_left prepend ([], []) (List.rev arguments)

(* A reflected clause as a written one, as Agda's [toAbstract] of
   [QNamed Clause] makes it: its patterns bind the telescope's variables by
   name, and its dot patterns and body are the reflected terms, checked
   where the clause compiler checks written ones. *)
let clause_node ~outer
    ~(unreflect :
        ?infer:bool ->
        Tc_run.t ->
        Session.ctx ->
        Term.value ->
        Term.value ->
        Term.term) (r : Tc_run.t) generation value =
  let telescope, patterns, body = parts r value in
  let names = telescope_names r telescope in
  let inherited = captured r outer in
  let generated term =
    let check ctx expected =
      let scope = clause_scope r ~outer names inherited ctx in
      unreflect { r with clause = Some scope } ctx term expected
    in
    register r generation (Session.Generated_term check)
  in
  let reader = Patterns.reader r names ~generated in
  let arguments = Values.items r patterns in
  let is_projection value =
    Option.is_some (Projections.projection r reader.constructors.proj value)
  in
  let path, patterns =
    if List.exists is_projection arguments then
      (copattern_path r generation reader arguments, [])
    else (([], []), List.map (Patterns.argument r reader) arguments)
  in
  Patterns.check_bindings reader;
  let node : Session.node =
    {
      token = r.token;
      catchall = Session.Unmarked;
      patterns;
      with_patterns = [];
      rewrites = [];
      using_ = [];
      withs = [];
      body = Option.map generated body;
      where_ = None;
      children = [];
      used = false;
    }
  in
  (path, node)
