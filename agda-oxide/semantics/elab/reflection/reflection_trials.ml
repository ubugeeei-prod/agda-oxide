module Values = Reflection_values
module Queries = Reflection_queries
module Declarations = Reflection_declarations

(* An untyped lambda traversed under extendContext can introduce an
   unused domain and universe. Track only the exact fresh pair created
   by an unknown domain. The trial checkpoint covers reused indices. *)
let context_entry (r : Values.run) ctx text argument =
  let core = r.e.core in
  let first = Term.meta_count core in
  let binder, domain = Queries.context_entry r ctx text argument in
  (match domain with
  | Term.VFlex (id, _)
    when !(r.catching) > 0 && id = first + 1 && Term.meta_count core = first + 2
    -> (
      match Values.view r argument with
      | Term.VCon (_, [ _; ty ]) -> (
          match Values.view r (Eval.force_operand core ty) with
          | Term.VCon (tag, []) when tag = r.kit.unknown ->
              r.local_domains :=
                Session.Generated.add id first !(r.local_domains)
          | _ -> ())
      | _ -> ())
  | _ -> ());
  (binder, domain)

(* Only a rollback can discard the queried instance or both halves
   of an unused binder. Leave all other work to the ordinary checks. *)
let discarded_holes (r : Values.run) first operation result earlier =
  let e = r.e in
  let query = fst !(r.queried) in
  let fresh i = i >= first && not (Term.meta_solved e.core i) in
  let none _ = false in
  if
    operation <> "runSpeculative"
    || (query < first && Session.Generated.is_empty !(r.local_domains))
  then none
  else
    match Values.view r (Declarations.returned_value result) with
    | Term.VCon (pair, [ _; flag ])
      when pair = Declarations.sigma_pair r
           && not (Queries.boolean r (Eval.force_operand e.core flag)) ->
        let discard i =
          let id =
            if Session.Generated.mem i !(r.local_domains) then i else i + 1
          in
          fresh i
          && (i = query
             ||
             match Session.Generated.find_opt id !(r.local_domains) with
             | Some level -> fresh id && fresh level
             | None -> false)
        in
        let rec remove acc = function
          | tail when tail == earlier -> List.rev_append acc tail
          | head :: rest -> (
              Term.tick e.core;
              match head.Session.obligation_meta with
              | Term.VFlex (i, _) when discard i -> remove acc rest
              | _ -> remove (head :: acc) rest)
          | [] ->
              Session.unsupported e r.token
                "runSpeculative across a changed obligation queue"
        in
        e.obligations <- remove [] e.obligations;
        discard
    | _ -> none

(* A discarded action may return ordinary data, but no captured
   environment, new metavariable or private reflection key can escape.
   Inspect raw operands conservatively, without forcing a meta through a
   solution about to be rolled back. *)
let rec require_data (r : Values.run) value =
  let core = r.e.core in
  let depth = Term.depth core in
  Term.tick core;
  Term.enter core;
  (match value with
  | Term.VCon (_, fields) ->
      List.iter (fun field -> require_data r field.Term.operand_raw) fields
  | Term.VLit (Term.Metavariable _) ->
      Session.unsupported r.e r.token "a metavariable escaping runSpeculative"
  | Term.VLit _ -> ()
  | _ ->
      Session.unsupported r.e r.token
        "a non-data result escaping runSpeculative");
  Term.restore_depth core depth

(* A discarded instance lookup can return the selected closed record.
   Reload the original global instead of retaining any trial closures. *)
let discarded_value (r : Values.run) first (ctx : Session.ctx) item =
  let core = r.e.core in
  let data () =
    require_data r item;
    item
  in
  match !(r.queried) with
  | id, Some global when id >= first -> (
      match Eval.force core item with
      | Term.VCon (head, _) as value -> (
          let original = Eval.eval core [] (Term.Def global) in
          match Eval.force core original with
          | Term.VCon (other, _) when head = other ->
              let expected = Eval.quote core 0 original in
              if Term.equal_terms (Eval.quote core ctx.level value) expected
              then original
              else data ()
          | _ -> data ())
      | _ -> data ())
  | _ -> data ()
