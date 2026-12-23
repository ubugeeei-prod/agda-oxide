(* A clause whose head projects the result, seen from its innermost
   projection: [before] are the arguments of the function and [after] those of
   the field. *)
type projection = {
  (* The fields that the written name can mean. *)
  candidates : int list;
  token : int;
  before : Parse.expr Mixfix.tree list;
  after : Parse.expr Mixfix.tree list;
  (* The head of the clause for a function of the given name that defines the
     field, with these patterns for its arguments. *)
  rebuild : string -> Parse.expr Mixfix.tree list -> Patterns.lhs;
}

(* Take the innermost projection off a clause head: [π (f p̄) q̄] becomes the
   head [g p̄ q̄] of a clause of the function [g] that defines the field [π]
   of [f]. Projections around it stay in place and are taken off when [g] is
   defined in its turn. *)
let rec peel = function
  | Patterns.Lhs_field
      (Patterns.Lhs_name (_, head, before), candidates, written, after) ->
      let rebuild name suffix =
        Patterns.Lhs_name (name, head, before @ suffix)
      in
      Some { candidates; token = written.first; before; after; rebuild }
  | Patterns.Lhs_field (inner, field, written, outer) ->
      Option.map
        (fun innermost ->
          let rebuild name suffix =
            Patterns.Lhs_field
              (innermost.rebuild name suffix, field, written, outer)
          in
          { innermost with rebuild })
        (peel inner)
  | Patterns.Lhs_name _ | Patterns.Lhs_ellipsis -> None

let hidden_pattern (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf atom -> (
      let #(_, form) = Patterns.argument_form atom in
      match form with
      | Parse.Braces _ | Parse.Double_braces _ -> true
      | _ -> false)
  | _ -> false

(* The visibility and the label that a written argument has. Read them without
   elaborating constructor patterns twice. As in [argument_pattern], only a
   bare name can be a hidden pun. *)
let written_shape (e : Session.state) tree =
  let hidden modifier visibility (inner : Parse.expr) =
    let label =
      match inner.form with
      | Parse.Named (name, _) -> Some (Session.text e name)
      | Parse.Ident
        when modifier = `Plain && inner.first = inner.last
             && Options.hidden_argument_puns e.options ->
          Some (Session.text e inner.first)
      | _ -> None
    in
    (visibility, label)
  in
  match tree with
  | Mixfix.Leaf atom -> (
      let #(modifier, form) = Patterns.argument_form atom in
      match form with
      | Parse.Braces inner -> hidden modifier Term.Implicit inner
      | Parse.Double_braces inner -> hidden modifier Term.Instance inner
      | _ -> (Term.Explicit, None))
  | _ -> (Term.Explicit, None)

(* How many of the function's [arity] arguments the written prefix leaves.
   Match it against the function telescope only. *)
let remaining_prefix (e : Session.state) arity binders before =
  let rec align count binders = function
    | [] -> count
    | pattern :: rest ->
        let visibility, label = written_shape e pattern in
        let origin = Operators.tree_token e pattern in
        let rec seek count (binders : Term.binder list) =
          Term.tick e.core;
          match binders with
          | binder :: tail
            when Patterns.matches_argument binder visibility label ->
              align (count - 1) tail rest
          | binder :: tail when binder.visibility <> Term.Explicit ->
              seek (count - 1) tail
          | _ ->
              Session.fail e origin
                "unexpected hidden argument pattern before projection"
        in
        seek count binders
  in
  align arity (List.rev (Context.take arity binders)) before

(* The field's first hidden pattern must not match a hidden argument
   of the function, even when their labels coincide. The context lists
   the function's final binders first. Prepend their wildcards in reverse
   order, stopping before the enclosing module's parameters. *)
let separate_hidden (e : Session.state) token arity binders after =
  let wildcard : Parse.expr =
    { first = token; last = token; form = Parse.Underscore }
  in
  let rec insert remaining (binders : Term.binder list) patterns =
    match binders with
    | binder :: rest when remaining > 0 && binder.visibility <> Term.Explicit ->
        Term.tick e.core;
        let form =
          if binder.visibility = Term.Instance then Parse.Double_braces wildcard
          else Parse.Braces wildcard
        in
        insert (remaining - 1) rest
          (Mixfix.Leaf { wildcard with form } :: patterns)
    | _ -> patterns
  in
  insert arity binders after

(* The function that the clauses define, and the record that it returns. *)
type owner = {
  name : string;
  head : int;
  (* The scope of the result, which ends with the function's arguments. *)
  ctx : Session.ctx;
  arity : int;
  result : Term.value;
  record : int;
  info : Term.datatype;
}

let field_name (e : Session.state) owner index =
  let projection = Term.global e.core owner.info.projections.(index) in
  Term.short_name projection.Term.name

(* The name of the function that defines a field. *)
let auxiliary_name e owner index = owner.name ^ "-" ^ field_name e owner index

(* The clauses that define one field. *)
type group = {
  (* Newest first. *)
  mutable clauses : (int * Parse.clause * Patterns.lhs) list;
  (* The positions of the first and the last of them, or -1. *)
  mutable first : int;
  mutable last : int;
  (* Where the first one names the field. *)
  mutable field_token : int;
}

let is_given group = group.clauses <> []

(* An overloaded projection stands for the field of the record being defined,
   as in Agda's [disambiguateProjection]. *)
let find_field (e : Session.state) owner { candidates; token; _ } =
  let own_index field =
    match Session.Ids.find_opt e.session.fields field with
    | Some (record, index) when record = owner.record -> Some index
    | _ -> None
  in
  match List.find_map own_index candidates with
  | Some index -> index
  | None ->
      let written = Term.global e.core (List.hd candidates) in
      Session.fail e token
        (Printf.sprintf "%s is not a field of the record type %s"
           (Term.short_name written.Term.name)
           (Session.show e owner.ctx owner.result))

(* The patterns for the arguments of the field, once the projection is known
   to come after all the arguments of the function. *)
let field_patterns (e : Session.state) owner ~explicit index projection =
  let { token; before; after; _ } = projection in
  let given =
    List.length
      (List.filter (fun pattern -> not (hidden_pattern pattern)) before)
  in
  if given <> explicit then
    Session.fail e token
      (Printf.sprintf
         "the projection %s applies to %s after its %d explicit arguments, but \
          %d are matched here"
         (field_name e owner index) owner.name explicit given);
  let binders = owner.ctx.binders in
  let ends_hidden =
    match binders with
    | binder :: _ when owner.arity > 0 -> binder.visibility <> Term.Explicit
    | _ -> false
  in
  match after with
  | pattern :: _ when hidden_pattern pattern && ends_hidden ->
      let remaining =
        if List.length before = explicit then owner.arity
        else remaining_prefix e owner.arity binders before
      in
      separate_hidden e token remaining binders after
  | _ -> after

(* Sort the clauses by the field that they define. The clauses of a field
   become those of its own function. *)
let group (e : Session.state) owner clauses =
  let explicit =
    List.length
      (List.filter
         (fun (binder : Term.binder) -> binder.visibility = Term.Explicit)
         (Context.take owner.arity owner.ctx.binders))
  in
  let groups =
    Array.map
      (fun _ ->
        { clauses = []; first = -1; last = -1; field_token = owner.head })
      owner.info.projections
  in
  let add group position clause =
    group.clauses <- clause :: group.clauses;
    group.last <- position
  in
  let current = ref None in
  List.iteri
    (fun position ((token, clause, lhs) as entry) ->
      match (lhs, peel lhs) with
      | Patterns.Lhs_ellipsis, _ -> (
          match !current with
          | Some group -> add group position entry
          | None ->
              Session.fail e token "an ellipsis needs a preceding with clause")
      | _, None ->
          Session.unsupported e token
            (Printf.sprintf "clauses of %s both with and without a projection"
               owner.name)
      | _, Some projection ->
          let index = find_field e owner projection in
          let patterns = field_patterns e owner ~explicit index projection in
          let group = groups.(index) in
          if not (is_given group) then (
            group.first <- position;
            group.field_token <- projection.token);
          current := Some group;
          let lhs =
            projection.rebuild (auxiliary_name e owner index) patterns
          in
          add group position (token, clause, lhs))
    clauses;
  groups
