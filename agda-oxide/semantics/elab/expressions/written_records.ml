(* Record expressions: the record type they build and the value of each field. *)

type record_value =
  | Written_field of Parse.expr
  | Module_field of int * Session.entity

(* A record can be selected by its written field names when its type is
   missing. Search the current lexical scope, including qualified names.
   The same binding can be reached by several paths. Each candidate is a
   record type and the number of arguments it takes from the context. *)
let records_with_fields e fields =
  let matches projections =
    let rec find token index =
      index < Array.length projections
      &&
      (Term.tick e.Session.core;
       let projection = Term.global e.core projections.(index) in
       Lex.matches e.tokens token (Term.short_name projection.Term.name)
       || find token (index + 1))
    in
    List.for_all (fun (field, _) -> find field 0) fields
  in
  let matching id =
    match Session.record_origin e id with
    | None -> false
    | Some record -> (
        match Session.datatype_of e record with
        | Some info -> matches info.Term.projections
        | None -> raise (Term.Internal "record origin"))
  in
  let candidates = ref [] in
  let rec consider = function
    | Session.Global { id; prefix; _ } -> (
        let same (other, _) = Int.equal other id in
        match List.find_opt same !candidates with
        | Some (_, captured) ->
            if prefix > captured then
              candidates :=
                (id, prefix)
                :: List.filter (fun entry -> not (same entry)) !candidates
        | None -> if matching id then candidates := (id, prefix) :: !candidates)
    | Session.Ambiguous entities ->
        List.iter
          (fun entity ->
            Term.tick e.core;
            consider entity)
          entities
    | _ -> ()
  in
  let rec search = function
    | [] -> ()
    | scope :: rest ->
        Scope.fold_names scope () (fun _ entry () ->
            Term.tick e.core;
            consider entry.Scope.entity);
        let rest =
          Scope.fold_modules scope rest (fun _ child pending ->
              Term.tick e.core;
              child :: pending)
        in
        search rest
  in
  search [ e.scope ];
  List.rev !candidates

(* The type of a record expression whose fields select the record [id]: the
   record applied to metavariables for the parameters it does not take from
   the context. *)
let infer_record_type e ctx token (id, prefix) =
  let module Names = Head_names in
  let head, type_ = Names.global_reference e ctx id prefix in
  let rec parameters value type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure)
      when (not binder.Term.irrelevant) && binder.visibility <> Term.Instance ->
        let argument =
          Session.eval e ctx (Metas.typed_meta e ctx token domain)
        in
        parameters
          (Eval.apply e.core value argument)
          (Eval.instantiate e.core closure argument)
    | Term.VPi _ ->
        Session.unsupported e token
          "inferring an instance or irrelevant record parameter"
    | Term.VSort _ -> value
    | _ -> raise (Term.Internal "record type parameter telescope")
  in
  parameters (Session.eval e ctx head) type_

(* {1 Ignored values} *)

(* Agda scope checks an expression that it then ignores: the right-hand side
   of an absurd clause, or the value of a field that the record does not
   have. Each name must be in scope and each operator application must
   parse, but nothing is type checked. [bound] are the variables the
   expression sees besides those of [ctx]. The result is [false] for a form
   this check does not follow, such as a let or a pattern-matching lambda,
   and for an ambiguous name; the caller refuses the expression then. *)
let scope_only e ctx bound (expr : Parse.expr) =
  let scoped scope token spelling =
    match Scope.find scope spelling with
    | Some { entity = Session.Ambiguous _; _ } -> false
    | Some _ -> true
    | None -> (
        match Session.suffixed_sort scope spelling with
        | Some (Session.Suffixed_sort _) -> true
        | Some Session.Ambiguous_sort -> false
        | None -> Session.fail e token ("not in scope: " ^ spelling))
  in
  let rec expression bound (expr : Parse.expr) =
    Term.tick e.Session.core;
    match expr.form with
    | Parse.Ident when expr.first = expr.last ->
        let spelling = Session.text e expr.first in
        Context.lookup ctx spelling >= 0
        || List.mem spelling bound
        || scoped e.scope expr.first spelling
    | Parse.Ident -> (
        match Session.qualifier e expr with
        | Some scope -> scoped scope expr.first (Session.text e expr.last)
        | None ->
            Session.fail e expr.first
              ("not in scope: " ^ Parse.name_text e.tokens expr))
    | Parse.Literal | Parse.Float | Parse.Question | Parse.Underscore
    | Parse.Absurd_lambda _ ->
        true
    | Parse.Paren inner
    | Parse.Braces inner
    | Parse.Double_braces inner
    | Parse.Named (_, inner) ->
        expression bound inner
    | Parse.Raw_app _ -> tree bound (Operators.tree_of e ctx expr)
    | Parse.Arrow (domain, codomain) | Parse.Erased_arrow (_, domain, codomain)
      ->
        expression bound domain && expression bound codomain
    | Parse.Lambda (bindings, body) | Parse.Pi (bindings, body) ->
        binders bound bindings body
    | Parse.Record_expr fields -> values bound fields
    | Parse.Record_update (record, fields) ->
        expression bound record && values bound fields
    | Parse.Ext_lambda _ | Parse.Let _ | Parse.Dot _ | Parse.As _ | Parse.Absurd
    | Parse.Record_from_modules _ | Parse.Ellipsis | Parse.Idiom _
    | Parse.Equal _ | Parse.Quote | Parse.Do _ | Parse.Do_continuation _
    | Parse.Generated _ | Parse.Html _ ->
        false
  and values bound fields =
    List.for_all (fun (_, value) -> expression bound value) fields
  and binders bound (bindings : Parse.binding list) body =
    match bindings with
    | [] -> expression bound body
    | binding :: rest ->
        Option.is_none binding.pattern
        && Option.is_none binding.tactic
        && Option.is_none binding.local
        && Option.fold ~none:true ~some:(expression bound) binding.type_
        && binders (List.map (Session.text e) binding.names @ bound) rest body
  and tree bound = function
    | Mixfix.Leaf atom -> expression bound atom
    | Mixfix.Apply (head, arguments) ->
        tree bound head && List.for_all (tree bound) arguments
    | Mixfix.Operator (_, _, arguments)
    | Mixfix.Section (_, _, _, arguments)
    | Mixfix.Section_ends (_, _, _, arguments)
    | Mixfix.Section_holes (_, _, _, arguments) ->
        List.for_all (tree bound) arguments
    | Mixfix.Section_operand _ -> true
  in
  expression bound expr

(* {1 Written fields} *)

type indexed_record_field = {
  name_token : int;
  value : Parse.expr;
  (* Later assignments to the same field, last first. *)
  mutable later : (int * Parse.expr) list;
  mutable used : bool;
}

type written_index =
  | Short_fields of (int * Parse.expr) list ref
  | Indexed_fields of indexed_record_field Scope.Names.t

(* Agda checks the first assignment to a field and reports the later ones
   with DuplicateFields, after it has scope checked them. *)
type written_record_fields = {
  index : written_index;
  mutable repeated : (int * Parse.expr) list;
}

let index_record_fields e fields =
  let index =
    if List.length fields < 32 then Short_fields (ref fields)
    else
      let add index (name_token, value) =
        Term.tick e.Session.core;
        let spelling = Session.text e name_token in
        match Scope.Names.find_opt spelling index with
        | Some field ->
            field.later <- (name_token, value) :: field.later;
            index
        | None ->
            Scope.Names.add spelling
              { name_token; value; later = []; used = false }
              index
      in
      Indexed_fields (List.fold_left add (Scope.no_names ()) fields)
  in
  { index; repeated = [] }

let consume_record_field e fields spelling =
  match fields.index with
  | Short_fields remaining -> (
      match
        List.partition
          (fun (token, _) -> Lex.matches e.Session.tokens token spelling)
          !remaining
      with
      | [], _ -> None
      | (_, value) :: later, rest ->
          remaining := rest;
          fields.repeated <- List.rev_append later fields.repeated;
          Some (Written_field value))
  | Indexed_fields index -> (
      match Scope.Names.find_opt spelling index with
      | None -> None
      | Some field ->
          field.used <- true;
          fields.repeated <- field.later @ fields.repeated;
          Some (Written_field field.value))

(* The assignments to fields that the record does not have, in source order,
   with each later assignment to one of them. *)
let unknown_record_fields e fields =
  match fields.index with
  | Short_fields remaining -> !remaining
  | Indexed_fields index ->
      Scope.Names.fold
        (fun _ field unknown ->
          Term.tick e.Session.core;
          if field.used then unknown
          else ((field.name_token, field.value) :: field.later) @ unknown)
        index []
      |> List.sort (fun (left, _) (right, _) -> Int.compare left right)

let field_list e tokens =
  let names =
    List.fold_left
      (fun names token ->
        let name = Session.text e token in
        if List.mem name names then names else name :: names)
      [] tokens
  in
  (match names with [ _ ] -> "field " | _ -> "fields ")
  ^ String.concat ", " (List.rev names)

(* Agda ignores the repeated and unknown assignments of a record expression
   once they are scope checked, and warns about them. [missing] are the
   fields that neither the expression nor a module gives. *)
let check_unused_record_fields e ctx (expr : Parse.expr) fields ~record ~missing
    =
  let unknown = unknown_record_fields e fields in
  let repeated =
    List.sort
      (fun (left, _) (right, _) -> Int.compare left right)
      fields.repeated
  in
  List.iter
    (fun (token, value) ->
      if not (scope_only e ctx [] value) then
        Session.unsupported e token "an ignored record field value of this form")
    (repeated @ unknown);
  if repeated <> [] then
    Session.warn e expr.first DuplicateFields
      ("Duplicate " ^ field_list e (List.map fst repeated) ^ " in record");
  if unknown <> [] then
    Session.warn e expr.first TooManyFields
      ("The record type " ^ record ^ " does not have the "
      ^ field_list e (List.map fst unknown)
      ^
      match missing with
      | [] -> ""
      | [ field ] -> " but it would have the field " ^ field
      | fields -> " but it would have the fields " ^ String.concat ", " fields)

(* {1 Checking} *)

(* The one definition that a field's name reaches in the modules a record
   expression lists. *)
let module_field e modules name =
  let rec search found = function
    | [] -> found
    | (token, scope) :: rest -> (
        Term.tick e.Session.core;
        match Scope.find scope name with
        | None
        | Some
            {
              entity = Session.Ambiguous _ | Session.Constructors (_ :: _ :: _);
              _;
            } ->
            search found rest
        | Some { entity; _ } when Option.is_none found ->
            search (Some (Module_field (token, entity))) rest
        | Some _ ->
            Session.fail e token ("ambiguous record field from modules: " ^ name)
        )
  in
  search None modules

(* The written field names stand for the record's projections. *)
let note_projections (e : Session.state) projections fields =
  if Session.navigating e then
    Array.iter
      (fun projection ->
        let global = Term.global e.core projection in
        let name = Term.short_name global.Term.name in
        List.iter
          (fun (token, _) ->
            if Lex.matches e.tokens token name then
              Session.note_global e token projection)
          fields)
      projections

(* The term of a field that neither the expression nor a module gives. *)
let omitted_field ?inherit_field (e : Session.state) ctx token projection
    (binder : Term.binder) domain closure =
  match (inherit_field, binder.visibility) with
  | Some inherited, Term.Explicit when not binder.flat ->
      Session.erased_position e binder.erased (fun () ->
          inherited projection domain)
  | _, Term.Instance -> Instances.resolve_binder e ctx token binder domain
  | _ ->
      (* A field's tactic solves it, as for an omitted argument. *)
      Term.set_origin e.core token;
      Metas.omitted_meta e ctx token binder closure domain

(* The record that the expected type is an application of: its name, its
   description, and the arguments it is applied to. *)
let expected_record (e : Session.state) ctx token expected =
  let refuse type_ =
    Session.fail e token (Session.show e ctx type_ ^ " is not a record type")
  in
  match Eval.force e.core expected with
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some ({ Term.record = true; _ } as info) ->
          let global = Term.global e.core data in
          let name = Term.short_name global.Term.name in
          if global.sealed then
            Session.fail e token
              (Printf.sprintf
                 "Constructor of %s is abstract, thus, not in scope here" name);
          if
            e.compile_time = 0
            && Session.Ids.mem e.session.erased info.constructors.(0)
          then
            Session.fail e token
              "[RecordIsErased] A record expression corresponding to an erased \
               record constructor must only be used in erased settings";
          (name, info, Session.arguments_of_spine e spine)
      | _ -> refuse expected)
  | other -> refuse other

(* A record expression, checked field by field in declaration order.
   Explicit assignments take precedence over fields supplied by a module. *)
let check_record ?inherit_field ~check ~check_member (e : Session.state) ctx
    (expr : Parse.expr) fields modules expected =
  let record, info, arguments = expected_record e ctx expr.first expected in
  let constructor = info.Term.constructors.(0) in
  let constructor_type =
    List.fold_left (Session.instantiate_pi e)
      (Term.global e.core constructor).Term.type_value
      (Context.take info.parameters arguments)
  in
  note_projections e info.projections fields;
  let written = index_record_fields e fields in
  let given (binder : Term.binder) domain value =
    let ctx = Context.argument_scope binder ctx in
    Session.erased_position e binder.erased @@ fun () ->
    match value with
    | Written_field value -> check e ctx value domain
    | Module_field (token, member) -> check_member e ctx token member domain
  in
  let omitted projection binder domain closure =
    omitted_field ?inherit_field e ctx expr.first projection binder domain
      closure
  in
  let require_evidence projection (binder : Term.binder) domain closure =
    function
    | Some value ->
        e.erasing <- e.erasing + 1;
        ignore (given binder domain value);
        e.erasing <- e.erasing - 1
    | None when Option.is_some inherit_field ->
        ignore (omitted projection binder domain closure)
    | None ->
        (* An omitted irrelevant field still needs evidence. *)
        ignore
          (Metas.irrelevant_meta e ctx expr.first ~erased:binder.erased domain)
  in
  let fill (term, type_, missing) projection =
    let name = Term.short_name (Term.global e.core projection).Term.name in
    let value =
      match consume_record_field e written name with
      | Some _ as value -> value
      | None -> module_field e modules name
    in
    let missing = if Option.is_none value then name :: missing else missing in
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let field, field_value =
          if binder.irrelevant then (
            require_evidence projection binder domain closure value;
            (Term.Def Term.erased, Term.VDef (Term.erased, [])))
          else
            let field =
              match value with
              | Some value -> given binder domain value
              | None -> omitted projection binder domain closure
            in
            (field, Session.eval e ctx field)
        in
        ( Term.App (term, field),
          Eval.instantiate e.core closure field_value,
          missing )
    | _ -> raise (Term.Internal "record constructor arity")
  in
  let term, _, missing =
    Array.fold_left fill
      (Term.Con constructor, constructor_type, [])
      info.projections
  in
  check_unused_record_fields e ctx expr written ~record
    ~missing:(List.rev missing);
  term
