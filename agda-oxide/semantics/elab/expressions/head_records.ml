(* A record can witness a path between maps. If the first field
   proves pointwise agreement, checking it first can identify the
   maps from just one observation. Let the path fix both endpoints. *)
let rec path_witness (e : Session.state) expected (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner ->
      Term.tick e.core;
      path_witness e expected inner
  | Parse.Record_expr
      (( _,
         {
           form =
             Parse.Lambda
               ( [ { visibility = Explicit; type_ = None; pattern = None; _ } ],
                 _ );
           _;
         } )
      :: _) ->
      Options.cubical e.options <> `None
      && Option.is_some (Session.path_type e expected)
  | _ -> false

(* In [pack _ _ f (λ p → h p)] the target record can determine
   both carriers. A pointwise relation on the second carrier may
   hide a further implicit binder after [p]. *)
(* A record literal can itself contain the function. Its arguments
   are only visible once the target fixes the record parameters. *)
let record_law (e : Session.state) expected (atom : Parse.expr) =
  let module Operands = Head_operands in
  (match atom.form with
  | Parse.Record_expr _ -> true
  | _ -> Operands.written_function atom)
  &&
  match Eval.force e.core expected with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some { Term.record = true; defined = true; _ } -> true
      | _ -> false)
  | _ -> false

(* The proof in [f _ _ (λ i → ...)] can run a macro which inspects
   its goal. Let the target fix the two holes before checking its body.
   Only look through a bounded number of written applications. *)
let indexed_macro (e : Session.state) ctx (arguments : Operators.argument list)
    =
  let hole (arg : Operators.argument) =
    match arg.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ } ->
        arg.arg_visibility = Term.Explicit && arg.arg_checker = None
    | _ -> false
  in
  match arguments with
  | [
   a;
   b;
   {
     arg_tree = Mixfix.Leaf { form = Parse.Lambda (_, body); _ };
     arg_visibility = Term.Explicit;
     arg_checker = None;
     arg_binders = [];
     _;
   };
  ]
    when hole a && hole b
         && Options.cubical e.options <> `None
         && Session.Ids.length e.session.macros > 0 ->
      let remaining = ref 64 in
      let rec contains (expr : Parse.expr) =
        if !remaining = 0 then false
        else (
          decr remaining;
          Term.tick e.core;
          match expr.form with
          | Parse.Raw_app parts -> scan parts
          | Parse.Paren inner -> contains inner
          | Parse.Ident -> Option.is_some (Head_names.macro_entity e ctx expr)
          | _ -> false)
      and scan = function
        | [] -> false
        | part :: rest -> !remaining > 0 && (contains part || scan rest)
      in
      contains body
  | _ -> false

(* In [combine _ ... (pass λ { ... })], the result can fix the
   missing map before the clauses apply it to a constructor. Scan
   once after a leading explicit hole. *)
let map_before_proof (e : Session.state) expected arguments =
  let module Operands = Head_operands in
  match arguments with
  | [
   {
     Operators.arg_visibility = Term.Explicit;
     arg_tree = Mixfix.Leaf { form = Parse.Ident; _ };
     _;
   };
   { arg_visibility = Term.Explicit; arg_tree; arg_checker = None; _ };
  ]
    when Options.cubical e.options <> `None
         && Option.is_some (Session.path_type e expected) ->
      Operands.clausal_operand arg_tree
  | {
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ };
      arg_visibility = Term.Explicit;
      arg_checker = None;
      _;
    }
    :: rest ->
      let rec last = function
        | [] -> false
        | [ (argument : Operators.argument) ] ->
            argument.arg_checker = None
            && (Operands.clausal_operand argument.arg_tree
               || argument.arg_visibility = Term.Explicit
                  &&
                  match argument.arg_tree with
                  | Mixfix.Leaf atom ->
                      path_witness e expected atom || record_law e expected atom
                  | _ -> false)
        | _ :: tail ->
            Term.tick e.core;
            last tail
      in
      last rest
  | _ -> false

(* In [apply (apply q refl) p], check [p] before the result comparison
   splits the earlier witness into independent record projections. *)
let prioritize_input (e : Session.state) ctx operands domain argument =
  let module Order = Head_order in
  Order.supplies_input e ctx operands domain argument
  ||
  match operands with
  | Order.Waiting (first, witness, false, false) :: earlier
    when first.arg_binders = [] && first.arg_checker = None
         && (match first.arg_tree with
            | Mixfix.Leaf { form = Parse.Paren _; _ } ->
                Order.named_operand first.arg_tree
            | _ -> false)
         && Order.named_operand argument.arg_tree
         && List.for_all (function Order.Ready _ -> true | _ -> false) earlier
         && (not (Head_operands.macro_operand e ctx first))
         && not (Head_operands.macro_operand e ctx argument) -> (
      match Eval.force e.core domain with
      | Term.VBlocked (_, Term.EApp _ :: Term.EApp _ :: _, meta) when meta >= 0
        -> (
          match Eval.force e.core witness with
          | Term.VDef (id, _) when id >= 0 -> Term.eta_record e.core id
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A pattern-defined relation may have to wait for a later source
   witness before either of its arguments can be split. *)
let relation_clauses (e : Session.state) (ctx : Context.t) domain first rest =
  Options.two_level e.options
  && Head_order.has_clauses first
  && List.exists Head_order.has_clauses rest
  && Head_operands.unknown_domain e ctx.level domain
  && Head_order.returns_type e ctx.level domain

(* For an inverse and two laws, the section only observes the
   forward map at images of the inverse. Let the target pair fix that map
   before either law can specialize it to a particular image. *)
let inverse_map (e : Session.state) expected domain (closure : Term.closure)
    (rest : Operators.argument list) =
  match (domain, rest, closure.body) with
  | ( Term.VPi ({ visibility = Term.Explicit; _ }, _, _),
      [
        { arg_visibility = Term.Explicit; _ };
        { arg_visibility = Term.Explicit; _ };
      ],
      Term.Pi
        ( { visibility = Term.Explicit; _ },
          section,
          Term.Pi
            ( { visibility = Term.Explicit; _ },
              retraction,
              Term.App (_, Term.Var 3) ) ) )
    when Options.cubical e.options = `None -> (
      (* In [f g H K] the result is indexed by [f]. Both laws
         mention the two maps. Inferred parameters may capture all
         variables, so this test only determines the checking order. *)
      let budget = ref 1024 in
      Term.term_reads budget 0 retraction land 0b110 = 0b110
      && Term.term_reads budget 0 section land 0b11 = 0b11
      && !budget >= 0
      &&
      match Eval.force e.core expected with
      | Term.VDef (id, _) when id >= 0 && Term.eta_record e.core id ->
          Array.length (Term.datatype_info e.core id).projections = 2
      | _ -> false)
  | _ -> false

(* A dependent index can select a proof type before a trailing hidden
   binder. Let the target record supply the path carrier before checking
   the independent proof, including any nested reflexivity witnesses. *)
let indexed_path_record (e : Session.state) expected (closure : Term.closure)
    (rest : Operators.argument list) =
  match (rest, closure.body) with
  | ( [ { arg_visibility = Term.Explicit; _ } ],
      Term.Pi
        ( { visibility = Term.Explicit; _ },
          _,
          Term.Pi ({ visibility = Term.Implicit; _ }, _, _) ) )
    when Options.cubical e.options <> `None -> (
      match Eval.force e.core expected with
      | Term.VDef (data, Term.EApp carrier :: _) -> (
          match Session.datatype_of e data with
          | Some { Term.record = true; defined = true; _ } ->
              Option.is_some
                (Session.path_type e (Eval.force_operand e.core carrier))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [lift (λ b → law (λ x → fst b x)) e], the target of the map
   packaged by [e] can supply hidden binders of [fst b]. Check the record
   first only if it does not depend on the family. *)
let family_map (e : Session.state) (ctx : Context.t) family binder domain
    (closure : Term.closure) input =
  let module Order = Head_order in
  Order.has_lambda family
  && Head_operands.unknown_domain e ctx.level domain
  && Order.returns_type e ctx.level domain
  &&
  match Eval.force e.core domain with
  | Term.VPi ({ visibility = Term.Explicit; _ }, carrier, _) -> (
      let variable = Term.VRigid (ctx.level, []) in
      let record =
        Eval.eval e.core ({ Term.operand_raw = variable } :: closure.env) input
      in
      match Eval.force e.core record with
      | Term.VDef (id, _ :: Term.EApp field :: _)
        when id >= 0 && Term.eta_record e.core id
             && Array.length (Term.datatype_info e.core id).projections = 2 -> (
          match Eval.force e.core (Eval.force_operand e.core field) with
          | Term.VPi ({ visibility = Term.Explicit; _ }, _, result) -> (
              match
                ( Eval.force e.core carrier,
                  Eval.force e.core (Eval.instantiate e.core result variable) )
              with
              | Term.VFlex (a, _), Term.VFlex (b, _) ->
                  a = b
                  && not
                       (Term.free_in 0 input
                       && Session.mentions e
                            (Session.bind e ctx "" binder domain)
                            ctx.level record)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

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

(* A record expression, checked field by field in declaration order.
   Explicit assignments take precedence over fields supplied by a module. *)
let check_record ?inherit_field ~check ~check_member (e : Session.state) ctx
    (expr : Parse.expr) fields modules expected =
  let module_field name =
    let rec find found = function
      | [] -> found
      | (token, scope) :: rest -> (
          Term.tick e.core;
          match Scope.find scope name with
          | None
          | Some
              {
                entity = Session.Ambiguous _ | Session.Constructors (_ :: _ :: _);
                _;
              } ->
              find found rest
          | Some { entity; _ } -> (
              match found with
              | None -> find (Some (Module_field (token, entity))) rest
              | Some _ ->
                  Session.fail e token
                    ("ambiguous record field from modules: " ^ name)))
    in
    find None modules
  in
  let check_field erased domain value =
    Session.erased_position e erased @@ fun () ->
    match value with
    | Written_field value -> check e ctx value domain
    | Module_field (token, member) -> check_member e ctx token member domain
  in
  let missing_field (binder : Term.binder) closure projection domain =
    match (inherit_field, binder.visibility) with
    | Some inherited, Term.Explicit -> inherited projection domain
    | _, Term.Instance ->
        Instances.resolve_binder e ctx expr.first binder domain
    | _ ->
        (* A field's tactic solves it, as for an omitted argument. *)
        Term.set_origin e.core expr.first;
        Metas.omitted_meta e ctx expr.first binder closure domain
  in
  match Eval.force e.core expected with
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some { Term.record = true; _ }
        when (Term.global e.core data).Term.sealed ->
          Session.fail e expr.first
            (Printf.sprintf
               "Constructor of %s is abstract, thus, not in scope here"
               (Term.short_name (Term.global e.core data).Term.name))
      | Some ({ Term.record = true; _ } as info) ->
          let constructor = info.Term.constructors.(0) in
          if e.compile_time = 0 && Session.Ids.mem e.session.erased constructor
          then
            Session.fail e expr.first
              "[RecordIsErased] A record expression corresponding to an erased \
               record constructor must only be used in erased settings";
          let parameters =
            Context.take info.parameters (Session.arguments_of_spine e spine)
          in
          let type_ =
            ref
              (List.fold_left (Session.instantiate_pi e)
                 (Term.global e.core constructor).Term.type_value parameters)
          in
          let term = ref (Term.Con constructor) in
          (* The written field names stand for the record's projections. *)
          if Session.navigating e then
            Array.iter
              (fun projection ->
                let name =
                  Term.short_name (Term.global e.core projection).Term.name
                in
                List.iter
                  (fun (token, _) ->
                    if Lex.matches e.tokens token name then
                      Session.note_global e token projection)
                  fields)
              info.projections;
          let fields = index_record_fields e fields in
          let missing = ref [] in
          Array.iter
            (fun projection ->
              let name =
                Term.short_name (Term.global e.core projection).Term.name
              in
              let value =
                match consume_record_field e fields name with
                | Some _ as written -> written
                | None -> module_field name
              in
              if Option.is_none value then missing := name :: !missing;
              match (Eval.force e.core !type_, value) with
              | Term.VPi (binder, domain, closure), value when binder.irrelevant
                ->
                  (match value with
                  | Some value ->
                      e.erasing <- e.erasing + 1;
                      ignore (check_field binder.erased domain value);
                      e.erasing <- e.erasing - 1
                  | None when Option.is_some inherit_field ->
                      ignore (missing_field binder closure projection domain)
                  | None ->
                      (* An omitted irrelevant field still needs evidence. *)
                      ignore
                        (Metas.irrelevant_meta e ctx expr.first
                           ~erased:binder.erased domain));
                  term := Term.App (!term, Term.Def Term.erased);
                  type_ :=
                    Eval.instantiate e.core closure
                      (Term.VDef (Term.erased, []))
              | Term.VPi (binder, domain, closure), value ->
                  let checked =
                    match value with
                    | Some value -> check_field binder.erased domain value
                    | None -> missing_field binder closure projection domain
                  in
                  term := Term.App (!term, checked);
                  type_ :=
                    Eval.instantiate e.core closure (Session.eval e ctx checked)
              | _ -> raise (Term.Internal "record constructor arity"))
            info.projections;
          check_unused_record_fields e ctx expr fields
            ~record:(Term.short_name (Term.global e.core data).Term.name)
            ~missing:(List.rev !missing);
          !term
      | _ ->
          Session.fail e expr.first
            (Session.show e ctx expected ^ " is not a record type"))
  | other ->
      Session.fail e expr.first
        (Session.show e ctx other ^ " is not a record type")
