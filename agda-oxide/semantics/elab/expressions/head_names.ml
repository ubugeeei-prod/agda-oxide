type head =
  | Head_term of Term.term * Term.value
  | Head_constructors of int list * int
  | Head_sort of Session.universe
  | Head_synonym of Session.synonym * int
  | Head_projections of Session.entity list

let global_reference = Session.global_reference

(* Upstream refuses to form a sort in Prop without the option, even when
   Agda.Primitive brings the name into scope. *)
let require_prop e token =
  if not (Options.prop e.Session.options) then
    Session.fail e token "Prop is disabled: it needs the --prop option"

(* A variable whose type is in Prop is irrelevant, but every position that
   accepts it is in Prop too: whatever is built from it is a proof. *)
let relevant_use ?parameter e ctx token index =
  let binder : Term.binder = List.nth ctx.Context.binders index in
  let name () =
    let name = List.nth ctx.names index in
    if name <> "" then name
    else match parameter with Some name -> name | None -> Session.text e token
  in
  if
    e.Session.erasing = 0 && binder.Term.irrelevant
    && not (Session.proposition e ctx (List.nth ctx.types index))
  then
    Session.fail e token
      (Printf.sprintf
         "%s is irrelevant, so it cannot be used in a relevant position"
         (name ()))
  else if e.compile_time = 0 && binder.erased then
    Session.fail e token
      (Printf.sprintf
         "[VariableIsErased] Variable %s is declared erased, so it cannot be \
          used here"
         (name ()))
  else if not (Context.flat_use ctx (ctx.level - 1 - index)) then
    Session.fail e token
      (Printf.sprintf
         "[VariableIsOfUnusableCohesion] Variable %s is not flat, so it cannot \
          be used in a flat argument"
         (name ()))

(* A definition of an enclosing module takes the module's parameters. Agda
   reports the first one that this position cannot use. *)
let usable_parameters e (ctx : Context.t) token id prefix =
  if ctx.flat_from > 0 then (
    (* A value of a let expression is an ordinary variable. One that a flat
       argument binds itself cannot be told from the last one outside it
       while neither has a variable in between: refuse both. *)
    if
      prefix <= ctx.flat_from && Session.Ids.mem e.Session.session.let_values id
    then
      Session.fail e token
        (Printf.sprintf
           "[VariableIsOfUnusableCohesion] Variable %s is not flat, so it \
            cannot be used in a flat argument"
           (Session.text e token));
    for slot = 0 to min prefix ctx.flat_from - 1 do
      Term.tick e.core;
      if not (Context.flat_use ctx slot) then
        Session.fail e token
          (Printf.sprintf
             "[InvalidModalTelescopeUse] The module parameter %s is used here \
              indirectly, but it is not flat"
             (List.nth ctx.names (ctx.level - 1 - slot)))
    done)

(* Agda's [DefinitionIsErased]: an erased definition, constructor, or
   projection is usable only in compile-time mode. *)
let fail_erased_use ?last e token =
  let name =
    match last with
    | Some last ->
        Parse.name_text e.Session.tokens
          { first = token; last; form = Parse.Ident }
    | None -> Session.text e token
  in
  Session.fail e token
    (Printf.sprintf
       "[DefinitionIsErased] Identifier %s is declared erased, so it cannot be \
        used here"
       name)

let erased_use ?last e token id =
  (* The same checked Glue interface can be imported by both cubical
     modes. Its primitives are erased only in the erased consumer. *)
  if
    e.Session.compile_time = 0
    && (Session.Ids.mem e.session.erased id
       || Options.cubical e.options = `Erased
          &&
          match (Term.global e.core id).Term.definition with
          | Term.Primitive
              (Term.Kan ((Term.Glue_type _ | Term.Glue _ | Term.Unglue _), _))
            ->
              true
          | _ -> false)
  then fail_erased_use ?last e token

let check_alias_use ?last e token = function
  | Session.Erased_alias _ when e.Session.compile_time = 0 ->
      fail_erased_use ?last e token
  | _ -> ()

(* The global that [quote name] denotes, as Agda's [quote] resolves it: a
   defined name or an unambiguous constructor, never a bound variable. *)
let rec quoted_name e ctx (name : Parse.expr) =
  match name.form with
  | Parse.Paren inner -> quoted_name e ctx inner
  | Parse.Ident -> (
      let variable () =
        Session.fail e name.first
          ("quote: " ^ Session.text e name.first
         ^ " is a variable, not a defined name")
      in
      if
        name.first = name.last
        && Context.lookup ctx (Session.text e name.first) >= 0
      then variable ();
      match Session.find_entry e name with
      | Some entry -> (
          match Session.entry_names entry with
          | [ quoted ] ->
              let id = Term.name_target quoted in
              if Session.Ids.mem e.Session.session.let_values id then
                variable ();
              Session.warn_named_use e name.first id;
              quoted
          | [] -> (
              match entry.entity with
              | Session.Ambiguous candidates ->
                  Session.ambiguous e name.first candidates
              | _ -> Session.fail e name.first "quote needs a defined name")
          | _ ->
              Session.fail e name.first
                ("quote: ambiguous name " ^ Session.text e name.last))
      | None ->
          Session.fail e name.first ("not in scope: " ^ Session.text e name.last)
      )
  | _ -> Session.fail e name.first "quote needs a defined name"

let name_literal e ctx token name =
  match Session.builtin e "QNAME" with
  | Some type_ -> (Term.Name (quoted_name e ctx name), Term.VDef (type_, []))
  | None ->
      Session.fail e token
        "quote needs the QNAME builtin (Agda.Builtin.Reflection)"

let head_of_local e ctx token index =
  relevant_use e ctx token index;
  Head_term (Term.Var index, List.nth ctx.Context.types index)

(* Check the option at the use site, including for imported records. The
   enabled projection is itself an irrelevant definition. *)
let irrelevant_projection e token =
  if not (Options.irrelevant_projections e.Session.options) then
    Session.fail e token
      "the projection of an irrelevant field cannot be used: match on the \
       record's constructor instead";
  if e.erasing = 0 && not e.irrelevant_body then
    Session.fail e token
      ("[DefinitionIsIrrelevant] " ^ Session.text e token
     ^ " is declared irrelevant, so it cannot be used here")

(* In a pair of maps, a later operand can determine which constructor
   the first map's pattern binder names. Inspect only the syntax and
   the first component of a two-field eta record. *)
let pair_pattern (e : Session.state) (arg : Operators.argument) domain =
  (* Recognize the ordinary grouped form in one match. Only nested
     groups need a walk, charged once per recursive step. *)
  let rec ungroup (atom : Parse.expr) =
    match atom.form with
    | Parse.Paren ({ form = Parse.Paren _; _ } as inner) ->
        Term.tick e.core;
        ungroup inner
    | Parse.Paren inner -> inner.form
    | form -> form
  in
  let pattern atom =
    match ungroup atom with
    | Parse.Lambda
        ({ pattern = Some _; visibility = Explicit; type_ = None; _ } :: _, _)
      ->
        true
    | _ -> false
  in
  let written atom =
    match ungroup atom with
    | Parse.Raw_app [ first; _; _ ] -> pattern first
    | _ -> false
  in
  arg.arg_checker = None && arg.arg_binders = []
  && (match arg.arg_tree with
     | Mixfix.Leaf atom -> written atom
     | Mixfix.Operator (_, _, [ Mixfix.Leaf first; _ ]) -> pattern first
     | _ -> false)
  &&
  match Eval.force e.core domain with
  | Term.VDef (id, Term.EApp _ :: Term.EApp head :: _)
    when id >= 0 && Term.eta_record e.core id
         && Array.length (Term.datatype_info e.core id).projections = 2 -> (
      match Eval.force e.core (Eval.force_operand e.core head) with
      | Term.VPi ({ visibility = Term.Explicit; _ }, input, _) -> (
          match Eval.force e.core input with Term.VFlex _ -> true | _ -> false)
      | _ -> false)
  | _ -> false

(* The macro that [atom] names, if it names one that no variable hides. *)
let macro_entity e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident
    when atom.first <> atom.last
         || Context.lookup ctx (Session.text e atom.first) < 0 -> (
      match Session.find_entity e atom with
      | Some (Session.Global { id; _ } as entity)
        when Session.Ids.mem e.Session.session.macros id ->
          Some entity
      | _ -> None)
  | _ -> None

(* A mixfix origin contains only the first written part of the name.
   Resolve the whole operator, respecting qualification and local shadowing,
   before asking whether its arguments need quotation. *)
let apply_macro e ctx tree expected =
  if Session.Ids.length e.Session.session.macros = 0 then None
  else
    let ready () =
      match expected with
      | None -> true
      | Some type_ -> (
          match Eval.force e.core type_ with
          | Term.VPi (binder, _, _) -> binder.visibility = Term.Explicit
          | _ -> true)
    in
    match tree with
    | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) -> (
        match macro_entity e ctx atom with
        | Some entity when ready () ->
            let arguments =
              match tree with Mixfix.Apply (_, args) -> args | _ -> []
            in
            Some (e.hooks.macro e ctx atom.first entity arguments expected)
        | _ -> None)
    | Mixfix.Operator (name, origin, arguments) -> (
        match Operators.operator_entry e ctx name origin with
        | Some entry -> (
            match Operators.selected_infix e origin.first entry with
            | Session.Global { id; _ } as entity
              when Session.Ids.mem e.session.macros id && ready () ->
                Session.warn_entity_use e origin.first entity;
                Session.note_parts e origin.first name;
                Some
                  (e.hooks.macro e ctx origin.first entity arguments expected)
            | _ -> None)
        | None -> None)
    | _ -> None

(* Where a constructor that a module application copies is written, the
   copies it can stand for. Agda rejects two copies of one constructor
   ([CantResolveOverloadedConstructorsTargetingSameDatatype]). *)
let remember_fixed_constructors e token uses =
  if List.exists (fun use -> use.Session.fixed <> None) uses then (
    let rec repeated = function
      | [] -> false
      | use :: rest ->
          List.exists
            (fun other -> other.Session.constructor = use.Session.constructor)
            rest
          || repeated rest
    in
    if repeated uses then
      Session.fail e token
        "cannot resolve overloaded constructors targeting the same datatype";
    Hashtbl.replace e.Session.fixed_constructors token uses)

let rec head_of_entity ?last e ctx token entity =
  Session.note_entity e (Option.value last ~default:token) entity;
  match entity with
  | Session.Erased_alias original as alias ->
      check_alias_use ?last e token alias;
      head_of_entity ?last e ctx token original
  | Session.Global { id; prefix; _ } ->
      erased_use ?last e token id;
      if Session.Ids.mem e.Session.session.irrelevant id then
        if Session.Ids.mem e.session.field_names id then
          irrelevant_projection e token
        else if
          match Session.Ids.find_opt e.session.irrelevant_lambda id with
          | None -> e.erasing = 0 && not e.irrelevant_body
          (* An enclosing dotted argument cannot grant permission to use
             a variable introduced inside it. A deeper dotted argument can. *)
          | Some depth -> e.erasing <= depth && id >= e.captured_patterns
        then
          Session.fail e token
            (Printf.sprintf
               "%s is declared irrelevant, so it cannot be used here"
               (Session.text e token));
      usable_parameters e ctx token id prefix;
      let term, type_ = global_reference e ctx id prefix in
      Head_term (term, type_)
  | Session.Constructors uses -> (
      (* The constructors of an abstract datatype are not in scope outside
         the abstract definitions that see it. *)
      let hidden { Session.constructor; _ } =
        (Term.global e.core (Session.constructor_of e constructor).Term.datatype)
          .Term.sealed
      in
      let visible = List.filter (fun use -> not (hidden use)) uses in
      List.iter
        (fun use -> erased_use ?last e token use.Session.constructor)
        visible;
      match visible with
      | [] ->
          Session.fail e token
            (Printf.sprintf
               "Constructor %s is abstract, thus, not in scope here"
               (Session.text e token))
      | visible ->
          remember_fixed_constructors e token visible;
          Head_constructors (Session.constructor_ids visible, token))
  | Session.Sort_name universe -> Head_sort universe
  | Session.Generalizable index -> (
      match e.generalizing with
      | Some _ ->
          if
            e.session.generalizables.(index).Session.variable_binder.irrelevant
            && e.erasing = 0 && not e.irrelevant_body
          then
            Session.fail e token
              ("[DefinitionIsIrrelevant] " ^ Session.text e token
             ^ " is declared irrelevant, so it cannot be used here");
          let meta, type_ = e.hooks.generalize e index in
          Head_term (Session.quote e ctx meta, type_)
      | None ->
          Session.fail e token
            "a generalizable variable can only be used in a type signature")
  | Session.Notation _ ->
      Session.fail e token "a notation can only be used with all of its parts"
  | Session.Synonym candidates ->
      Head_synonym (Synonyms.resolve e token candidates, token)
  | Session.Ambiguous candidates as entity -> (
      match Session.field_candidates e entity with
      | Some candidates -> Head_projections candidates
      | None -> Session.ambiguous e token candidates)

let head_of_use ?last e ctx token entity =
  Session.warn_entity_use e token entity;
  head_of_entity ?last e ctx token entity

let require_two_level e token =
  if not (Options.two_level e.Session.options) then
    Session.fail e token
      "Universe SSet is disabled (use option --two-level to enable SSet)"

let fixed_sort e token universe level =
  if level > Session.max_sort_suffix then
    Session.unsupported e token
      ("universe level above " ^ string_of_int Session.max_sort_suffix);
  match universe with
  | Session.Set_name ->
      Head_term
        ( Term.Sort (Term.Universe (Operators.closed_level_term level)),
          Term.VSort (Term.VUniverse (Operators.closed_level (level + 1))) )
  | Session.Prop_name ->
      require_prop e token;
      Head_term
        ( Term.Sort (Term.Proposition (Operators.closed_level_term level)),
          Term.VSort (Term.VUniverse (Operators.closed_level (level + 1))) )
  | Session.Omega_name ->
      Head_term
        (Term.Sort (Term.Omega level), Term.VSort (Term.VOmega (level + 1)))
  | Session.Prop_omega_name ->
      require_prop e token;
      Head_term
        ( Term.Sort (Term.Proposition_omega level),
          Term.VSort (Term.VOmega (level + 1)) )
  | Session.Strict_name ->
      require_two_level e token;
      Head_term
        ( Term.Sort (Term.Strict (Operators.closed_level_term level)),
          Term.VSort (Term.VStrict (Operators.closed_level (level + 1))) )
  | Session.Strict_omega_name ->
      require_two_level e token;
      Head_term
        ( Term.Sort (Term.Strict_omega level),
          Term.VSort (Term.VStrict_omega (level + 1)) )
  | Session.Level_universe_name | Session.Interval_universe_name ->
      raise (Term.Internal "suffix on a special sort")

let scoped_head ?last e ctx scope token name =
  let exact = Scope.find scope name in
  match Session.suffixed_sort scope name with
  | None -> (
      match exact with
      | Some entry ->
          Some
            (head_of_use ?last e ctx token
               (Operators.selected_infix e token entry))
      | None -> None)
  | Some (Session.Suffixed_sort (universe, level)) when Option.is_none exact ->
      Some (fixed_sort e token universe level)
  | Some _ -> Session.fail e token ("ambiguous name: " ^ name)

let head_of_name e ctx token name =
  let index = Context.lookup ctx name in
  if index >= 0 then (
    if Session.navigating e then
      Session.note e ~first:token ~last:token
        (Resolutions.Local
           {
             name;
             level = ctx.Context.level;
             binders = ctx.binders;
             type_ = List.nth ctx.types index;
           });
    head_of_local e ctx token index)
  else
    match scoped_head e ctx e.Session.scope token name with
    | Some head -> head
    | None -> Session.fail e token ("not in scope: " ^ name)

let head_of_atom e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first = atom.last ->
      Some (head_of_name e ctx atom.first (Session.text e atom.first))
  | Parse.Ident -> (
      Session.note_components e atom;
      let head =
        match Session.qualifier e atom with
        | Some scope ->
            scoped_head ~last:atom.last e ctx scope atom.first
              (Session.text e atom.last)
        | None -> None
      in
      match head with
      | Some _ -> head
      | None ->
          Session.fail e atom.first
            ("not in scope: " ^ Parse.name_text e.Session.tokens atom))
  | _ -> None

(* A sort name applied to a level. [check] checks the level. *)
let sort_application ~check e ctx token universe arguments =
  match (universe, arguments) with
  | Session.Set_name, [] ->
      ( Term.Sort (Term.Universe (Term.Def Term.level_zero)),
        Term.VSort (Term.VUniverse (Operators.closed_level 1)) )
  | Session.Prop_name, [] ->
      require_prop e token;
      ( Term.Sort (Term.Proposition (Term.Def Term.level_zero)),
        Term.VSort (Term.VUniverse (Operators.closed_level 1)) )
  | Session.Omega_name, [] ->
      (Term.Sort (Term.Omega 0), Term.VSort (Term.VOmega 1))
  | Session.Level_universe_name, [] ->
      ( Term.Sort Term.Level_universe,
        Term.VSort (Term.VUniverse (Operators.closed_level 1)) )
  | Session.Level_universe_name, _ ->
      Session.fail e token "LevelUniv takes no arguments"
  | Session.Interval_universe_name, [] ->
      ( Term.Sort Term.Interval_universe,
        Term.VSort (Term.VStrict (Operators.closed_level 1)) )
  | Session.Strict_name, [] ->
      require_two_level e token;
      ( Term.Sort (Term.Strict (Term.Def Term.level_zero)),
        Term.VSort (Term.VStrict (Operators.closed_level 1)) )
  | Session.Strict_omega_name, [] ->
      require_two_level e token;
      (Term.Sort (Term.Strict_omega 0), Term.VSort (Term.VStrict_omega 1))
  | Session.Prop_omega_name, [] ->
      require_prop e token;
      (Term.Sort (Term.Proposition_omega 0), Term.VSort (Term.VOmega 1))
  | ( (Session.Set_name | Session.Prop_name | Session.Strict_name),
      [ { Operators.arg_visibility = Term.Explicit; arg_tree; arg_checker; _ } ]
    ) ->
      if universe = Session.Prop_name then require_prop e token;
      if universe = Session.Strict_name then require_two_level e token;
      if not (Options.universe_polymorphism e.Session.options) then
        Session.fail e token
          "Universe polymorphism is disabled (use option \
           --universe-polymorphism to allow level arguments to sorts)";
      let level_type = Term.VDef (Term.level_type, []) in
      let level =
        match arg_checker with
        | Some checker -> checker ctx level_type
        | None -> check e ctx arg_tree level_type
      in
      let successor = Eval.level_successor e.core (Session.eval e ctx level) in
      if universe = Session.Strict_name then
        (Term.Sort (Term.Strict level), Term.VSort (Term.VStrict successor))
      else if universe = Session.Set_name then
        (Term.Sort (Term.Universe level), Term.VSort (Term.VUniverse successor))
      else
        ( Term.Sort (Term.Proposition level),
          Term.VSort (Term.VUniverse successor) )
  | _ -> Session.fail e token "a sort takes at most one explicit level argument"

(* An applied record module can export a projection-like definition
   both directly and through its record namespace. Follow only copies
   that keep the same receiver, stopping at the defining record. *)
let rec scoped_origin (e : Session.state) record id =
  let parent = Session.copied_from e.session id in
  if parent < 0 then id
  else (
    Term.tick e.core;
    match Session.Ids.find_opt e.session.field_scoped parent with
    | Some (owner, _) when owner = record -> scoped_origin e record parent
    | _ -> id)

(* An ordinary postfix field is an application with its parameters
   omitted. Check each instance against the receiver's argument even
   when the receiver already determines the record head. *)
let projection_principal ~supplied (e : Session.state) ctx token record
    projection values =
  let rec go slot type_ = function
    | [] -> type_
    | value :: rest -> (
        match Eval.force e.core type_ with
        | Term.VPi (binder, domain, closure) ->
            (if
               (not supplied)
               && binder.visibility = Term.Instance
               && slot >= Session.shared_parameters e ctx record
             then
               let evidence =
                 Instances.resolve_binder e ctx token binder domain
               in
               if not binder.irrelevant then
                 Session.unify e ctx token (Session.eval e ctx evidence) value);
            go (slot + 1) (Eval.instantiate e.core closure value) rest
        | _ -> raise (Term.Internal "projection parameter telescope"))
  in
  go 0 (Term.global e.core projection).type_value values

(* Selecting a field of the current eta record must not rebuild the
   constructor and evaluate the clause that is doing the selection. *)
let sibling_field (e : Session.state) data index receiver fallback =
  if e.active_copatterns = [] then fallback
  else
    match Term.spine_view [] receiver with
    | Term.Def id, arguments
      when List.mem id e.active_copatterns
           && not (Term.global e.core id).Term.sealed -> (
        match Session.Ids.find_opt e.session.copattern_fields id with
        | Some (owner, fields)
          when owner = data && fields.(index) <> Term.erased -> (
            let auxiliary = fields.(index) in
            match Term.global e.core auxiliary with
            | {
             Term.sealed = false;
             definition = Term.Function { Term.tree = Some _; _ };
             _;
            } ->
                List.fold_left
                  (fun head arg -> Term.App (head, arg))
                  (Term.Def auxiliary) arguments
            | _ -> fallback)
        | _ -> fallback)
    | _ -> fallback

(* A prefix application includes the record parameters before the
   principal. Only simplify at that exact argument, after checking it.
   A projection passed as a function must keep its remaining telescope. *)
let prefix_field (e : Session.state) term =
  match term with
  | Term.App (fn, ((Term.Def _ | Term.App _) as receiver))
    when e.active_copatterns <> []
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) ->
      let rec select supplied = function
        | Term.App (head, _) ->
            Term.tick e.core;
            select (supplied + 1) head
        | Term.Def projection -> (
            match Session.Ids.find_opt e.session.fields projection with
            | Some (data, index)
              when (not (Term.global e.core projection).sealed)
                   && supplied = (Term.datatype_info e.core data).parameters ->
                sibling_field e data index receiver term
            | _ -> term)
        | _ -> term
      in
      select 0 fn
  | _ -> term
