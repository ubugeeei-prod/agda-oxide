let rec pragma_token tokens index =
  if Lex.is_trivia (Lex.kind tokens index) then pragma_token tokens (index + 1)
  else index

exception Other

let require condition = if not condition then raise Other

type cursor = { tokens : Lex.t; mutable index : int }

let kind c = Lex.kind c.tokens c.index

let take c expected =
  require (kind c = expected);
  let text = Lex.text c.tokens c.index in
  c.index <- pragma_token c.tokens (c.index + 1);
  text

let start body =
  let tokens = Lex.scan (Source.of_string body) in
  require (not (Lex.has_errors tokens));
  let c = { tokens; index = pragma_token tokens 0 } in
  require (take c Lex.Name = "DISPLAY");
  c

let names c limit =
  let rec loop n acc =
    if kind c <> Lex.Name then List.rev acc
    else (
      require (n > 0);
      loop (n - 1) (take c Lex.Name :: acc))
  in
  loop limit []

let global scope name =
  match Scope.find scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> id
  | _ -> raise Other

let owner_scope e owner =
  match Scope.find_module e.Session.scope [ owner ] with
  | Some scope when not scope.ambiguous -> scope
  | _ -> raise Other

let check_variables e variables =
  require
    (List.length (List.sort_uniq String.compare variables)
    = List.length variables);
  List.iter
    (fun name ->
      require
        ((not (String.contains name '_'))
        && Scope.find e.Session.scope name = None
        && Scope.notations e.scope name = []))
    variables

(* Agda's addDisplayForm follows names on the right only. A checked
   form here has one such global. Follow all earlier alternatives for
   it, including forms from imports, before publishing a new edge. *)
let add_display e source target =
  let module Ids = Session.Ids in
  let graph = e.Session.session.display_targets in
  let targets id = Option.value (Ids.find_opt graph id) ~default:[] in
  let tick () = Term.tick e.core in
  let previous = targets source in
  List.exists
    (fun id ->
      tick ();
      id = target)
    previous
  ||
  let seen = Ids.create 4 in
  let rec acyclic = function
    | [] -> true
    | id :: rest ->
        tick ();
        if id = source then false
        else if Ids.mem seen id then acyclic rest
        else (
          Ids.add seen id ();
          let push stack next =
            tick ();
            next :: stack
          in
          acyclic (List.fold_left push rest (targets id)))
  in
  acyclic [ target ]
  &&
  (Ids.replace graph source (target :: previous);
   true)

let resolve_rhs scope rhs =
  let classify name =
    match Scope.notations scope name with
    | [] -> Mixfix.Atom name
    | parts ->
        require (Scope.find scope name = None);
        Mixfix.Part (name, name, parts)
  in
  Mixfix.resolve (Array.of_list (List.map classify rhs))

(* A common display form drops the explicit record argument and prints
   the instance-opened copy, e.g. [R._+_ _ x y = x + y]. The copy must
   have a different identity: an ordinary open would be recursive.
   A local mixfix helper may additionally hide leading indices. *)
let field_display ~helper e body head =
  try
    let owner, field =
      match String.split_on_char '.' head with
      | [ owner; field ] -> (owner, field)
      | _ -> raise Other
    in
    let scope = owner_scope e owner in
    let member = global scope field and copy = global e.scope field in
    let original = Term.global e.core member in
    require (copy <> member && Session.copied_from e.session member < 0);
    let local = String.equal original.name (Session.qualified e head) in
    require
      (local
      ||
      match Session.Ids.find_opt e.session.fields member with
      | Some (record, _) ->
          record = global e.scope owner
          && String.equal original.name
               ((Term.global e.core record).name ^ "." ^ field)
      | None -> false);
    (match Session.Ids.find_opt e.session.field_origins copy with
    | Some (origin, _) ->
        require (origin = member && Session.Ids.mem e.session.fields member)
    | None -> (
        (* Instance opening also forwards record methods. Check the
           recorded origin and the unapplied body, since an ordinary
           module application can supply other arguments. *)
        require (Session.copied_from e.session copy = member);
        require
          (Option.is_some (Session.record_origin e (global e.scope owner)));
        match (original.definition, (Term.global e.core copy).definition) with
        | ( Term.Function { tree = Some _; _ },
            Term.Function { tree = Some (Term.Body (Term.Def id)); _ } ) ->
            require (id = member)
        | _ -> raise Other));
    let c = start body in
    require (take c Lex.Name = owner);
    ignore (take c Lex.Dot);
    require (take c Lex.Name = field);
    ignore (take c Lex.Underscore);
    let rec indices count =
      if kind c <> Lex.Underscore then count
      else (
        require (count < 2);
        ignore (take c Lex.Underscore);
        indices (count + 1))
    in
    let hidden = indices 0 in
    let variables = names c 8 in
    ignore (take c Lex.Equals);
    let rhs = names c 17 in
    require (kind c = Lex.End && rhs <> []);
    check_variables e variables;
    let resolved = resolve_rhs e.scope rhs in
    if hidden > 0 then (
      require local;
      (* Count only written explicit arguments, including the receiver.
         The helper must print the one remaining variable exactly once. *)
      let rec arity n = function
        | Term.Pi (binder, _, body) ->
            Term.tick e.core;
            arity (if binder.visibility = Term.Explicit then n + 1 else n) body
        | _ -> n
      in
      require (Session.Ids.mem e.session.fields member);
      require (arity 0 original.type_ = hidden + 2);
      match (resolved, variables) with
      | Ok (Mixfix.Operator (name, _, [ Mixfix.Leaf arg ])), [ variable ]
        when String.equal arg variable ->
          let target = global e.scope name in
          helper name target && add_display e member target
      | _ -> false)
    else
      (match resolved with
      | Ok (Mixfix.Leaf name) -> variables = [] && String.equal field name
      | Ok
          ( Mixfix.Apply (Mixfix.Leaf name, args)
          | Mixfix.Operator (name, _, args) ) ->
          String.equal name field
          && args = List.map (fun name -> Mixfix.Leaf name) variables
      | _ -> false)
      && add_display e member copy
  with
  | Other -> false
  | Mixfix.Resource_exhausted -> raise (Term.Resource_exhausted Term.Steps)

let bare name =
  (not (String.contains name '_'))
  &&
  let tokens = Lex.scan (Source.of_string name) in
  (not (Lex.has_errors tokens))
  && Lex.kind tokens 0 = Lex.Name
  && Lex.kind tokens 1 = Lex.End
  && String.equal (Lex.text tokens 0) name

let lookup e name =
  match Scope.find e.Session.scope name with
  | Some { entity = Session.Global { id; _ }; _ } -> Some id
  | _ -> None

(* A hidden parameter can become a solved meta application by the time
   the clause is checked. Count hidden arguments without forcing them:
   display forms are syntax, and their arguments are not type checked. *)
let postulate_alias core type_ tree =
  let rec head count = function
    | Term.App (fn, _) when count > 0 ->
        Term.tick core;
        head (count - 1) fn
    | Term.Def id
      when count = 0 && (Term.global core id).definition = Term.Axiom ->
        Some id
    | _ -> None
  in
  let rec hidden count type_ tree =
    Term.tick core;
    match (type_, tree) with
    | ( Term.Pi ({ visibility = Term.Implicit | Term.Instance; _ }, _, codomain),
        Term.Bind rest ) ->
        hidden (count + 1) codomain rest
    | _, Term.Body body -> head count body
    | _ -> None
  in
  hidden 0 type_ tree

(* A qualified operator may print through a same-spelled projection
   of an instance-opened record. Require distinct identities and an
   original source. A copied projection cannot itself head another
   such display. *)
let qualified_alias e body =
  try
    let c = start body in
    let first = c.index in
    let owner = take c Lex.Name in
    ignore (take c Lex.Dot);
    require (c.index = first + 2);
    let operator = take c Lex.Name in
    require (String.contains operator '_');
    ignore (take c Lex.Equals);
    require (take c Lex.Name = operator && kind c = Lex.End);
    let source = global (owner_scope e owner) operator in
    let target = global e.scope operator in
    require (source <> target && Session.copied_from e.session source < 0);
    require (not (Session.Ids.mem e.session.field_origins source));
    require (Scope.notations e.scope operator = []);
    match
      ( (Term.global e.core source).definition,
        Session.Ids.find_opt e.session.field_origins target )
    with
    | Term.Function { tree = Some _; _ }, Some (field, _) ->
        Session.Ids.mem e.session.fields field && add_display e source target
    | _ -> false
  with Other -> false

(* An unapplied projection can print as a different record's
   instance-opened field. Check both owners before adding the edge. *)
let projection_alias e body =
  try
    let c = start body in
    let owner = take c Lex.Name in
    ignore (take c Lex.Dot);
    let field = take c Lex.Name in
    ignore (take c Lex.Equals);
    let name = take c Lex.Name in
    require (kind c = Lex.End && bare owner && bare field && bare name);
    let source = global (owner_scope e owner) field in
    let target = global e.scope name in
    require (Scope.notations e.scope name = []);
    require (Session.copied_from e.session source < 0);
    match
      ( Session.Ids.find_opt e.session.fields source,
        Session.Ids.find_opt e.session.field_origins target )
    with
    | Some (record, _), Some (origin, _) ->
        record = global e.scope owner
        && String.equal (Term.global e.core source).name
             ((Term.global e.core record).name ^ "." ^ field)
        && origin <> source
        && Session.Ids.mem e.session.fields origin
        && Session.copied_field_visibility e target 0 = Term.Instance
        && add_display e source target
    | _ -> false
  with Other -> false

let alias_display e head target =
  bare head && bare target
  &&
  match (lookup e head, lookup e target) with
  | Some source, Some dest when dest < source -> (
      let global = Term.global e.core source in
      String.equal global.Term.name (Session.qualified e head)
      && Session.copied_from e.session source < 0
      && (not (Session.Ids.mem e.session.field_origins source))
      &&
      match global.definition with
      | Term.Function { tree = Some tree; _ } ->
          postulate_alias e.core global.type_ tree = Some dest
          && add_display e source dest
      | _ -> false)
  | _ -> false

(* A postulate can display through a function, but never through an
   alias of a postulate. Keep that restriction on all application
   targets to exclude indirect cycles through earlier functions. *)
let application_target ?owner e name id =
  let g = Term.global e.Session.core id in
  (* A qualified helper can live in a submodule publicly opened by
     its owner. Require the original definition under that owner and
     its exact short name, keeping the resolved identity for cycles. *)
  (String.equal g.Term.name (Session.qualified e name)
  ||
  match owner with
  | Some module_ when not (String.equal name module_) ->
      Session.copied_from e.session id < 0
      && String.starts_with ~prefix:(Session.qualified e module_ ^ ".") g.name
      && String.equal (Term.short_name g.name) (Term.short_name name)
  | _ -> false)
  &&
  match g.definition with
  | Term.Function { tree = Some tree; _ } ->
      postulate_alias e.core g.type_ tree = None
  | _ -> false

(* A postulate applied to a single nested qualified definition and
   variables. A constant inside the nested pattern is resolved as a
   definition, never introduced as a display variable. The right side
   can permute the variables but must use each exactly once. *)
let nested_display e body =
  try
    let c = start body in
    let name () = take c Lex.Name in
    let head = name () in
    let source = global e.Session.scope head in
    require
      (bare head
      && Scope.notations e.scope head = []
      && (Term.global e.core source).definition = Term.Axiom);
    ignore (take c Lex.Left_paren);
    let first = c.index in
    let owner = name () in
    ignore (take c Lex.Dot);
    (* A separated dot would begin a dot pattern. *)
    require (c.index = first + 2);
    let fn = name () in
    require (bare owner && bare fn);
    let member = global (owner_scope e owner) fn in
    (match (Term.global e.core member).definition with
    | Term.Function { tree = Some _; _ } -> ()
    | _ -> raise Other);
    let constant = name () in
    require (Scope.notations e.scope constant = []);
    ignore (global e.scope constant);
    let inner = names c 8 in
    ignore (take c Lex.Right_paren);
    let outer = names c (8 - List.length inner) in
    require (inner <> [] && outer <> []);
    let variables = inner @ outer in
    check_variables e variables;
    ignore (take c Lex.Equals);
    let target = name () in
    require (bare target && Scope.notations e.scope target = []);
    let dest = global e.scope target in
    require (application_target e target dest);
    let arguments = names c 8 in
    kind c = Lex.End
    && List.sort String.compare arguments = List.sort String.compare variables
    && add_display e source dest
  with Other -> false

(* [DISPLAY D _ x = f x] can print a datatype application or an applied
   definition through a local function. For function heads only allow
   earlier function targets in addition to the restrictions above.
   For [Not A = ¬ A]
   also check that [Not] forwards directly to the unique prefix [¬_]. *)
let application_display ~prefix e head variable target =
  bare head && bare variable && bare target
  && Scope.find e.Session.scope variable = None
  && Scope.notations e.scope variable = []
  &&
  let name = if prefix then target ^ "_" else target in
  ((not prefix)
  || Scope.find e.scope target = None
     &&
     match Scope.notations e.scope target with
     | [ notation ] -> String.equal notation.Mixfix.name name
     | _ -> false)
  &&
  match (lookup e head, lookup e name) with
  | Some source, Some dest ->
      application_target e name dest
      && (match (Term.global e.core source).definition with
         | Term.Datatype { defined = true; _ } -> not prefix
         | Term.Function { tree = Some (Term.Body (Term.Def id)); _ }
           when prefix ->
             dest < source && id = dest
         | Term.Function { tree = Some _; _ } -> (not prefix) && dest < source
         | _ -> false)
      && add_display e source dest
  | _ -> false

(* A primitive or function displayed through the owner of a nested
   helper, e.g. [compose _ (fill.system i u) = fill i u]. Variables
   in the left patterns may recur. Check their use as a set since
   display forms describe printing, not linear function clauses. *)
let helper_display e body =
  try
    let c = start body in
    let name () =
      let id = take c Lex.Name in
      require (bare id && Scope.notations e.Session.scope id = []);
      id
    in
    let qualified () =
      let first = c.index in
      let owner = name () in
      if kind c <> Lex.Dot then (owner, owner, global e.scope owner)
      else (
        ignore (take c Lex.Dot);
        require (c.index = first + 2);
        let fn = name () in
        (owner, owner ^ "." ^ fn, global (owner_scope e owner) fn))
    in
    let _, _, source = qualified () in
    let transport =
      match (Term.global e.core source).definition with
      | Term.Function { tree = Some _; _ }
      | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ->
          None
      | Term.Primitive (Term.Kan (Term.Transport, names)) ->
          Some names.endpoints
      | _ -> raise Other
    in
    let atom variables =
      match kind c with
      | Lex.Underscore ->
          ignore (take c Lex.Underscore);
          variables
      | _ ->
          let variable = name () in
          (match Scope.find e.scope variable with
          | None | Some { entity = Session.Generalizable _; _ } -> ()
          | _ -> raise Other);
          variable :: variables
    in
    let hidden read variables =
      ignore (take c Lex.Left_brace);
      let variables = read variables in
      ignore (take c Lex.Right_brace);
      variables
    in
    let rec arguments limit acc =
      match kind c with
      | Lex.Name | Lex.Underscore ->
          require (limit > 0);
          arguments (limit - 1) (atom acc)
      | _ -> acc
    in
    let helper () =
      ignore (take c Lex.Left_paren);
      let owner, fn, id = qualified () in
      require (owner <> fn);
      (match (Term.global e.core id).definition with
      | Term.Function { tree = Some _; _ } -> ()
      | _ -> raise Other);
      owner
    in
    (* The family argument of a transport can be built by nested
       interval operations. Resolve each operation, and distinguish a
       fixed endpoint by identity from a display variable. *)
    let transport_patterns (endpoints : Term.interval_names) =
      let rec family depth =
        match kind c with
        | Lex.Name -> atom []
        | Lex.Left_paren when depth > 0 ->
            ignore (helper ());
            let variables = family (depth - 1) in
            let variables = arguments 4 variables in
            ignore (take c Lex.Right_paren);
            variables
        | _ -> raise Other
      in
      let variables = family 2 in
      (match kind c with
      | Lex.Underscore -> ignore (take c Lex.Underscore)
      | _ ->
          let id = global e.scope (name ()) in
          require (id = endpoints.zero || id = endpoints.one));
      variables
    in
    let rec patterns limit owners variables =
      require (limit > 0);
      let next = patterns (limit - 1) in
      match kind c with
      | Lex.Equals -> (owners, variables)
      | Lex.Left_brace -> next owners (hidden atom variables)
      | Lex.Left_paren ->
          let owner = helper () in
          let variables = arguments 8 variables in
          ignore (take c Lex.Right_paren);
          next (owner :: owners) variables
      | _ -> next owners (atom variables)
    in
    let owners, variables =
      match transport with
      | None -> patterns 9 [] []
      | Some endpoints -> ([], transport_patterns endpoints)
    in
    ignore (take c Lex.Equals);
    let owner, target, dest = qualified () in
    require
      ((match transport with
       | None -> List.mem owner owners
       | Some _ -> String.equal owner target)
      && application_target ~owner e target dest);
    let rec rhs limit acc =
      let read acc = name () :: acc in
      match kind c with
      | Lex.End -> acc
      | _ ->
          require (limit > 0);
          rhs (limit - 1)
            (if kind c = Lex.Left_brace then hidden read acc else read acc)
    in
    let args = rhs 8 [] in
    args <> []
    && List.sort_uniq String.compare args
       = List.sort_uniq String.compare variables
    && add_display e source dest
  with Other -> false

(* A named where helper can display through a binary operator.
   Resolve the right side with the same notation table as source terms.
   Keep the two variables in order and record the edge for cycle checks. *)
let binary_display e body =
  try
    let c = start body in
    let owner = take c Lex.Name in
    ignore (take c Lex.Dot);
    let fn = take c Lex.Name in
    require (bare fn);
    let source = global (owner_scope e owner) fn in
    require (application_target ~owner e (owner ^ "." ^ fn) source);
    let variables = names c 2 in
    require (List.length variables = 2);
    check_variables e variables;
    ignore (take c Lex.Equals);
    let rhs = names c 5 in
    let infix = List.length rhs = 3 && bare owner in
    require (kind c = Lex.End && (infix || List.length rhs = 5));
    match resolve_rhs e.scope rhs with
    | Ok (Mixfix.Operator (name, _, args))
      when args = List.map (fun name -> Mixfix.Leaf name) variables
           && (infix || String.equal owner name) ->
        let dest = global e.scope name in
        application_target e name dest && add_display e source dest
    | _ -> false
  with
  | Other -> false
  | Mixfix.Resource_exhausted -> raise (Term.Resource_exhausted Term.Steps)

let checked e body = function
  | "DISPLAY" :: head :: _ :: _ :: "=" :: [ _; _; _ ]
  | "DISPLAY" :: head :: _ :: _ :: "=" :: [ _; _; _; _; _ ]
    when String.contains head '.' && binary_display e body ->
      true
  | "DISPLAY" :: _ :: nested :: _
    when String.starts_with ~prefix:"(" nested && nested_display e body ->
      true
  | [ "DISPLAY"; head; "="; _ ] when String.contains head '.' ->
      qualified_alias e body || projection_alias e body
  | [ "DISPLAY"; head; "="; target ] -> alias_display e head target
  | "DISPLAY" :: head :: "_" :: _
    when field_display ~helper:(application_target e) e body head ->
      true
  | [ "DISPLAY"; head; "_"; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:false e head variable target
  | [ "DISPLAY"; head; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:true e head variable target
  | "DISPLAY" :: _ :: _ :: _ :: "=" :: _ :: _ :: _ -> helper_display e body
  | "DISPLAY" :: _ when String.contains body '(' -> helper_display e body
  | _ -> false
