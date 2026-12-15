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

(* A common display form drops the explicit record argument and prints
   the instance-opened copy, e.g. [R._+_ _ x y = x + y]. The copy must
   have a different identity: an ordinary open would be recursive.
   Require a local original as the head and a distinct copy on the RHS,
   so the copy cannot itself be the head of another accepted form. *)
let field_display e body head =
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
    require (String.equal original.name (Session.qualified e head));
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
    let variables = names c 8 in
    ignore (take c Lex.Equals);
    let rhs = names c 17 in
    require (kind c = Lex.End && rhs <> []);
    check_variables e variables;
    let classify name =
      match Scope.notations e.scope name with
      | [] -> Mixfix.Atom name
      | parts ->
          require (Scope.find e.scope name = None);
          Mixfix.Part (name, name, parts)
    in
    match Mixfix.resolve (Array.of_list (List.map classify rhs)) with
    | Ok (Mixfix.Leaf name) -> variables = [] && String.equal field name
    | Ok
        (Mixfix.Apply (Mixfix.Leaf name, args) | Mixfix.Operator (name, _, args))
      ->
        String.equal name field
        && args = List.map (fun name -> Mixfix.Leaf name) variables
    | _ -> false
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
        Session.Ids.mem e.session.fields field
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
      | _ -> false)
  | _ -> false

(* A postulate can display through a function, but never through an
   alias of a postulate. Keep that restriction on all application
   targets to exclude indirect cycles through earlier functions. *)
let application_target e name id =
  let g = Term.global e.Session.core id in
  String.equal g.Term.name (Session.qualified e name)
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
    require (application_target e target (global e.scope target));
    let arguments = names c 8 in
    kind c = Lex.End
    && List.sort String.compare arguments = List.sort String.compare variables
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
  | Some source, Some dest -> (
      application_target e name dest
      &&
      match (Term.global e.core source).definition with
      | Term.Datatype { defined = true; _ } -> not prefix
      | Term.Function { tree = Some (Term.Body (Term.Def id)); _ } when prefix
        ->
          dest < source && id = dest
      | Term.Function { tree = Some _; _ } -> (not prefix) && dest < source
      | _ -> false)
  | _ -> false

let checked e body = function
  | "DISPLAY" :: _ :: nested :: _ when String.starts_with ~prefix:"(" nested ->
      nested_display e body
  | [ "DISPLAY"; head; "="; _ ] when String.contains head '.' ->
      qualified_alias e body
  | [ "DISPLAY"; head; "="; target ] -> alias_display e head target
  | "DISPLAY" :: head :: "_" :: _ when field_display e body head -> true
  | [ "DISPLAY"; head; "_"; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:false e head variable target
  | [ "DISPLAY"; head; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:true e head variable target
  | _ -> false
