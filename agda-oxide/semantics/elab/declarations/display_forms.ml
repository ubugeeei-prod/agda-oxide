let rec pragma_token tokens index =
  if Lex.is_trivia (Lex.kind tokens index) then pragma_token tokens (index + 1)
  else index

(* A common display form drops the explicit record argument and prints
   the instance-opened copy, e.g. [R._+_ _ x y = x + y]. The copy must
   have a different identity: an ordinary open would be recursive.
   Require a local original as the head and a distinct copy on the RHS,
   so the copy cannot itself be the head of another accepted form. *)
let field_display e body head =
  let exception Other in
  let require condition = if not condition then raise Other in
  let global scope name =
    match Scope.find scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> id
    | _ -> raise Other
  in
  try
    let owner, field =
      match String.split_on_char '.' head with
      | [ owner; field ] -> (owner, field)
      | _ -> raise Other
    in
    let scope =
      match Scope.find_module e.Session.scope [ owner ] with
      | Some scope when not scope.ambiguous -> scope
      | _ -> raise Other
    in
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
    let tokens = Lex.scan (Source.of_string body) in
    require (not (Lex.has_errors tokens));
    let index = ref (pragma_token tokens 0) in
    let kind () = Lex.kind tokens !index in
    let take expected =
      require (kind () = expected);
      let text = Lex.text tokens !index in
      index := pragma_token tokens (!index + 1);
      text
    in
    require (take Lex.Name = "DISPLAY");
    require (take Lex.Name = owner);
    ignore (take Lex.Dot);
    require (take Lex.Name = field);
    ignore (take Lex.Underscore);
    let rec names limit acc =
      if kind () <> Lex.Name then List.rev acc
      else (
        require (limit > 0);
        names (limit - 1) (take Lex.Name :: acc))
    in
    let variables = names 8 [] in
    ignore (take Lex.Equals);
    let rhs = names 17 [] in
    require (kind () = Lex.End && rhs <> []);
    require
      (List.length (List.sort_uniq String.compare variables)
      = List.length variables);
    List.iter
      (fun name ->
        require
          ((not (String.contains name '_'))
          && Scope.find e.scope name = None
          && Scope.notations e.scope name = []))
      variables;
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

(* [DISPLAY D _ x = f x] can print a datatype application or an applied
   definition through a local function. For function heads only allow
   earlier targets. Together with the function-only target restriction
   that makes every accepted display chain acyclic. For [Not A = ¬ A]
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
      let global = Term.global e.core dest in
      String.equal global.Term.name (Session.qualified e name)
      && (match global.definition with
         | Term.Function { tree = Some _; _ } -> true
         | _ -> false)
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
  | [ "DISPLAY"; head; "="; target ] -> alias_display e head target
  | "DISPLAY" :: head :: "_" :: _ when field_display e body head -> true
  | [ "DISPLAY"; head; "_"; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:false e head variable target
  | [ "DISPLAY"; head; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:true e head variable target
  | _ -> false
