(* DISPLAY pragmas change how terms print. Check the forms below completely,
   as Agda does when it adds them; any other form remains undecided. *)

module Reader = Display_reader
module Targets = Display_targets

let require, is_bare = Reader.(require, is_bare)
let has_notation (e : Session.state) name = Scope.notations e.scope name <> []

(* A common display form drops the explicit record argument and prints
   the instance-opened copy, e.g. [R._+_ _ x y = x + y]. The copy must
   have a different identity: an ordinary open would be recursive.
   A local mixfix helper may additionally hide leading indices. *)

type field_copy = {
  owner : string;
  field : string;
  member : int;  (** of the record *)
  copy : int;  (** in scope *)
  is_local : bool;  (** whether the enclosing module declares [member] *)
}

(* Instance opening also forwards record methods. Check the
   recorded origin and the unapplied body, since an ordinary
   module application can supply other arguments. *)
let is_forwarded_method (e : Session.state) { owner; member; copy; _ } =
  Session.copied_from e.session copy = member
  && Option.is_some (Session.record_origin e (Targets.global e.scope owner))
  && Targets.has_clauses e member
  &&
  match (Term.global e.core copy).definition with
  | Term.Function { tree = Some (Term.Body (Term.Def id)); _ } -> id = member
  | _ -> false

let is_opened_copy (e : Session.state) ({ member; copy; _ } as field) =
  match Session.Ids.find_opt e.session.field_origins copy with
  | Some (origin, _) ->
      origin = member && Session.Ids.mem e.session.fields member
  | None -> is_forwarded_method e field

let field_copy (e : Session.state) head =
  let owner, field =
    match String.split_on_char '.' head with
    | [ owner; field ] -> (owner, field)
    | _ -> raise Reader.Unsupported
  in
  let member = Targets.global (Targets.owner_scope e owner) field in
  let copy = Targets.global e.scope field in
  let is_local =
    String.equal (Term.global e.core member).name (Session.qualified e head)
  in
  let result = { owner; field; member; copy; is_local } in
  require (copy <> member && Targets.is_original e member);
  require (is_local || Targets.is_field_of_owner e member ~owner ~name:field);
  require (is_opened_copy e result);
  result

let rec hidden_indices c count =
  if not (Reader.skip_if c Lex.Underscore) then count
  else (
    require (count < 2);
    hidden_indices c (count + 1))

(* The written explicit arguments of a type, including the receiver. *)
let explicit_arity (e : Session.state) type_ =
  let rec count arity = function
    | Term.Pi (binder, _, body) ->
        Term.tick e.core;
        count
          (if binder.visibility = Term.Explicit then arity + 1 else arity)
          body
    | _ -> arity
  in
  count 0 type_

(* The helper must print the one remaining variable exactly once. *)
let displays_through_helper (e : Session.state) { member; is_local; _ } ~hidden
    resolved variables =
  require (is_local && Session.Ids.mem e.session.fields member);
  require (explicit_arity e (Term.global e.core member).type_ = hidden + 2);
  match (resolved, variables) with
  | Ok (Mixfix.Operator (name, _, [ Mixfix.Leaf argument ])), [ variable ]
    when String.equal argument variable ->
      let target = Targets.global e.scope name in
      Targets.is_application_target e name target && Targets.add e member target
  | _ -> false

let displays_through_copy e { field; member; copy; _ } resolved variables =
  (match resolved with
  | Ok (Mixfix.Leaf name) -> variables = [] && String.equal field name
  | Ok
      ( Mixfix.Apply (Mixfix.Leaf name, arguments)
      | Mixfix.Operator (name, _, arguments) ) ->
      String.equal name field && arguments = Targets.leaves variables
  | _ -> false)
  && Targets.add e member copy

let field_display (e : Session.state) body head =
  Reader.accepts @@ fun () ->
  let field = field_copy e head in
  let c = Reader.start body in
  require (Reader.name c = field.owner);
  Reader.skip c Lex.Dot;
  require (Reader.name c = field.field);
  Reader.skip c Lex.Underscore;
  let hidden = hidden_indices c 0 in
  let variables = Reader.names c ~limit:8 in
  Reader.equals c;
  let right = Reader.names c ~limit:17 in
  Reader.finish c;
  require (right <> []);
  Targets.require_variables e variables;
  let resolved = Targets.resolve e right in
  if hidden > 0 then displays_through_helper e field ~hidden resolved variables
  else displays_through_copy e field resolved variables

(* A qualified operator may print through a same-spelled projection
   of an instance-opened record. Require distinct identities and an
   original source. A copied projection cannot itself head another
   such display. *)
let qualified_alias (e : Session.state) body =
  Reader.accepts @@ fun () ->
  let c = Reader.start body in
  let owner, operator = Reader.qualified c in
  require (String.contains operator '_');
  Reader.equals c;
  require (Reader.name c = operator);
  Reader.finish c;
  let source = Targets.global (Targets.owner_scope e owner) operator in
  let target = Targets.global e.scope operator in
  require (source <> target && Targets.is_original e source);
  require (not (Session.Ids.mem e.session.field_origins source));
  require (not (has_notation e operator));
  require (Targets.has_clauses e source);
  match Session.Ids.find_opt e.session.field_origins target with
  | Some (field, _) ->
      Session.Ids.mem e.session.fields field && Targets.add e source target
  | None -> false

(* An unapplied projection can print as a different record's
   instance-opened field. Check both owners before adding the edge. *)
let projection_alias (e : Session.state) body =
  Reader.accepts @@ fun () ->
  let c = Reader.start body in
  let owner = Reader.name c in
  Reader.skip c Lex.Dot;
  let field = Reader.name c in
  Reader.equals c;
  let name = Reader.name c in
  Reader.finish c;
  require (is_bare owner && is_bare field && is_bare name);
  let source = Targets.global (Targets.owner_scope e owner) field in
  let target = Targets.global e.scope name in
  require (not (has_notation e name));
  require (Targets.is_original e source);
  require (Targets.is_field_of_owner e source ~owner ~name:field);
  match Session.Ids.find_opt e.session.field_origins target with
  | Some (origin, _) ->
      origin <> source
      && Session.Ids.mem e.session.fields origin
      && Session.copied_field_visibility e target 0 = Term.Instance
      && Targets.add e source target
  | None -> false

(* [DISPLAY f = p] for a function that only applies the postulate [p]. *)
let alias_display (e : Session.state) head target =
  let displays source target =
    let global = Term.global e.core source in
    String.equal global.name (Session.qualified e head)
    && Targets.is_original e source
    && (not (Session.Ids.mem e.session.field_origins source))
    &&
    match global.definition with
    | Term.Function { tree = Some tree; _ } ->
        Targets.aliased_postulate e.core global.type_ tree = Some target
        && Targets.add e source target
    | _ -> false
  in
  is_bare head && is_bare target
  &&
  match (Targets.find e.scope head, Targets.find e.scope target) with
  | Some source, Some target when target < source -> displays source target
  | _ -> false

(* A postulate applied to a single nested qualified definition and
   variables. A constant inside the nested pattern is resolved as a
   definition, never introduced as a display variable. The right side
   can permute the variables but must use each exactly once. *)
let nested_display (e : Session.state) body =
  Reader.accepts @@ fun () ->
  let c = Reader.start body in
  let head = Reader.name c in
  let source = Targets.global e.scope head in
  require (is_bare head && not (has_notation e head));
  require ((Term.global e.core source).definition = Term.Axiom);
  let inner =
    Reader.in_parentheses c (fun () ->
        let owner, fn = Reader.qualified c in
        require (is_bare owner && is_bare fn);
        require
          (Targets.has_clauses e
             (Targets.global (Targets.owner_scope e owner) fn));
        let constant = Reader.name c in
        require (not (has_notation e constant));
        ignore (Targets.global e.scope constant);
        Reader.names c ~limit:8)
  in
  let outer = Reader.names c ~limit:(8 - List.length inner) in
  require (inner <> [] && outer <> []);
  let variables = inner @ outer in
  Targets.require_variables e variables;
  Reader.equals c;
  let name = Reader.name c in
  require (is_bare name && not (has_notation e name));
  let target = Targets.global e.scope name in
  require (Targets.is_application_target e name target);
  let arguments = Reader.names c ~limit:8 in
  Reader.finish c;
  List.sort String.compare arguments = List.sort String.compare variables
  && Targets.add e source target

(* [DISPLAY D _ x = f x] can print a datatype application or an applied
   definition through a local function. For function heads only allow
   earlier function targets in addition to the restrictions above.
   For [Not A = ¬ A]
   also check that [Not] forwards directly to the unique prefix [¬_]. *)
let application_display ~prefix (e : Session.state) head variable target =
  let name = if prefix then target ^ "_" else target in
  let is_unique_prefix () =
    Scope.find e.scope target = None
    &&
    match Scope.notations e.scope target with
    | [ notation ] -> String.equal notation.Mixfix.name name
    | _ -> false
  in
  let can_display source target =
    match (Term.global e.core source).definition with
    | Term.Datatype { defined = true; _ } -> not prefix
    | Term.Function { tree = Some (Term.Body (Term.Def id)); _ } when prefix ->
        target < source && id = target
    | Term.Function { tree = Some _; _ } -> (not prefix) && target < source
    | _ -> false
  in
  is_bare head && is_bare variable && is_bare target
  && Scope.find e.scope variable = None
  && (not (has_notation e variable))
  && ((not prefix) || is_unique_prefix ())
  &&
  match (Targets.find e.scope head, Targets.find e.scope name) with
  | Some source, Some target ->
      Targets.is_application_target e name target
      && can_display source target
      && Targets.add e source target
  | _ -> false

(* A named where helper can display through a binary operator.
   Resolve the right side with the same notation table as source terms.
   Keep the two variables in order and record the edge for cycle checks. *)
let binary_display (e : Session.state) body =
  Reader.accepts @@ fun () ->
  let c = Reader.start body in
  let owner = Reader.name c in
  Reader.skip c Lex.Dot;
  let fn = Reader.name c in
  require (is_bare fn);
  let source = Targets.global (Targets.owner_scope e owner) fn in
  require (Targets.is_application_target ~owner e (owner ^ "." ^ fn) source);
  let variables = Reader.names c ~limit:2 in
  require (List.length variables = 2);
  Targets.require_variables e variables;
  Reader.equals c;
  let right = Reader.names c ~limit:5 in
  Reader.finish c;
  let is_infix = List.length right = 3 && is_bare owner in
  require (is_infix || List.length right = 5);
  match Targets.resolve e right with
  | Ok (Mixfix.Operator (name, _, arguments))
    when arguments = Targets.leaves variables
         && (is_infix || String.equal owner name) ->
      let target = Targets.global e.scope name in
      Targets.is_application_target e name target && Targets.add e source target
  | _ -> false

let checked e body = function
  | "DISPLAY" :: head :: _ :: _ :: "=" :: ([ _; _; _ ] | [ _; _; _; _; _ ])
    when String.contains head '.' && binary_display e body ->
      true
  | "DISPLAY" :: _ :: nested :: _
    when String.starts_with ~prefix:"(" nested && nested_display e body ->
      true
  | [ "DISPLAY"; head; "="; _ ] when String.contains head '.' ->
      qualified_alias e body || projection_alias e body
  | [ "DISPLAY"; head; "="; target ] -> alias_display e head target
  | "DISPLAY" :: head :: "_" :: _ when field_display e body head -> true
  | [ "DISPLAY"; head; "_"; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:false e head variable target
  | [ "DISPLAY"; head; variable; "="; target; argument ]
    when String.equal variable argument ->
      application_display ~prefix:true e head variable target
  | "DISPLAY" :: _ :: _ :: _ :: "=" :: _ :: _ :: _ ->
      Display_helpers.check e body
  | "DISPLAY" :: _ when String.contains body '(' -> Display_helpers.check e body
  | _ -> false
