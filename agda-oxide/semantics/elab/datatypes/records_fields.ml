(* A record without a field block has no restricted prefix. Track the two
   positions separately to avoid a pair for every declaration. *)
let[@zero_alloc] last_field declarations =
  let rec scan index last = function
    | [] -> last
    | (declaration : Parse.declaration) :: rest ->
        let last =
          match declaration.decl with
          | Parse.Block (Parse.Field, _) -> index
          | _ -> last
        in
        scan (index + 1) last rest
  in
  scan 0 (-1) declarations

(* A later field can constrain the type or universe of a record parameter.
   Check the complete field telescope when its header still has such goals. *)
let has_open_parameters (e : Session.state) id =
  List.exists
    (fun (owner, first, limit) ->
      owner = id && Metas.has_open_meta e first limit)
    e.deferred

(* Whether a clause only gives a value, without local definitions. *)
let is_simple (clause : Parse.clause) =
  clause.withs = [] && clause.rewrites = [] && clause.using_ = []
  && clause.with_patterns = [] && clause.where_ = None && clause.rhs <> None

(* Whether a pattern only takes records with eta apart. *)
let rec is_record_pattern e = function
  | Session.P_var _ | Session.P_wild -> true
  | Session.P_con (constructors, arguments, _) ->
      List.for_all
        (fun constructor ->
          Term.eta_record e.Session.core
            (Term.constructor_info e.core constructor).Term.datatype)
        constructors
      && List.for_all
           (fun (argument : Session.arg_pattern) ->
             is_record_pattern e argument.pattern)
           arguments
  | _ -> false

(* Whether an argument in a clause head only binds variables. As a let does,
   it may take a record apart. *)
let rec binds_variable e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Underscore -> true
  | Parse.Ident -> (
      atom.first = atom.last
      &&
      match Scope.find e.Session.scope (Session.text e atom.first) with
      | Some { entity = Session.Constructors _ | Session.Synonym _; _ } -> false
      | _ -> true)
  (* A label selects a hidden argument. Only its value binds a variable.
     The ordinary clause checker validates the label and visibility. *)
  | Parse.Braces inner | Parse.Double_braces inner -> (
      match inner.form with
      | Parse.Named (_, ({ form = Parse.Ident | Parse.Underscore; _ } as value))
        ->
          binds_variable e ctx value
      | _ -> binds_variable e ctx inner)
  | Parse.Paren inner -> (
      match Patterns.pattern_of e ctx inner with
      | pattern -> is_record_pattern e pattern
      | exception Session.Error _ -> false)
  | _ -> false

(* Whether the head of a clause is only a name. *)
let is_name (head : Parse.expr) =
  match head.form with
  | Parse.Ident | Parse.Underscore -> head.first = head.last
  | _ -> false

(* Both [(f x) y] and [(x ⊕ y) z] group part of the clause head.
   Match the declared name before checking the enclosed binders. *)
let applies_in_parentheses e ctx name (head : Parse.expr) =
  let declared = Session.text e name in
  let is_declared (atom : Parse.expr) =
    atom.first = atom.last && String.equal (Session.text e atom.first) declared
  in
  match head.form with
  | Parse.Ident -> is_declared head
  | Parse.Raw_app (({ form = Parse.Ident; _ } as fn) :: arguments)
    when is_declared fn ->
      List.for_all (binds_variable e ctx) arguments
  | Parse.Raw_app [ left; ({ form = Parse.Ident; _ } as operator); right ]
    when operator.first = operator.last -> (
      match Mixfix.notation declared Mixfix.default_fixity with
      | Some { leading = true; trailing = true; parts = [| part |]; _ } ->
          String.equal (Session.text e operator.first) part
          && binds_variable e ctx left && binds_variable e ctx right
      | _ -> false)
  | _ -> false

(* Whether the head of a clause applies [name] to binders only. *)
let applies_to_variables e ctx name (head : Parse.expr) =
  match head.form with
  | Parse.Raw_app ({ form = Parse.Paren head; _ } :: arguments) ->
      applies_in_parentheses e ctx name head
      && List.for_all (binds_variable e ctx) arguments
  | Parse.Raw_app atoms -> List.for_all (binds_variable e ctx) atoms
  | _ -> is_name head

(* Before its last field a record may only open a module, name one, and give
   a simple definition: one clause that splits nothing, with a body and
   without local definitions. Upstream binds these by let in the type of
   the constructor, and a let takes nothing else. *)
let rec before_field e ctx (list : Parse.declaration list) =
  match list with
  | [] -> ()
  | {
      decl =
        Parse.Open _ | Parse.Module_alias _ | Parse.Fixity _ | Parse.Syntax _;
      _;
    }
    :: rest ->
      before_field e ctx rest
  | { decl = Parse.Block ((Parse.Private | Parse.Instance_block), inner); _ }
    :: rest ->
      before_field e ctx inner;
      before_field e ctx rest
  | { decl = Parse.Signature { names = [ name ]; _ }; _ }
    :: { decl = Parse.Clause clause; _ }
    :: rest
    when is_simple clause && applies_to_variables e ctx name clause.lhs ->
      before_field e ctx rest
  | { decl = Parse.Clause clause; _ } :: rest
    when is_simple clause && is_name clause.lhs ->
      before_field e ctx rest
  | declaration :: _ ->
      Session.fail e declaration.token
        "this declaration cannot stand before the last field of a record"
