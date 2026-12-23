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

(* Whether an argument in a clause head only binds a variable. *)
let rec binds_variable e (atom : Parse.expr) =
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
          binds_variable e value
      | _ -> binds_variable e inner)
  | _ -> false

(* Whether the head of a clause is only a name. *)
let is_name (head : Parse.expr) =
  match head.form with
  | Parse.Ident | Parse.Underscore -> head.first = head.last
  | _ -> false

(* Both [(f x) y] and [(x ⊕ y) z] group part of the clause head.
   Match the declared name before checking the enclosed binders. *)
let applies_in_parentheses e name (head : Parse.expr) =
  let declared = Session.text e name in
  let is_declared (atom : Parse.expr) =
    atom.first = atom.last && String.equal (Session.text e atom.first) declared
  in
  match head.form with
  | Parse.Ident -> is_declared head
  | Parse.Raw_app (({ form = Parse.Ident; _ } as fn) :: arguments)
    when is_declared fn ->
      List.for_all (binds_variable e) arguments
  | Parse.Raw_app [ left; ({ form = Parse.Ident; _ } as operator); right ]
    when operator.first = operator.last -> (
      match Mixfix.notation declared Mixfix.default_fixity with
      | Some { leading = true; trailing = true; parts = [| part |]; _ } ->
          String.equal (Session.text e operator.first) part
          && binds_variable e left && binds_variable e right
      | _ -> false)
  | _ -> false

(* Whether the head of a clause applies [name] to variables only. *)
let applies_to_variables e name (head : Parse.expr) =
  match head.form with
  | Parse.Raw_app ({ form = Parse.Paren head; _ } :: arguments) ->
      applies_in_parentheses e name head
      && List.for_all (binds_variable e) arguments
  | Parse.Raw_app atoms -> List.for_all (binds_variable e) atoms
  | _ -> is_name head

(* Before its last field a record may only open a module, name one, and give
   a simple definition: one clause that matches nothing, with a body and
   without local definitions. Upstream binds these by let in the type of
   the constructor, and a let takes nothing else. *)
let rec before_field e (list : Parse.declaration list) =
  match list with
  | [] -> ()
  | {
      decl =
        Parse.Open _ | Parse.Module_alias _ | Parse.Fixity _ | Parse.Syntax _;
      _;
    }
    :: rest ->
      before_field e rest
  | { decl = Parse.Block ((Parse.Private | Parse.Instance_block), inner); _ }
    :: rest ->
      before_field e inner;
      before_field e rest
  | { decl = Parse.Signature { names = [ name ]; _ }; _ }
    :: { decl = Parse.Clause clause; _ }
    :: rest
    when is_simple clause && applies_to_variables e name clause.lhs ->
      before_field e rest
  | { decl = Parse.Clause clause; _ } :: rest
    when is_simple clause && is_name clause.lhs ->
      before_field e rest
  | declaration :: _ ->
      Session.fail e declaration.token
        "this declaration cannot stand before the last field of a record"
