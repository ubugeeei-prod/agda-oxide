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

(* Before its last field a record may only open a module, name one, and give
   a simple definition: one clause that matches nothing, with a body and
   without local definitions. Upstream binds these by let in the type of
   the constructor, and a let takes nothing else. *)
let rec before_field e (list : Parse.declaration list) =
  let simple (clause : Parse.clause) =
    clause.withs = [] && clause.rewrites = [] && clause.using_ = []
    && clause.with_patterns = [] && clause.where_ = None && clause.rhs <> None
  in
  let rec variable (atom : Parse.expr) =
    match atom.form with
    | Parse.Underscore -> true
    | Parse.Ident -> (
        atom.first = atom.last
        &&
        match Scope.find e.Session.scope (Session.text e atom.first) with
        | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
            false
        | _ -> true)
    (* A label selects a hidden argument. Only its value binds a variable.
       The ordinary clause checker validates the label and visibility. *)
    | Parse.Braces inner | Parse.Double_braces inner -> (
        match inner.form with
        | Parse.Named
            (_, ({ form = Parse.Ident | Parse.Underscore; _ } as value)) ->
            variable value
        | _ -> variable inner)
    | _ -> false
  in
  let defines (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Ident -> clause.lhs.first = clause.lhs.last
    | _ -> false
  in
  let applies name (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Raw_app
        ({ form = Parse.Paren ({ form = Parse.Ident; _ } as head); _ } :: args)
      ->
        head.first = head.last
        && String.equal (Session.text e head.first) (Session.text e name)
        && List.for_all variable args
    | Parse.Raw_app atoms -> List.for_all variable atoms
    | _ -> defines clause
  in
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
    when simple clause && applies name clause ->
      before_field e rest
  | { decl = Parse.Clause clause; _ } :: rest
    when simple clause && defines clause ->
      before_field e rest
  | declaration :: _ ->
      Session.fail e declaration.token
        "this declaration cannot stand before the last field of a record"
