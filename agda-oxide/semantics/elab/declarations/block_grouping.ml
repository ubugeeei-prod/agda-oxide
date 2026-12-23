(* An [interleaved mutual] block writes the constructors of a datatype and
   the clauses of a function in several places. Group each body at its first
   occurrence, without moving signatures. *)

type datatype = {
  name : int;
  parameters : Parse.binding list;
  mutable constructors : Parse.declaration list option;
      (** in reverse order, once a part of the body has been seen *)
}

(* Declarations in reverse order. Clauses join the group of their function
   after it has been placed. *)
type group = Parse.declaration list ref

type block = {
  e : Session.state;
  mutable order : group list;  (** in reverse order *)
  mutable functions : group Session.Names.t;
  mutable datatypes : datatype Session.Names.t;
  mutable with_parent : int option;
      (** the function of the preceding clause, if it has with-expressions *)
}

let place block group = block.order <- group :: block.order
let place_single block entry = place block (ref [ entry ])

let declare_new { e; _ } table name value =
  let spelling = Session.text e name in
  if Session.Names.mem spelling table then
    Session.fail e name ("duplicate signature for " ^ spelling);
  Session.Names.add spelling value table

let missing_signature e name =
  Session.fail e name ("missing type signature for " ^ Session.text e name)

let add_constructors block entry name members =
  match Session.Names.find_opt (Session.text block.e name) block.datatypes with
  | None -> missing_signature block.e name
  | Some data ->
      if Option.is_none data.constructors then place_single block entry;
      let earlier = Option.value data.constructors ~default:[] in
      data.constructors <- Some (List.rev_append members earlier)

(* The token of the datatype that a constructor's type returns. *)
let rec constructor_target e (type_ : Parse.expr) =
  Term.tick e.Session.core;
  match type_.form with
  | Parse.Arrow (_, body)
  | Parse.Pi (_, body)
  | Parse.Paren body
  | Parse.Erased_arrow (_, _, body) ->
      constructor_target e body
  | Parse.Ident -> type_.first
  | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _) -> first
  | _ -> Session.unsupported e type_.first "an anonymous constructor target"

(* [data _ where] adds each constructor to the datatype it returns. *)
let add_anonymous_constructor block (member : Parse.declaration) =
  let e = block.e in
  match member.decl with
  | Parse.Signature { type_; _ } -> (
      let result = constructor_target e type_ in
      match Session.Names.find_opt (Session.text e result) block.datatypes with
      | None ->
          Session.fail e result "no matching data signature for constructor"
      | Some { name; _ } ->
          let decl =
            Parse.Data
              {
                erasure = None;
                name;
                params = [];
                signature = None;
                constructors = Some [];
              }
          in
          add_constructors block { member with decl } name [ member ])
  | _ ->
      Session.unsupported e member.token "an anonymous constructor declaration"

(* An ellipsis inherits only an adjacent with-clause's group. *)
let add_clause block (entry : Parse.declaration) (clause : Parse.clause)
    ~with_parent =
  let e = block.e in
  let head =
    match (clause.lhs.form, with_parent) with
    | Parse.Ellipsis, Some head -> head
    | Parse.Ident, _ -> clause.lhs.first
    | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _), _ -> first
    | _ -> Session.unsupported e entry.token "an interleaved clause head"
  in
  if clause.withs <> [] || clause.with_patterns <> [] then
    block.with_parent <- Some head;
  match Session.Names.find_opt (Session.text e head) block.functions with
  | Some group ->
      if !group = [] then place block group;
      group := entry :: !group
  | None when clause.lhs.form = Parse.Ident -> place_single block entry
  | None -> missing_signature e head

let add block (entry : Parse.declaration) =
  let e = block.e in
  Term.tick e.core;
  let with_parent = block.with_parent in
  block.with_parent <- None;
  match entry.decl with
  | Parse.Signature { names; _ } ->
      List.iter
        (fun name ->
          block.functions <- declare_new block block.functions name (ref []))
        names;
      place_single block entry
  | Parse.Clause clause -> add_clause block entry clause ~with_parent
  | Parse.Data { name; constructors = Some members; _ }
    when Lex.kind e.tokens name = Lex.Underscore ->
      List.iter (add_anonymous_constructor block) members
  | Parse.Data { name; params = parameters; signature; constructors; _ } -> (
      if Option.is_some signature then
        block.datatypes <-
          declare_new block block.datatypes name
            { name; parameters; constructors = None };
      match constructors with
      | None -> place_single block entry
      | Some members -> add_constructors block entry name members)
  | Parse.Record _ -> place_single block entry
  | _ ->
      Session.unsupported e entry.token
        "a declaration in an interleaved mutual block"

(* A datatype's body takes the constructors from the whole block. *)
let complete { e; datatypes; _ } (entry : Parse.declaration) =
  match entry.decl with
  | Parse.Data ({ name; constructors = Some _; _ } as data) ->
      let { parameters; constructors; _ } =
        Session.Names.find (Session.text e name) datatypes
      in
      let without_type (parameter : Parse.binding) =
        {
          parameter with
          type_ = None;
          erasure = None;
          irrelevant = false;
          tactic = None;
        }
      in
      (* The signature names the binders even if a later block renames them. *)
      let params =
        if Option.is_some data.signature then parameters
        else List.map without_type parameters
      in
      let constructors = Option.map List.rev constructors in
      { entry with decl = Parse.Data { data with params; constructors } }
  | _ -> entry

let interleave e declarations =
  let block =
    {
      e;
      order = [];
      functions = Scope.no_names ();
      datatypes = Scope.no_names ();
      with_parent = None;
    }
  in
  List.iter (add block) declarations;
  List.fold_left
    (fun later group ->
      List.rev_append (List.map (complete block) !group) later)
    [] block.order
