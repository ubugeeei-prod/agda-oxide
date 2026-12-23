(* The definitions of an [abstract] or [opaque] block are sealed. *)
let check (e : Session.state) sealing (check : unit -> unit) =
  let outer = e.sealing in
  e.sealing <- sealing;
  Fun.protect
    ~finally:(fun () ->
      e.sealing <- outer;
      Session.conceal e)
    check

(* What applying a module made of an opaque definition unfolds as the
   original does. A definition the user wrote is not followed: a transparent
   alias of an opaque name unfolds nothing. *)
let rec opaque_original (e : Session.state) id =
  if Session.Ids.mem e.session.seals id then id
  else
    let member = Session.copied_from e.session id in
    if member < 0 then id else opaque_original e member

(* The names in an unfolding clause. As in Agda's [unambiguousConOrDef], a
   name that is not in scope, or that is not an unambiguous definition or
   constructor, only draws a warning. *)

let warn_transparent (e : Session.state) (name : Parse.expr) =
  Session.warn e name.first UnfoldTransparentName
    ("The name "
    ^ Parse.name_text e.tokens name
    ^ ", mentioned by an unfolding clause, does not belong to an opaque block. \
       This has no effect.")

let warn_wrong_name (e : Session.state) (name : Parse.expr) =
  Session.warn e name.first UnfoldingWrongName
    ("Name in unfolding clause should be unambiguous defined name: "
    ^ Parse.name_text e.tokens name)

let is_bound (e : Session.state) ctx (name : Parse.expr) =
  name.first = name.last && Context.lookup ctx (Session.text e name.first) >= 0

(* The blocks that a definition's own block unfolds, if it is opaque. *)
let blocks_of_definition (e : Session.state) id =
  match Session.Ids.find_opt e.session.seals (opaque_original e id) with
  | Some { owner = Session.Opaque_in block; _ } ->
      Some (Session.Ids.find e.session.unfoldings block)
  | _ -> None

let blocks_of_name (e : Session.state) ctx (name : Parse.expr) =
  if is_bound e ctx name then (
    warn_wrong_name e name;
    [])
  else
    match Session.find_entity e name with
    | Some (Session.Global { id; _ }) -> (
        match blocks_of_definition e id with
        | Some blocks -> blocks
        | None ->
            warn_transparent e name;
            [])
    | Some (Session.Constructors [ _ ] | Session.Sort_name _) ->
        warn_transparent e name;
        []
    | Some (Session.Constructors _ | Session.Synonym _) ->
        warn_wrong_name e name;
        []
    | Some _ ->
        Session.fail e name.first "only opaque definitions can be unfolded"
    | None ->
        Session.warn e name.first NotInScope
          ("Not in scope: " ^ Parse.name_text e.tokens name);
        []

(* A new opaque block unfolds itself, what its parent unfolds, and what the
   blocks of the names in its unfolding clauses unfold. *)
let open_opaque (e : Session.state) (ctx : Session.ctx) names =
  let unfoldings = e.session.unfoldings in
  let block = Session.Ids.length unfoldings in
  let inherited =
    match e.sealing with
    | Session.Sealing_opaque parent -> Session.Ids.find unfoldings parent
    | Session.Transparent | Session.Sealing_abstract -> []
  in
  let blocks =
    List.fold_left
      (fun blocks name -> List.rev_append (blocks_of_name e ctx name) blocks)
      (block :: inherited) names
  in
  Session.Ids.replace unfoldings block (List.sort_uniq Int.compare blocks);
  block

(* The names of the unfolding clauses that begin an opaque block, and the
   declarations after them. *)
let rec split_unfolding (declarations : Parse.declaration list) =
  match declarations with
  | { decl = Parse.Unfolding names; _ } :: rest ->
      let more, rest = split_unfolding rest in
      (names @ more, rest)
  | rest -> ([], rest)
