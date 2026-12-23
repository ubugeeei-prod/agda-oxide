(* What a block of declarations changes for its duration: fixities, polarities,
   and the declarations that wait for a later one. *)

(* Like fixity, [syntax] can wait for its target in the same block. *)
let syntax e (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Syntax { name; arguments; notation } ->
      let target = Session.text e name in
      if Option.is_none (Scope.find e.Session.scope target) then
        e.delayed_syntax <-
          { Session.target; Session.declaration } :: e.delayed_syntax
      else Notations.declare e declaration.token name arguments notation
  | _ -> raise (Term.Internal "not a syntax declaration")

(* Queue this block's later syntax when the target signature appears. *)
let later_syntax e declarations =
  let is_syntax (declaration : Parse.declaration) =
    match declaration.decl with Parse.Syntax _ -> true | _ -> false
  in
  let is_known target = Option.is_some (Scope.find e.Session.scope target) in
  let collect (names, queued) (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Signature { names = tokens; _ } ->
        let add names token =
          Session.Spellings.add (Session.text e token) names
        in
        (List.fold_left add names tokens, queued)
    | Parse.Syntax { name; _ } ->
        let target = Session.text e name in
        if Session.Spellings.mem target names && not (is_known target) then
          (names, { Session.target; Session.declaration } :: queued)
        else (names, queued)
    | _ -> (names, queued)
  in
  if List.exists is_syntax declarations then
    let nothing = (Session.Spellings.of_list [], []) in
    List.rev (snd (List.fold_left collect nothing declarations))
  else []

(* A checkpoint retains the outer bindings to restore, queued syntax
   and the context including names hidden up to this boundary. *)
type t = {
  outer_fixities : Mixfix.fixity Session.Names.t;
  outer_polarities : Session.occurrence list Session.Names.t;
  outer_delayed : Session.delayed_syntax list;
  outer_postponed : Session.postponed_definition list option;
  queued : Session.delayed_syntax list;
  ctx : Session.ctx;
  hidden : string list;
}

let open_ (e : Session.state) ctx declarations ~keyword =
  let outer_fixities = e.fixities in
  e.fixities <- Session.declared_fixities e outer_fixities declarations;
  (* A keyword block shares the POLARITY pragmas of the block around it,
     which looked into it. *)
  let outer_polarities = e.polarity_pragmas in
  if not keyword then
    e.polarity_pragmas <- Declaration_warnings.polarities e declarations;
  let outer_delayed = e.delayed_syntax in
  let queued = later_syntax e declarations in
  e.delayed_syntax <- queued;
  let outer_postponed = e.postponed_definitions in
  e.postponed_definitions <- Some [];
  {
    outer_fixities;
    outer_polarities;
    outer_delayed;
    outer_postponed;
    queued;
    ctx;
    hidden = [];
  }

let close (e : Session.state) frame ~keyword =
  e.postponed_definitions <- frame.outer_postponed;
  e.fixities <- frame.outer_fixities;
  e.polarity_pragmas <- frame.outer_polarities;
  match e.delayed_syntax with
  (* A keyword block shares the names of the block around it. *)
  | { declaration = { decl = Parse.Syntax { name; _ }; _ }; _ } :: _
    when not keyword ->
      Session.fail e name ("not in scope: " ^ Session.text e name)
  | _ :: _ when not keyword ->
      raise (Term.Internal "delayed syntax declaration")
  | waiting -> e.delayed_syntax <- waiting @ frame.outer_delayed
