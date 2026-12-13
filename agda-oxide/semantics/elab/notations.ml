open Context
open Session

(* [syntax f a (λ x → b) = p₁ x p₂ a p₃ b] puts a notation in scope under the
   operator name [p₁_p₂_p₃_]. Each token of the notation that names an
   argument or a bound variable is a hole; every other token is a name part.
   The notation has the fixity of [f]. *)
let declare e token name arguments notation =
  let target_name = text e name in
  let target, fixity =
    match Scope.find e.scope target_name with
    | Some { entity = (Global _ | Constructors _) as entity; fixity; _ } ->
        (entity, fixity)
    | Some _ -> fail e name "a notation needs a defined name"
    | None -> fail e name ("not in scope: " ^ target_name)
  in
  let holes =
    List.concat_map
      (fun (arg : Parse.syntax_argument) ->
        arg.syntax_binders @ [ arg.syntax_body ])
      arguments
  in
  let names = List.map (text e) holes in
  List.iteri
    (fun index hole ->
      if List.mem (text e hole) (take index names) then
        fail e hole "this name is used for two holes")
    holes;
  let position = Hashtbl.create 8 in
  let binders =
    List.concat_map
      (fun (arg : Parse.syntax_argument) ->
        List.map (text e) arg.syntax_binders)
      arguments
  in
  let previous_binder = ref false in
  let previous_part = ref false in
  let pieces =
    List.map
      (fun part ->
        let spelling = text e part in
        if List.mem spelling names then (
          if Hashtbl.mem position spelling then
            fail e part "this hole occurs twice in the notation";
          Hashtbl.add position spelling (Hashtbl.length position);
          previous_part := false;
          (* Adjacent binding holes each consume one atom. An expression
             hole still needs a part between it and the next hole. *)
          let binder = List.mem spelling binders in
          let piece = if binder && !previous_binder then " _" else "_" in
          previous_binder := binder;
          piece)
        else
          (* A source identifier cannot contain a space. Keep adjacent
             parts distinct from a single token with the same letters. *)
          let piece = if !previous_part then " " ^ spelling else spelling in
          previous_part := true;
          previous_binder := false;
          piece)
      notation
  in
  List.iter
    (fun hole ->
      if not (Hashtbl.mem position (text e hole)) then
        fail e hole "the notation does not mention this hole")
    holes;
  let spelling = String.concat "" pieces in
  if Mixfix.notation spelling fixity = None then
    fail e token "a notation needs a name part, and one between any two holes";
  let index hole = Hashtbl.find position (text e hole) in
  let plan =
    List.map
      (fun (arg : Parse.syntax_argument) ->
        ( arg.syntax_visibility,
          Option.map (text e) arg.syntax_label,
          List.map index arg.syntax_binders,
          index arg.syntax_body ))
      arguments
  in
  let entry = Scope.entry (Notation { target_name; target; plan }) fixity in
  e.scope <- Scope.add e.scope spelling entry;
  if not e.private_ then e.exports <- Scope.add e.exports spelling entry
