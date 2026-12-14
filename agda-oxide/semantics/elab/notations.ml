(* [syntax f a (λ x → b) = p₁ x p₂ a p₃ b] puts a notation in scope under the
   operator name [p₁_p₂_p₃_]. Each token of the notation that names an
   argument or a bound variable is a hole; every other token is a name part.
   The notation has the fixity of [f]. *)
let declare e token name arguments notation =
  let target_name = Session.text e name in
  let target, fixity =
    match Scope.find e.Session.scope target_name with
    | Some
        {
          entity = (Session.Global _ | Session.Constructors _) as entity;
          fixity;
          _;
        } ->
        (entity, fixity)
    | Some _ -> Session.fail e name "a notation needs a defined name"
    | None -> Session.fail e name ("not in scope: " ^ target_name)
  in
  (* A binder written [_] binds nothing that the notation can mention.
     Several arguments can each have one. *)
  let anonymous binder = String.equal (Session.text e binder) "_" in
  let holes =
    List.concat_map
      (fun (arg : Parse.syntax_argument) ->
        List.filter (fun binder -> not (anonymous binder)) arg.syntax_binders
        @ [ arg.syntax_body ])
      arguments
  in
  let names = List.map (Session.text e) holes in
  List.iteri
    (fun index hole ->
      if List.mem (Session.text e hole) (Context.take index names) then
        Session.fail e hole "this name is used for two holes")
    holes;
  let position = Hashtbl.create 8 in
  let binders =
    List.concat_map
      (fun (arg : Parse.syntax_argument) ->
        List.filter_map
          (fun binder ->
            if anonymous binder then None else Some (Session.text e binder))
          arg.syntax_binders)
      arguments
  in
  let previous_binder = ref false in
  let previous_part = ref false in
  let pieces =
    List.map
      (fun part ->
        let spelling = Session.text e part in
        if List.mem spelling names then (
          if Hashtbl.mem position spelling then
            Session.fail e part "this hole occurs twice in the notation";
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
      if not (Hashtbl.mem position (Session.text e hole)) then
        Session.fail e hole "the notation does not mention this hole")
    holes;
  let spelling = String.concat "" pieces in
  if Mixfix.notation spelling fixity = None then
    Session.fail e token
      "a notation needs a name part, and one between any two holes";
  let index hole = Hashtbl.find position (Session.text e hole) in
  (* An anonymous binder has no hole. The plan marks it with a negative
     index, so an importing module needs none of these tokens. *)
  let binder hole =
    if anonymous hole then Session.anonymous_binder else index hole
  in
  let plan =
    List.map
      (fun (arg : Parse.syntax_argument) ->
        ( arg.syntax_visibility,
          Option.map (Session.text e) arg.syntax_label,
          List.map binder arg.syntax_binders,
          index arg.syntax_body ))
      arguments
  in
  let entry =
    Scope.entry
      (Session.Notation { Session.target_name; Session.target; Session.plan })
      fixity
  in
  e.scope <- Scope.add e.scope spelling entry;
  if not e.private_ then e.exports <- Scope.add e.exports spelling entry
