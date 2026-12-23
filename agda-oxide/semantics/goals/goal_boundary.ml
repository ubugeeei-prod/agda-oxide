(* The faces that a goal under a path lambda must agree with, as Agda's goal
   buffer prints them. They are the equations, waiting in the editor check,
   between the goal's metavariable applied with an interval variable at an
   endpoint and the value it must have there, such as [i = i0 ⊢ y]. *)

let conjunction, turnstile = (" ∧ ", " ⊢ ")

(* The name of an endpoint of the interval. *)
let endpoint core value =
  let endpoints = core.Term.faces.endpoints in
  match Eval.force core value with
  | Term.VDef (id, []) | Term.VCon (id, []) ->
      if id = endpoints.zero then Some "i0"
      else if id = endpoints.one then Some "i1"
      else None
  | _ -> None

(* The variables, named from the outermost by [names], that the arguments of
   the goal put at an endpoint. *)
let face core names spine =
  let argument = function
    | Term.EApp operand -> Some (Eval.force_operand core operand)
    | Term.EProj _ -> None
  in
  let arguments = List.rev (List.filter_map argument spine) in
  if List.compare_lengths arguments names <> 0 then []
  else
    let equation name value =
      Option.map (fun point -> name ^ " = " ^ point) (endpoint core value)
    in
    List.filter_map Fun.id (List.map2 equation names arguments)

(* The arguments of the goal [meta] and the value it must have there. *)
let constraint_on core ~level meta (equation : Term.postponed) =
  let arguments value =
    match Eval.force core value with
    | Term.VFlex (other, spine) when other = meta -> Some spine
    | _ -> None
  in
  if equation.level <> level then None
  else
    match (arguments equation.left, arguments equation.right) with
    | Some spine, None -> Some (spine, equation.right)
    | None, Some spine -> Some (spine, equation.left)
    | _ -> None

let print ~print ~waiting (recorded : Elab.goal) ~meta =
  let core = recorded.Session.goal_core and ctx = recorded.goal_ctx in
  let level = ctx.Context.level in
  let names = Goal_display.shown_names ctx in
  let outermost_first = List.rev names in
  let print_face (spine, value) =
    match face core outermost_first spine with
    | [] -> None
    | equations ->
        let face = String.concat conjunction equations ^ turnstile in
        let value = print names (Eval.quote core level value) in
        Some Goal_display.(concat [ plain face; value ])
  in
  let by_text (left : Goal_display.display) (right : Goal_display.display) =
    String.compare left.text right.text
  in
  (* The same face can wait more than once; Agda lists each once, the faces
     at [i0] before those at [i1]. *)
  List.filter_map (constraint_on core ~level meta) waiting
  |> List.filter_map print_face |> List.sort_uniq by_text
