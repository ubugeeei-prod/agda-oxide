type solution = { token : int; replacement : string }

type t = {
  checked : Check.t;
  solutions : solution list;
  remaining_search : int;
}

exception Search_limit

let fresh names =
  let rec choose suffix =
    let name = "x" ^ string_of_int (List.length names) ^ suffix in
    if List.mem name names then choose (suffix ^ "'") else name
  in
  choose ""

let spend remaining =
  if !remaining = 0 then raise Search_limit else decr remaining

(* Function introduction and assumption. [names] lists the variables in scope,
   innermost first; an empty name is not accessible. *)
let rec synthesize remaining goal =
  spend remaining;
  let names = Elab.goal_names goal in
  let rec assumption index seen = function
    | [] -> None
    | name :: rest ->
        spend remaining;
        if
          name <> ""
          && (not (List.mem name seen))
          && Elab.goal_accepts goal index
        then Some (Term.Var index)
        else
          assumption (index + 1) (if name = "" then seen else name :: seen) rest
  in
  match assumption 0 [] names with
  | Some term -> Some term
  | None -> (
      match Elab.goal_visibility goal with
      | None -> None
      | Some visibility ->
          let name = fresh names in
          Option.map
            (fun body ->
              Term.Lam
                ( {
                    name;
                    visibility;
                    irrelevant = false;
                    erased = false;
                    flat = false;
                    tactic = None;
                    transport_levels = Term.Unknown_levels;
                  },
                  body ))
            (synthesize remaining (Elab.goal_enter goal name)))

let solution_byte_limit = 1024 * 1024

(* Print a solution in source syntax. [names] lists the goal's variables,
   innermost first. *)
let render names term =
  let build = Build.create ~initial_capacity:128 ~limit:solution_byte_limit in
  let append text =
    if String.length text > solution_byte_limit - Build.length build then
      raise Search_limit;
    Build.append build text
  in
  let rec print names = function
    | Term.Var index -> (
        match List.nth_opt names index with
        | Some name when name <> "" -> append name
        | _ -> raise Search_limit)
    | Term.Lam (binder, body) ->
        append "λ ";
        if binder.visibility = Term.Implicit then append "{";
        append binder.name;
        if binder.visibility = Term.Implicit then append "}";
        append " → ";
        print (binder.name :: names) body
    | _ -> raise Search_limit
  in
  print names term;
  Build.contents build

let search ?(max_search = 4096) ?(max_goals = 64) check =
  if max_search < 0 || max_goals < 0 then
    invalid_arg "Prove.run: negative limit";
  let remaining = ref max_search in
  let pending = ref [] in
  let goals = ref 0 in
  let solve goal (expression : Parse.expr) =
    if !goals = max_goals then raise Search_limit;
    incr goals;
    match synthesize remaining goal with
    | None -> None
    | Some term ->
        pending := (expression.first, Elab.goal_names goal, term) :: !pending;
        Some term
  in
  try
    match check solve with
    | Error diagnostic -> Error diagnostic
    | Ok checked ->
        let solutions =
          List.rev_map
            (fun (token, names, term) ->
              { token; replacement = render names term })
            !pending
        in
        Ok { checked; solutions; remaining_search = !remaining }
  with Search_limit ->
    Error (Check.resource_diagnostic "proof search or output budget exhausted")

let run ?max_bytes ?max_steps ?max_search ?max_goals ?path ?load source =
  search ?max_search ?max_goals (fun solve ->
      Check.run ?max_bytes ?max_steps ~solve ?path ?load source)

let from_syntax ?library ?max_steps ?max_search ?max_goals ?interact ?path ?load
    syntax =
  search ?max_search ?max_goals (fun solve ->
      Check.from_syntax ?library ?max_steps ~solve ?interact ?path ?load syntax)
