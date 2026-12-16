type goal = { token : int; start : int; length : int }

let goals tokens =
  let rec collect index found =
    if index < 0 then found
    else
      collect (index - 1)
        (match Lex.kind tokens index with
        | Lex.Hole ->
            let token = Lex.token tokens index in
            { token = index; start = token.#start; length = token.#length }
            :: found
        | _ -> found)
  in
  collect (Lex.count tokens - 1) []

let goal_at tokens ~offset =
  List.find_opt
    (fun goal -> goal.start <= offset && offset <= goal.start + goal.length)
    (goals tokens)

type fill = { replacement : string; expression : string; cost : int }
type rejection = { candidate : string; reason : string }

type t = {
  goal : goal;
  fills : fill list;
  proposed : int;
  rejected : rejection list;
  search_steps : int;
  exhausted : bool;
}

type checker =
  solve:(Elab.goal -> Parse.expr -> Term.term option) ->
  Source.t ->
  (Check.t, Check.diagnostic) result

let checker ?library ?max_steps ?path ?load () ~solve source =
  Check.run ?library ?max_steps ~solve ?path ?load source

let opaque_goal (goal : Elab.goal) =
  let core = goal.Session.goal_core and ctx = goal.goal_ctx in
  let type_ =
    Context.close ctx (Eval.quote core ctx.Context.level goal.goal_type)
  in
  let id =
    Term.add_global core ~name:"?" ~type_ ~type_value:(Eval.eval core [] type_)
      Term.Axiom
  in
  let rec apply term slot =
    if slot = ctx.level then term
    else apply (Term.App (term, Term.Var (ctx.level - 1 - slot))) (slot + 1)
  in
  apply (Term.Def id) 0

let trivia = function
  | Lex.Whitespace | Lex.Newline | Lex.Bom | Lex.Line_comment
  | Lex.Block_comment ->
      true
  | _ -> false

(* A goal that is a whole right-hand side, or the whole of a parenthesized
   expression, takes any expression without parentheses. *)
let standalone tokens goal =
  let rec significant index step =
    if index < 0 || index >= Lex.count tokens then None
    else if trivia (Lex.kind tokens index) then significant (index + step) step
    else Some index
  in
  let line index = Lex.line tokens index in
  let before = significant (goal.token - 1) (-1)
  and after = significant (goal.token + 1) 1 in
  let ends =
    match after with
    | None -> true
    | Some next -> (
        line next > line goal.token
        || Lex.matches tokens next "where"
        ||
        match Lex.kind tokens next with
        | Lex.Semicolon | Lex.Right_brace | Lex.End -> true
        | _ -> false)
  in
  match before with
  | Some previous -> (
      match Lex.kind tokens previous with
      | Lex.Equals -> ends
      | Lex.Left_paren -> (
          match after with
          | Some next -> Lex.kind tokens next = Lex.Right_paren
          | None -> false)
      | _ -> false)
  | None -> false

(* The name a goal's clause defines: the first token of the nearest line
   at or before the goal that starts at the first column with a name. *)
let enclosing_definition tokens goal =
  let rec back index =
    if index < 0 then None
    else if
      Lex.column tokens index = 1
      && Lex.kind tokens index = Lex.Name
      && not (Lex.matches tokens index "open")
    then Some (Lex.text tokens index)
    else back (index - 1)
  in
  back goal.token

exception Collected of Synth.outcome

let unreached goal =
  {
    (Check.resource_diagnostic "the checker did not reach the goal") with
    Check.kind = Check.Typing;
    start = goal.start;
    length = goal.length;
  }

let run ?limits ?(max_rechecks = 8) ?interrupt ?path ~check source ~offset =
  if max_rechecks < 0 then invalid_arg "Fill.run: negative recheck limit";
  match Check.scan ?path source with
  | Error diagnostic -> Error diagnostic
  | Ok tokens -> (
      match goal_at tokens ~offset with
      | None ->
          Error
            {
              (Check.resource_diagnostic "no goal at this position") with
              Check.kind = Check.Typing;
              start = offset;
              length = 0;
            }
      | Some goal -> (
          let solve found (expression : Parse.expr) =
            if expression.first = goal.token then
              let recursive =
                Option.to_list (enclosing_definition tokens goal)
              in
              raise
                (Collected (Synth.search ?limits ?interrupt ~recursive found))
            else Some (opaque_goal found)
          in
          match check ~solve source with
          | exception Collected outcome ->
              let alone = standalone tokens goal in
              let verify (fills, rejected, checked)
                  (candidate : Synth.candidate) =
                if checked = max_rechecks then (fills, rejected, checked)
                else
                  let replacement =
                    if alone || Synth_expr.atomic candidate.expr then
                      candidate.text
                    else "(" ^ candidate.text ^ ")"
                  in
                  match
                    Source.replace source ~start:goal.start ~removed:goal.length
                      ~inserted:replacement
                  with
                  | Error _ ->
                      ( fills,
                        { candidate = candidate.text; reason = "invalid edit" }
                        :: rejected,
                        checked + 1 )
                  | Ok edited -> (
                      match
                        check
                          ~solve:(fun found _ -> Some (opaque_goal found))
                          edited
                      with
                      | Ok _ ->
                          ( {
                              replacement;
                              expression = candidate.text;
                              cost = candidate.cost;
                            }
                            :: fills,
                            rejected,
                            checked + 1 )
                      | Error diagnostic ->
                          ( fills,
                            {
                              candidate = candidate.text;
                              reason = diagnostic.Check.message;
                            }
                            :: rejected,
                            checked + 1 ))
              in
              let fills, rejected, checked =
                List.fold_left verify ([], [], 0) outcome.candidates
              in
              let proposed = List.length outcome.candidates in
              Ok
                {
                  goal;
                  fills = List.rev fills;
                  proposed;
                  rejected = List.rev rejected;
                  search_steps = outcome.steps;
                  exhausted = outcome.exhausted || checked < proposed;
                }
          | Error diagnostic -> Error diagnostic
          | Ok _ -> Error (unreached goal)))
