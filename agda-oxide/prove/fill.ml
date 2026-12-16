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

type scope = Document | Declaration of Check.diagnostic

type fill = {
  replacement : string;
  expression : string;
  cost : int;
  scope : scope;
}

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

(* The names written in a goal [{! … !}], as Agda's auto reads them: words
   other than its options [-c], [-l], [-m], [-u], [-t TIME] and [-s N]. *)
let hints tokens goal =
  let text = Lex.text tokens goal.token in
  let length = String.length text in
  if length >= 4 && String.starts_with ~prefix:"{!" text then
    let inner =
      String.map
        (function '\n' | '\t' | '\r' -> ' ' | c -> c)
        (String.sub text 2 (length - 4))
    in
    let rec names = function
      | ("-t" | "-s") :: _ :: rest -> names rest
      | word :: rest when word.[0] = '-' -> names rest
      | word :: rest -> word :: names rest
      | [] -> []
    in
    names
      (List.filter (fun word -> word <> "") (String.split_on_char ' ' inner))
  else []

exception Collected of Synth.outcome

let unreached goal =
  {
    (Check.resource_diagnostic "the checker did not reach the goal") with
    Check.kind = Check.Typing;
    start = goal.start;
    length = goal.length;
  }

let opaque_goals ~check source =
  check ~solve:(fun found _ -> Some (opaque_goal found)) source

(* Whether an edited document that fails can still hold a fill checked in
   its own declaration: the edit moves later bytes by [delta]; the first
   error is a semantic one after the cut, the same as the document without
   the fill reports, and the prefix that ends at the cut checks whole. *)
let declaration_scoped ~check ~original ~cut ~delta edited
    (diagnostic : Check.diagnostic) =
  match (cut, diagnostic.kind, diagnostic.file) with
  | Some cut, (Check.Typing | Check.Syntax | Check.Lexical), None
    when diagnostic.start >= cut + delta -> (
      match Lazy.force original with
      | Ok _ -> false
      | Error (before : Check.diagnostic) -> (
          before.file = None
          && before.start + delta = diagnostic.start
          && String.equal before.message diagnostic.message
          &&
          match Source.slice edited ~start:0 ~length:(cut + delta) with
          | Some prefix ->
              Result.is_ok (opaque_goals ~check (Source.of_string prefix))
          | None -> false))
  | _ -> false

(* Check each proposal (its text, whether it is an atom, and its cost) in
   the goal's place, at most [max_rechecks] of them, in order. A proposal is
   a fill when the edited document checks, or when only declarations after
   the goal's fail as they did before (see [declaration_scoped]). *)
let verify ~check ~max_rechecks source tokens goal proposals =
  let alone = standalone tokens goal in
  let cut =
    match Declaration_cut.cut tokens ~token:goal.token with
    | Some cut when cut > goal.start -> Some cut
    | _ -> None
  in
  let original = lazy (opaque_goals ~check source) in
  let step (fills, rejected, checked) (text, atom, cost) =
    if checked = max_rechecks then (fills, rejected, checked)
    else
      let replacement = if alone || atom then text else "(" ^ text ^ ")" in
      let reject reason =
        (fills, { candidate = text; reason } :: rejected, checked + 1)
      in
      let fill scope =
        ( { replacement; expression = text; cost; scope } :: fills,
          rejected,
          checked + 1 )
      in
      match
        Source.replace source ~start:goal.start ~removed:goal.length
          ~inserted:replacement
      with
      | Error _ -> reject "invalid edit"
      | Ok edited -> (
          match opaque_goals ~check edited with
          | Ok _ -> fill Document
          | Error diagnostic ->
              let delta = String.length replacement - goal.length in
              if
                declaration_scoped ~check ~original ~cut ~delta edited
                  diagnostic
              then fill (Declaration diagnostic)
              else reject diagnostic.Check.message)
  in
  let fills, rejected, checked = List.fold_left step ([], [], 0) proposals in
  (List.rev fills, List.rev rejected, checked)

let with_goal ?path source ~offset run =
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
      | Some goal -> run tokens goal)

let run ?limits ?(max_rechecks = 8) ?interrupt ?path ~check source ~offset =
  if max_rechecks < 0 then invalid_arg "Fill.run: negative recheck limit";
  with_goal ?path source ~offset @@ fun tokens goal ->
  let solve found (expression : Parse.expr) =
    if expression.first = goal.token then
      let clause = Recursion.around tokens ~token:goal.token in
      raise
        (Collected
           (Synth.search ?limits ?interrupt
              ~recursive:(Option.to_list clause.defined)
              ~smaller:clause.smaller ~hints:(hints tokens goal) found))
    else Some (opaque_goal found)
  in
  match check ~solve source with
  | exception Collected outcome ->
      let proposals =
        List.map
          (fun (candidate : Synth.candidate) ->
            (candidate.text, Synth_expr.atomic candidate.expr, candidate.cost))
          outcome.candidates
      in
      let fills, rejected, checked =
        verify ~check ~max_rechecks source tokens goal proposals
      in
      let proposed = List.length proposals in
      Ok
        {
          goal;
          fills;
          proposed;
          rejected;
          search_steps = outcome.steps;
          exhausted = outcome.exhausted || checked < proposed;
        }
  | Error diagnostic -> Error diagnostic
  | Ok _ -> Error (unreached goal)

(* A text needs no parentheses when it is one word or already enclosed. *)
let atom text =
  (not (String.contains text ' '))
  || String.length text >= 2
     && text.[0] = '('
     && text.[String.length text - 1] = ')'

let check_texts ?(max_rechecks = 8) ?path ~check source ~offset texts =
  if max_rechecks < 0 then
    invalid_arg "Fill.check_texts: negative recheck limit";
  with_goal ?path source ~offset @@ fun tokens goal ->
  let proposals = List.map (fun text -> (text, atom text, 0)) texts in
  let fills, rejected, checked =
    verify ~check ~max_rechecks source tokens goal proposals
  in
  Ok
    {
      goal;
      fills;
      proposed = List.length proposals;
      rejected;
      search_steps = 0;
      exhausted = checked < List.length proposals;
    }
