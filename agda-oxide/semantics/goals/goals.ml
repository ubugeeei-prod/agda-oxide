type entry = {
  name : string;
  type_ : string;
  value : string option;
  hidden : bool;
}

type goal = {
  number : int;
  start : int;
  length : int;
  contents : string option;
  reached : bool;
  type_ : string;
  context : entry list;
  intro : (string, string) result;
}

type probed = { probe_type : string; normal_form : string }

type t = {
  goals : goal list;
  failure : Check.diagnostic option;
  probe : probed option;
}

(* The interaction points in source order: concrete token index, start and
   length. *)
let hole_tokens syntax =
  let tokens = Parse.tokens syntax in
  let holes = ref [] in
  for index = Lex.count tokens - 1 downto 0 do
    if Lex.kind tokens index = Lex.Hole then
      let token = Lex.token tokens index in
      holes := (index, token.#start, token.#length) :: !holes
  done;
  !holes

let holes syntax =
  List.map (fun (_, start, length) -> (start, length)) (hole_tokens syntax)

(* [{! e !}] holds [e]; [?] holds nothing. *)
let contents source ~start ~length =
  match Source.slice source ~start ~length with
  | Some text
    when length >= 4
         && String.starts_with ~prefix:"{!" text
         && String.ends_with ~suffix:"!}" text -> (
      match String.trim (String.sub text 2 (length - 4)) with
      | "" -> None
      | inner -> Some inner)
  | Some _ | None -> None

let printing_failure = function
  | Term.Resource_exhausted _ | Term.Internal _ | Invalid_argument _ | Not_found
  | Failure _ | Stack_overflow ->
      true
  | _ -> false

(* A name for a new variable that no variable of the context has. *)
let fresh names base =
  let base = if base = "" || base = "_" then "x" else base in
  let rec choose suffix =
    let candidate = base ^ Print.subscript suffix in
    if List.mem candidate names then choose (suffix + 1) else candidate
  in
  if List.mem base names then choose 1 else base

(* The explicit fields of a constructor: its type's explicit binders after
   the datatype's parameters. *)
let explicit_fields (constructor : Term.term) ~parameters ~fields =
  let rec count skip fields acc = function
    | Term.Pi (_, _, codomain) when skip > 0 ->
        count (skip - 1) fields acc codomain
    | Term.Pi (binder, _, codomain) when fields > 0 ->
        count 0 (fields - 1)
          (if binder.Term.visibility = Term.Explicit then acc + 1 else acc)
          codomain
    | _ -> acc
  in
  count parameters fields 0 constructor

let no_intro = Error "No introduction forms found."

(* Agda's [introTactic] for an empty goal of this type. *)
let intro core names type_ =
  let short id = Term.short_name (Term.global core id).Term.name in
  match Eval.force core type_ with
  | Term.VPi (binder, _, _) -> (
      let name = fresh names binder.Term.name in
      match binder.visibility with
      | Term.Explicit -> Ok ("λ " ^ name ^ " → ?")
      | Term.Implicit -> Ok ("λ {" ^ name ^ "} → ?")
      | Term.Instance -> Ok ("λ ⦃ " ^ name ^ " ⦄ → ?"))
  | Term.VDef (id, _) -> (
      match (Term.global core id).Term.definition with
      | Term.Datatype { Term.record = true; projections; _ } ->
          let field index id =
            (if index = 0 then "" else " ; ") ^ short id ^ " = ?"
          in
          Ok
            ("record { "
            ^ String.concat "" (Array.to_list (Array.mapi field projections))
            ^ " }")
      | Term.Datatype { Term.constructors = [| constructor |]; parameters; _ }
        -> (
          let global = Term.global core constructor in
          match global.Term.definition with
          | Term.Constructor { Term.fields; _ } ->
              let arity = explicit_fields global.type_ ~parameters ~fields in
              Ok
                (String.concat " "
                   (short constructor :: List.init arity (fun _ -> "?")))
          | _ -> no_intro)
      | Term.Datatype { Term.constructors; _ }
        when Array.length constructors > 1 ->
          Error
            ("Don't know which constructor to introduce of "
            ^ String.concat " " (Array.to_list (Array.map short constructors)))
      | _ -> no_intro)
  | _ -> no_intro

(* Print one goal's type and context. Values are read back at the goal's
   level, so every entry is printed with the names of the whole context. *)
let print_goal ~print (recorded : Elab.goal) =
  let core = recorded.Session.goal_core in
  let ctx = recorded.goal_ctx in
  let level = ctx.Context.level in
  let names =
    List.map (fun name -> if name = "" then "_" else name) ctx.names
  in
  let show value =
    match Eval.quote core level value with
    | term -> print names term
    | exception error when printing_failure error -> "…"
  in
  let rec entries index names types env bound acc =
    match (names, types, env, bound) with
    | name :: names, type_ :: types, operand :: env, accessible :: bound ->
        let slot = level - 1 - index in
        let value =
          match Eval.force_operand core operand with
          | Term.VRigid (rigid, []) when rigid = slot -> None
          | value -> Some (show value)
          | exception error when printing_failure error -> None
        in
        let entry =
          {
            name = (if name = "" then "_" else name);
            type_ = show type_;
            value;
            hidden =
              name = "" || name.[0] = '.' || ((not accessible) && value = None);
          }
        in
        entries (index + 1) names types env bound (entry :: acc)
    | _ -> acc
  in
  let intro =
    match intro core ctx.names recorded.goal_type with
    | result -> result
    | exception error when printing_failure error -> no_intro
  in
  ( show recorded.goal_type,
    entries 0 ctx.names ctx.types ctx.env ctx.bound [],
    intro )

(* The concrete token that starts at a byte offset. *)
let token_at syntax offset =
  let tokens = Parse.tokens syntax in
  let rec find index =
    if index >= Lex.count tokens then -1
    else if (Lex.token tokens index).#start = offset then index
    else find (index + 1)
  in
  find 0

let collect ?(max_goals = 1024) ?(max_output = 4 * 1024 * 1024) ?probe
    ~(check @ local) syntax =
  let holes = hole_tokens syntax in
  let numbers = Hashtbl.create 16 in
  List.iteri
    (fun number (token, _, _) -> Hashtbl.replace numbers token number)
    holes;
  (* The last elaboration of a goal is the one the check kept. *)
  let recorded = Hashtbl.create 16 in
  let metas = Hashtbl.create 16 in
  let probed = ref None in
  let interaction =
    {
      Elab.goal =
        (fun goal (expr : Parse.expr) meta ->
          match Hashtbl.find_opt numbers expr.first with
          | Some number ->
              Hashtbl.replace recorded number goal;
              Hashtbl.replace metas meta number
          | None -> ());
      probe_token =
        (match probe with Some offset -> token_at syntax offset | None -> -1);
      probe = (fun goal term -> probed := Some (goal, term));
    }
  in
  let failure =
    match check interaction with
    | Ok _ -> None
    | Error diagnostic -> Some diagnostic
  in
  let remaining = ref max_output in
  let meta_name meta =
    Option.map
      (fun number -> "?" ^ string_of_int number)
      (Hashtbl.find_opt metas meta)
  in
  (* Print with the checker's state after the check, within a step
     allowance of its own, and restore its counters. *)
  let printing (recorded : Elab.goal) body =
    let core = recorded.goal_core in
    let print names term =
      if !remaining <= 0 then "…"
      else
        let text = Print.print ~meta_name core names term in
        remaining := !remaining - String.length text;
        text
    in
    let fuel = core.Term.fuel and depth = core.depth in
    core.fuel <- 1_000_000;
    Fun.protect
      ~finally:(fun () ->
        core.fuel <- fuel;
        core.depth <- depth)
      (fun () -> body print)
  in
  let source = Lex.source (Parse.tokens syntax) in
  let goal number (_, start, length) =
    let base =
      {
        number;
        start;
        length;
        contents = contents source ~start ~length;
        reached = false;
        type_ = "?";
        context = [];
        intro = no_intro;
      }
    in
    match Hashtbl.find_opt recorded number with
    | None -> base
    | Some recorded ->
        let type_, context, intro =
          printing recorded (fun print -> print_goal ~print recorded)
        in
        { base with reached = true; type_; context; intro }
  in
  let goals =
    List.filteri (fun number _ -> number < max_goals) holes |> List.mapi goal
  in
  let probe =
    Option.map
      (fun ((recorded : Elab.goal), term) ->
        printing recorded (fun print ->
            let core = recorded.goal_core and ctx = recorded.goal_ctx in
            let names =
              List.map (fun name -> if name = "" then "_" else name) ctx.names
            in
            let show value =
              match Eval.quote core ctx.Context.level value with
              | term -> print names term
              | exception error when printing_failure error -> "…"
            in
            {
              probe_type = show recorded.goal_type;
              normal_form =
                (match Context.eval core ctx term with
                | value -> show value
                | exception error when printing_failure error -> "…");
            }))
      !probed
  in
  { goals; failure; probe }

let goal_at result ~offset =
  List.find_opt
    (fun goal -> goal.start <= offset && offset <= goal.start + goal.length)
    result.goals
