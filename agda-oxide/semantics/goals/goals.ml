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
}

type t = { goals : goal list; failure : Check.diagnostic option }
type interact = Elab.goal -> Parse.expr -> int -> unit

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
  (show recorded.goal_type, entries 0 ctx.names ctx.types ctx.env ctx.bound [])

let collect ?(max_goals = 1024) ?(max_output = 4 * 1024 * 1024) ~(check @ local)
    syntax =
  let holes = hole_tokens syntax in
  let numbers = Hashtbl.create 16 in
  List.iteri
    (fun number (token, _, _) -> Hashtbl.replace numbers token number)
    holes;
  (* The last elaboration of a goal is the one the check kept. *)
  let recorded = Hashtbl.create 16 in
  let metas = Hashtbl.create 16 in
  let record goal (expr : Parse.expr) meta =
    match Hashtbl.find_opt numbers expr.first with
    | Some number ->
        Hashtbl.replace recorded number goal;
        Hashtbl.replace metas meta number
    | None -> ()
  in
  let failure =
    match check record with Ok _ -> None | Error diagnostic -> Some diagnostic
  in
  let remaining = ref max_output in
  let meta_name meta =
    Option.map
      (fun number -> "?" ^ string_of_int number)
      (Hashtbl.find_opt metas meta)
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
      }
    in
    match Hashtbl.find_opt recorded number with
    | None -> base
    | Some (recorded : Elab.goal) ->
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
        let type_, context =
          Fun.protect
            ~finally:(fun () ->
              core.fuel <- fuel;
              core.depth <- depth)
            (fun () -> print_goal ~print recorded)
        in
        { base with reached = true; type_; context }
  in
  let goals =
    List.filteri (fun number _ -> number < max_goals) holes |> List.mapi goal
  in
  { goals; failure }

let goal_at result ~offset =
  List.find_opt
    (fun goal -> goal.start <= offset && offset <= goal.start + goal.length)
    result.goals
