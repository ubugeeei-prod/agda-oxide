type role = Goal_display.role =
  | Name of Navigation.kind
  | Bound
  | Goal of int
  | Metavariable
  | Sort
  | Literal

type span = Goal_display.span = {
  first : int;
  last : int;
  role : role;
  site : Navigation.site option;
}

type display = Goal_display.display = { text : string; spans : span list }

let plain, concat = Goal_display.(plain, concat)

type field = Forms.field = {
  field_name : string;
  recursive : bool;
  may_be_empty : bool;
  shadows : bool;
}

type form = Forms.form = Applied | Record_syntax

type split = Forms.split = {
  constructor : string;
  form : form;
  fields : field list;
}

type entry = Goal_view.entry = {
  slot : int;
  name : string;
  type_ : display;
  value : display option;
  hidden : bool;
  constructors : split list option;
  may_be_empty : bool;
}

type goal = {
  number : int;
  start : int;
  length : int;
  contents : string option;
  reached : bool;
  type_ : display;
  context : entry list;
  intro : (string, string) result;
  arguments : string list;
  boundary : display list;
}

type probed = { probe_type : display; normal_form : display }

(* What exploring a goal's printed terms needs of the editor check: its
   recorded goals and how it names what it prints. *)
type explorer = {
  context : Goal_display.context;
  recorded : (int, Elab.goal) Hashtbl.t;
}

type t = {
  goals : goal list;
  failure : Check.diagnostic option;
  probe : probed option;
  explorer : explorer option;
}

type part = Goal_explore.part =
  | Goal_type
  | Entry_type of int
  | Entry_value of int

type action = Goal_explore.action = Normalise | Implicit | Unfold | Type
type step = Goal_explore.step = Atom of int | Act of action

let explore result ~goal part steps =
  match result.explorer with
  | None -> Error "the goal was not reached"
  | Some { context; recorded } ->
      context.remaining <- 1024 * 1024;
      Goal_explore.explore
        ~goals:(Hashtbl.find_opt recorded)
        context ~goal part steps

let without_explorer result = { result with explorer = None }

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

(* The concrete token that starts at a byte offset. *)
let token_at syntax offset =
  let tokens = Parse.tokens syntax in
  let rec find index =
    if index >= Lex.count tokens then -1
    else if (Lex.token tokens index).#start = offset then index
    else find (index + 1)
  in
  find 0

(* What the editor check reported about the holes, numbered in source
   order. *)
type recording = {
  numbers : (int, int) Hashtbl.t;  (** the hole of each token *)
  reached : (int, Elab.goal) Hashtbl.t;
      (** The last elaboration of a goal is the one the check kept. *)
  metas : (int, int) Hashtbl.t;  (** the hole of each metavariable *)
  mutable probed : (Elab.goal * Term.term) option;
  mutable equations : Term.postponed list;  (** still waiting, latest first *)
}

let max_waiting = 256

let recording holes =
  let numbers = Hashtbl.create 16 in
  List.iteri
    (fun number (token, _, _) -> Hashtbl.replace numbers token number)
    holes;
  {
    numbers;
    reached = Hashtbl.create 16;
    metas = Hashtbl.create 16;
    probed = None;
    equations = [];
  }

let interaction recording ~probe_token =
  let record_goal goal (expr : Parse.expr) meta =
    match Hashtbl.find_opt recording.numbers expr.first with
    | Some number ->
        Hashtbl.replace recording.reached number goal;
        Hashtbl.replace recording.metas meta number
    | None -> ()
  in
  let record_equation equation =
    let known = recording.equations in
    if List.length known < max_waiting && not (List.memq equation known) then
      recording.equations <- equation :: known
  in
  {
    Elab.goal = record_goal;
    probe_token;
    probe = (fun goal term -> recording.probed <- Some (goal, term));
    waiting = record_equation;
  }

(* Print from the state of the check that recorded the goal. *)
let printing context (recorded : Elab.goal) body =
  let core = recorded.goal_core in
  Goal_display.with_own_steps core (fun () ->
      body (Goal_display.print context core))

(* The metavariable that stands for a goal. *)
let goal_meta recording number =
  Hashtbl.fold
    (fun meta found result -> if found = number then Some meta else result)
    recording.metas None

let print_boundary recording context recorded number =
  match goal_meta recording number with
  | None -> []
  | Some meta ->
      let waiting = List.rev recording.equations in
      Goal_display.attempt ~otherwise:[] (fun () ->
          printing context recorded (fun print ->
              Goal_boundary.print ~print ~waiting recorded ~meta))

let print_goal source recording context number (_, start, length) =
  let unreached =
    {
      number;
      start;
      length;
      contents = contents source ~start ~length;
      reached = false;
      type_ = plain "?";
      context = [];
      intro = Forms.no_intro;
      arguments = [];
      boundary = [];
    }
  in
  match Hashtbl.find_opt recording.reached number with
  | None -> unreached
  | Some recorded ->
      let { Goal_view.goal_type; context = entries; intro; arguments } =
        printing context recorded (fun print -> Goal_view.print ~print recorded)
      in
      let boundary = print_boundary recording context recorded number in
      {
        unreached with
        reached = true;
        type_ = goal_type;
        context = entries;
        intro;
        arguments;
        boundary;
      }

let print_probe context ((recorded : Elab.goal), term) =
  printing context recorded @@ fun print ->
  let core = recorded.goal_core and ctx = recorded.goal_ctx in
  let names = Goal_display.shown_names ctx in
  let show = Goal_display.show ~print core ~level:ctx.Context.level names in
  let normal_form =
    match Context.eval core ctx term with
    | value -> show value
    | exception error when Goal_display.is_failure error -> plain "…"
  in
  { probe_type = show recorded.goal_type; normal_form }

let collect ?(max_goals = 1024) ?(max_output = 4 * 1024 * 1024) ?probe
    ~(check @ local) syntax =
  let holes = hole_tokens syntax in
  let recording = recording holes in
  let probe_token = Option.fold ~none:(-1) ~some:(token_at syntax) probe in
  let navigation = ref None in
  let outcome =
    check (interaction recording ~probe_token) (fun recorded ->
        navigation := Some recorded)
  in
  let failure = Result.fold ~ok:(fun _ -> None) ~error:Option.some outcome in
  let context =
    {
      Goal_display.navigation = !navigation;
      metas = recording.metas;
      remaining = max_output;
    }
  in
  let source = Lex.source (Parse.tokens syntax) in
  let goals =
    List.filteri (fun number _ -> number < max_goals) holes
    |> List.mapi (print_goal source recording context)
  in
  let probe = Option.map (print_probe context) recording.probed in
  let explorer = Some { context; recorded = recording.reached } in
  { goals; failure; probe; explorer }

let goal_at result ~offset =
  List.find_opt
    (fun goal -> goal.start <= offset && offset <= goal.start + goal.length)
    result.goals
