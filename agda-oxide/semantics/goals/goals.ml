type role =
  | Name of Navigation.kind
  | Bound
  | Goal of int
  | Metavariable
  | Sort
  | Literal

type span = {
  first : int;
  last : int;
  role : role;
  site : Navigation.site option;
}

type display = { text : string; spans : span list }

let plain text = { text; spans = [] }

let concat displays =
  let buffer = Buffer.create 64 in
  let spans =
    List.fold_left
      (fun spans display ->
        let offset = Buffer.length buffer in
        Buffer.add_string buffer display.text;
        List.rev_append
          (List.map
             (fun span ->
               {
                 span with
                 first = span.first + offset;
                 last = span.last + offset;
               })
             display.spans)
          spans)
      [] displays
  in
  { text = Buffer.contents buffer; spans = List.rev spans }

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

type entry = {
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

(* Print one goal's type and context. Values are read back at the goal's
   level, so every entry is printed with the names of the whole context. *)
(* The names a goal's context is shown with, newest first. A variable that
   the clause does not bind, such as an inserted hidden argument, takes the
   name of its binder, as Agda shows it, made distinct from the others. *)
let shown_names (ctx : Context.t) =
  let written = List.filter (fun name -> name <> "") ctx.names in
  List.fold_left2
    (fun shown name (binder : Term.binder) ->
      let base = binder.Term.name in
      (if name <> "" then name
       else if base = "" || base = "_" then "_"
       else Forms.fresh (written @ shown) base)
      :: shown)
    [] (List.rev ctx.names) (List.rev ctx.binders)

(* A with-clause names copies of the with-function's unnamed parameters: the
   unnamed slot each named copy stands for, by slot. Agda lists the copy
   once, as a variable with its written name. *)
let copies core (ctx : Context.t) =
  let level = ctx.Context.level in
  let written = Array.of_list (List.rev ctx.names) in
  let operands = Array.of_list (List.rev ctx.env) in
  Array.init level (fun slot ->
      if written.(slot) = "" then None
      else
        match Eval.force_operand core operands.(slot) with
        | Term.VRigid (target, [])
          when target <> slot && target >= 0 && target < level
               && written.(target) = "" ->
            Some target
        | _ -> None
        | exception error when printing_failure error -> None)

let print_goal ~print (recorded : Elab.goal) =
  let core = recorded.Session.goal_core in
  let ctx = recorded.goal_ctx in
  let level = ctx.Context.level in
  let copies =
    match copies core ctx with
    | copies -> copies
    | exception Invalid_argument _ -> Array.make level None
  in
  let copied = Array.make level None in
  Array.iteri
    (fun slot target ->
      Option.iter
        (fun target ->
          copied.(target) <- Some (List.nth ctx.names (level - 1 - slot)))
        target)
    copies;
  let names =
    match shown_names ctx with
    | names ->
        (* A copied slot shows by its copy's written name. *)
        List.mapi
          (fun index name ->
            Option.value ~default:name copied.(level - 1 - index))
          names
    | exception Invalid_argument _ ->
        List.map (fun name -> if name = "" then "_" else name) ctx.names
  in
  let show value =
    match Eval.quote core level value with
    | term -> print names term
    | exception error when printing_failure error -> plain "…"
  in
  let in_scope name = Option.is_some (Scope.find recorded.goal_scope name) in
  let rec entries index names shown types env bound acc =
    match (names, shown, types, env, bound) with
    | ( name :: names,
        display :: shown,
        type_ :: types,
        operand :: env,
        accessible :: bound ) ->
        let slot = level - 1 - index in
        let copy = slot < Array.length copies && Option.is_some copies.(slot) in
        let value =
          match Eval.force_operand core operand with
          | _ when copy -> None
          | Term.VRigid (rigid, []) when rigid = slot -> None
          | value -> Some (show value)
          | exception error when printing_failure error -> None
        in
        (* A copied slot is listed as its copy, and an unnamed slot with a
           definition, such as one a pattern refined, is not a variable of
           Agda's goal context. *)
        if
          (slot < Array.length copied && Option.is_some copied.(slot))
          || (name = "" && Option.is_some value)
        then entries (index + 1) names shown types env bound acc
        else
          let entry =
            {
              name = display;
              type_ = show type_;
              value;
              hidden =
                name = ""
                || name.[0] = '.'
                || ((not accessible) && value = None && not copy);
              constructors =
                (match Forms.constructors ~in_scope core ~level type_ with
                | found -> found
                | exception error when printing_failure error -> None);
              may_be_empty =
                (match Forms.may_be_empty core type_ with
                | empty -> empty
                | exception error when printing_failure error -> false);
            }
          in
          entries (index + 1) names shown types env bound (entry :: acc)
    | _ -> acc
  in
  let intro =
    match Forms.intro core ctx.names recorded.goal_type with
    | result -> result
    | exception error when printing_failure error -> Forms.no_intro
  in
  let arguments =
    match Forms.arguments core ~level recorded.goal_type with
    | binders ->
        List.fold_left
          (fun chosen binder ->
            chosen @ [ Forms.fresh (names @ chosen) binder ])
          [] binders
    | exception error when printing_failure error -> []
  in
  ( show recorded.goal_type,
    entries 0 ctx.names names ctx.types ctx.env ctx.bound [],
    intro,
    arguments )

(* The concrete token that starts at a byte offset. *)
let token_at syntax offset =
  let tokens = Parse.tokens syntax in
  let rec find index =
    if index >= Lex.count tokens then -1
    else if (Lex.token tokens index).#start = offset then index
    else find (index + 1)
  in
  find 0

(* The kind of a global from its definition alone, when the check recorded
   no navigation. *)
let definition_kind core id =
  match (Term.global core id).Term.definition with
  | Term.Axiom -> Navigation.Postulate
  | Term.Function _ -> Navigation.Function
  | Term.Datatype { Term.record = true; _ } -> Navigation.Record
  | Term.Datatype _ -> Navigation.Datatype
  | Term.Constructor _ -> Navigation.Constructor
  | Term.Primitive _ -> Navigation.Primitive

(* The faces a goal under a path lambda must agree with, as Agda's goal
   buffer prints them: the equations, waiting in the editor check, between
   the goal's metavariable applied with an interval variable at an endpoint
   and the value it must have there, such as [i = i0 ⊢ y]. *)
let boundary ~print ~waiting (recorded : Elab.goal) ~meta =
  let core = recorded.Session.goal_core and ctx = recorded.goal_ctx in
  let level = ctx.Context.level in
  let names =
    match shown_names ctx with
    | names -> names
    | exception Invalid_argument _ -> List.map (fun _ -> "_") ctx.names
  in
  let oldest = Array.of_list (List.rev names) in
  let endpoints = core.Term.faces.endpoints in
  let endpoint value =
    match Eval.force core value with
    | Term.VDef (id, []) | Term.VCon (id, []) ->
        if id = endpoints.zero then Some "i0"
        else if id = endpoints.one then Some "i1"
        else None
    | _ -> None
  in
  let face spine =
    let arguments =
      List.rev
        (List.filter_map
           (function
             | Term.EApp operand -> Some (Eval.force_operand core operand)
             | Term.EProj _ -> None)
           spine)
    in
    if List.length arguments <> Array.length oldest then []
    else
      List.concat
        (List.mapi
           (fun index value ->
             match endpoint value with
             | Some point -> [ oldest.(index) ^ " = " ^ point ]
             | None -> [])
           arguments)
  in
  let goal_side value =
    match Eval.force core value with
    | Term.VFlex (other, spine) when other = meta -> Some spine
    | _ -> None
  in
  List.filter_map
    (fun (equation : Term.postponed) ->
      if equation.level <> level then None
      else
        match (goal_side equation.left, goal_side equation.right) with
        | Some spine, None -> Some (spine, equation.right)
        | None, Some spine -> Some (spine, equation.left)
        | _ -> None)
    waiting
  |> List.filter_map (fun (spine, value) ->
         match face spine with
         | [] -> None
         | atoms ->
             Some
               (concat
                  [
                    plain
                      (String.concat " \xe2\x88\xa7 " atoms ^ " \xe2\x8a\xa2 ");
                    print names (Eval.quote core level value);
                  ]))
  (* The same face can wait more than once; Agda lists each once, the
     faces at [i0] before those at [i1]. *)
  |> List.sort_uniq (fun left right -> String.compare left.text right.text)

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
  let waiting = ref [] in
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
      waiting =
        (fun equation ->
          if List.length !waiting < 256 && not (List.memq equation !waiting)
          then waiting := equation :: !waiting);
    }
  in
  let navigation = ref None in
  let failure =
    match check interaction (fun recorded -> navigation := Some recorded) with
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
    let global id =
      match
        Option.bind !navigation (fun recorded ->
            Check.navigation_global recorded id)
      with
      | Some (kind, site) -> (Name kind, site)
      | None -> (Name (definition_kind core id), None)
    in
    let print names term =
      if !remaining <= 0 then plain "…"
      else
        let spans = ref [] in
        let mark first last atom _ =
          let role, site =
            match atom with
            | Print.Atom.Global id -> global id
            | Print.Atom.Variable _ -> (Bound, None)
            | Print.Atom.Metavariable meta -> (
                match Hashtbl.find_opt metas meta with
                | Some number -> (Goal number, None)
                | None -> (Metavariable, None))
            | Print.Atom.Literal -> (Literal, None)
            | Print.Atom.Sort -> (Sort, None)
          in
          spans := { first; last; role; site } :: !spans
        in
        let text =
          Print.print ~meta_name ~arguments:Print.Arguments.Visible ~mark core
            names term
        in
        remaining := !remaining - String.length text;
        { text; spans = List.rev !spans }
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
        type_ = plain "?";
        context = [];
        intro = Forms.no_intro;
        arguments = [];
        boundary = [];
      }
    in
    match Hashtbl.find_opt recorded number with
    | None -> base
    | Some recorded ->
        let type_, context, intro, arguments =
          printing recorded (fun print -> print_goal ~print recorded)
        in
        let boundary =
          match
            Hashtbl.fold
              (fun meta found acc -> if found = number then Some meta else acc)
              metas None
          with
          | Some meta -> (
              match
                printing recorded (fun print ->
                    boundary ~print ~waiting:(List.rev !waiting) recorded ~meta)
              with
              | faces -> faces
              | exception error when printing_failure error -> [])
          | None -> []
        in
        { base with reached = true; type_; context; intro; arguments; boundary }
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
              match shown_names ctx with
              | names -> names
              | exception Invalid_argument _ ->
                  List.map
                    (fun name -> if name = "" then "_" else name)
                    ctx.names
            in
            let show value =
              match Eval.quote core ctx.Context.level value with
              | term -> print names term
              | exception error when printing_failure error -> plain "…"
            in
            {
              probe_type = show recorded.goal_type;
              normal_form =
                (match Context.eval core ctx term with
                | value -> show value
                | exception error when printing_failure error -> plain "…");
            }))
      !probed
  in
  { goals; failure; probe }

let goal_at result ~offset =
  List.find_opt
    (fun goal -> goal.start <= offset && offset <= goal.start + goal.length)
    result.goals
