type span = { start : int; stop : int }
type shape = Region | Absent_else | Left_false | Left_true

type point = {
  id : int;
  span : span;
  shape : shape;
  outcome : string option;
  parent : int option;
  line : int;
  column : int;
}

type plan = { points : point list; lines : (int * int) list }

exception Syntax_error of string

let marked attributes =
  List.exists
    (fun (attribute : Parsetree.attribute) ->
      String.equal attribute.attr_name.txt "no_coverage")
    attributes

(* Control never arrives at [assert false] or at a refuted case. *)
let excluded (expression : Parsetree.expression) =
  marked expression.pexp_attributes
  ||
  match expression.pexp_desc with
  | Pexp_unreachable
  | Pexp_assert
      { pexp_desc = Pexp_construct ({ txt = Lident "false"; _ }, None); _ } ->
      true
  | _ -> false

(* An expression that builds a value without running code: it cannot raise,
   so what follows it runs whenever it does. *)
let rec simple (expression : Parsetree.expression) =
  let all = List.for_all simple in
  let fields entries base =
    all (List.map snd entries) && Option.fold ~none:true ~some:simple base
  in
  match expression.pexp_desc with
  | Pexp_ident _ | Pexp_constant _ | Pexp_function _ | Pexp_lazy _
  | Pexp_unboxed_unit | Pexp_unboxed_bool _
  | Pexp_construct (_, None)
  | Pexp_variant (_, None) ->
      true
  | Pexp_construct (_, Some inner)
  | Pexp_variant (_, Some inner)
  | Pexp_field (inner, _)
  | Pexp_unboxed_field (inner, _)
  | Pexp_constraint (inner, _, _)
  | Pexp_coerce (inner, _, _)
  | Pexp_stack inner
  | Pexp_newtype (_, _, inner)
  | Pexp_poly (inner, _) ->
      simple inner
  | Pexp_tuple parts | Pexp_unboxed_tuple parts -> all (List.map snd parts)
  | Pexp_array (_, elements) -> all elements
  | Pexp_record (entries, base) | Pexp_record_unboxed_product (entries, base) ->
      fields entries base
  | _ -> false

(* The location of an expression stops before the attributes written after
   it. A wrapper goes around both: [f x [@nontail]] must stay one call. *)
let extent (expression : Parsetree.expression) =
  List.fold_left
    (fun (location : Location.t) (attribute : Parsetree.attribute) ->
      if location.loc_end.pos_cnum < attribute.attr_loc.loc_end.pos_cnum then
        { location with loc_end = attribute.attr_loc.loc_end }
      else location)
    expression.pexp_loc expression.pexp_attributes

let parse source =
  let lexbuf = Lexing.from_string source in
  try Parse.implementation lexbuf
  with error ->
    raise
      (Syntax_error
         (Printf.sprintf "line %d: %s" lexbuf.lex_curr_p.pos_lnum
            (Printexc.to_string error)))

(* Desugared syntax is marked as ghost but still has the bytes it was written
   with; only a position outside the source says nothing. *)
let located source (location : Location.t) =
  let start = location.loc_start.pos_cnum in
  let stop = location.loc_end.pos_cnum in
  0 <= start && start < stop && stop <= String.length source

(* The region of each line, in ascending order of lines, from a table of the
   first position and region found on each. *)
let line_regions lines =
  Hashtbl.fold (fun line (_, id) found -> (line, id) :: found) lines []
  |> List.sort (fun (left, _) (right, _) -> Int.compare left right)

(* What the traversal has found. [owner] is the region being visited. *)
type collector = {
  source : string;
  mutable found : point list;
  mutable count : int;
  mutable owner : int option;
  first_on_line : (int, int * int) Hashtbl.t;
      (** The first position and region found on each line. *)
}

(* The point wraps the bytes of one location and is reported at the start of
   another, which is the same unless [at] is given. *)
let add collector ?at (location : Location.t) shape outcome =
  let id = collector.count in
  collector.count <- id + 1;
  let reported = (Option.value at ~default:location).loc_start in
  let point =
    {
      id;
      span =
        {
          start = location.loc_start.pos_cnum;
          stop = location.loc_end.pos_cnum;
        };
      shape;
      outcome;
      parent = collector.owner;
      line = reported.pos_lnum;
      column = reported.pos_cnum - reported.pos_bol;
    }
  in
  collector.found <- point :: collector.found;
  id

(* A line belongs to the region of the first expression that starts on it,
   whatever order the tree is visited in. *)
let mark collector (expression : Parsetree.expression) =
  match collector.owner with
  | Some id when located collector.source expression.pexp_loc -> (
      let { pos_lnum; pos_cnum; _ } : Lexing.position =
        expression.pexp_loc.loc_start
      in
      match Hashtbl.find_opt collector.first_on_line pos_lnum with
      | Some (first, _) when first <= pos_cnum -> ()
      | _ -> Hashtbl.replace collector.first_on_line pos_lnum (pos_cnum, id))
  | _ -> ()

let region collector (iterator : Ast_iterator.iterator) outcome expression =
  if not (excluded expression) then (
    let extent = extent expression in
    if not (located collector.source extent) then
      iterator.expr iterator expression
    else
      let outer = collector.owner in
      collector.owner <- Some (add collector extent Region outcome);
      iterator.expr iterator expression;
      collector.owner <- outer)

let case collector (iterator : Ast_iterator.iterator) outcome
    (case : Parsetree.case) =
  Option.iter (iterator.expr iterator) case.pc_guard;
  region collector iterator outcome case.pc_rhs

(* The missing [else] goes right after the arm: the [if] itself may be written
   in parentheses, which its location includes. *)
let absent_else collector (conditional : Parsetree.expression) consequent =
  let extent = extent consequent in
  if located collector.source extent then
    ignore
      (add collector ~at:conditional.pexp_loc extent Absent_else
         (Some "else, not written"))

let function_ collector (iterator : Ast_iterator.iterator) parameters body =
  List.iter
    (fun (parameter : Parsetree.function_param) ->
      match parameter.pparam_desc with
      | Pparam_val (_, Some default, _) -> iterator.expr iterator default
      | Pparam_val (_, None, _) | Pparam_newtype _ -> ())
    parameters;
  match (body : Parsetree.function_body) with
  (* A body that is a function is not wrapped: a sequence there would split
     one curried function into two. *)
  | Pfunction_body ({ pexp_desc = Pexp_function _; _ } as inner) ->
      iterator.expr iterator inner
  | Pfunction_body body -> region collector iterator None body
  | Pfunction_cases ([ only ], _, _) -> case collector iterator None only
  | Pfunction_cases (arms, _, _) ->
      List.iter (case collector iterator (Some "case")) arms

let short_circuit collector (iterator : Ast_iterator.iterator) operator left
    right =
  let shape, outcome =
    if String.equal operator "&&" then (Left_false, "&& left false")
    else (Left_true, "|| left true")
  in
  let extent = extent left in
  if (not (excluded left)) && located collector.source extent then
    ignore (add collector extent shape (Some outcome));
  iterator.expr iterator left;
  region collector iterator (Some (operator ^ " right")) right

(* Visit the operands of an expression, and open a region wherever control may
   not arrive from what ran before. *)
let branches collector (iterator : Ast_iterator.iterator)
    (expression : Parsetree.expression) =
  let visit = iterator.expr iterator in
  let region = region collector iterator in
  let case = case collector iterator in
  match expression.pexp_desc with
  | Pexp_ifthenelse (condition, consequent, alternative) -> (
      visit condition;
      region (Some "then") consequent;
      match alternative with
      | Some alternative -> region (Some "else") alternative
      | None -> absent_else collector expression consequent)
  | Pexp_match (scrutinee, [ only ]) ->
      visit scrutinee;
      Option.iter visit only.pc_guard;
      if simple scrutinee then visit only.pc_rhs else region None only.pc_rhs
  | Pexp_match (scrutinee, arms) ->
      visit scrutinee;
      List.iter (case (Some "case")) arms
  | Pexp_try (body, handlers) ->
      visit body;
      List.iter (case (Some "handler")) handlers
  | Pexp_function (parameters, _, body) ->
      function_ collector iterator parameters body
  | Pexp_sequence (first, rest) ->
      visit first;
      region None rest
  | Pexp_let (_, _, bindings, body) ->
      List.iter (iterator.value_binding iterator) bindings;
      let simple_binding (binding : Parsetree.value_binding) =
        simple binding.pvb_expr
      in
      if List.for_all simple_binding bindings then visit body
      else region None body
  | Pexp_letop { let_; ands; body } ->
      List.iter
        (fun (binding : Parsetree.binding_op) -> visit binding.pbop_exp)
        (let_ :: ands);
      region None body
  | Pexp_while (condition, body) ->
      visit condition;
      region (Some "loop body") body
  | Pexp_for (_, low, high, _, body) ->
      visit low;
      visit high;
      region (Some "loop body") body
  | Pexp_lazy body -> region None body
  | Pexp_apply
      ( {
          pexp_desc = Pexp_ident { txt = Lident (("&&" | "||") as operator); _ };
          _;
        },
        [ (Nolabel, left); (Nolabel, right) ] ) ->
      short_circuit collector iterator operator left right
  | _ -> Ast_iterator.default_iterator.expr iterator expression

(* A top-level value that is computed is a region; a function or a constant is
   not, and [let rec] accepts no sequence on its right. *)
let structure_item collector (iterator : Ast_iterator.iterator)
    (item : Parsetree.structure_item) =
  let computation ~recursive expression =
    if recursive || simple expression then iterator.expr iterator expression
    else region collector iterator None expression
  in
  match item.pstr_desc with
  | Pstr_eval (expression, attributes) ->
      if not (marked attributes) then computation ~recursive:false expression
  | Pstr_value (recursive, bindings) ->
      let recursive = recursive = Asttypes.Recursive in
      List.iter
        (fun (binding : Parsetree.value_binding) ->
          if not (marked binding.pvb_attributes) then
            computation ~recursive binding.pvb_expr)
        bindings
  | _ -> Ast_iterator.default_iterator.structure_item iterator item

let plan source =
  let structure = parse source in
  let collector =
    {
      source;
      found = [];
      count = 0;
      owner = None;
      first_on_line = Hashtbl.create 64;
    }
  in
  let expr iterator expression =
    if not (excluded expression) then (
      mark collector expression;
      branches collector iterator expression)
  in
  let value_binding iterator (binding : Parsetree.value_binding) =
    if not (marked binding.pvb_attributes) then
      Ast_iterator.default_iterator.value_binding iterator binding
  in
  let iterator =
    {
      Ast_iterator.default_iterator with
      expr;
      value_binding;
      structure_item = structure_item collector;
      attribute = (fun _ _ -> ());
      attributes = (fun _ _ -> ());
    }
  in
  iterator.structure iterator structure;
  {
    points = List.rev collector.found;
    lines = line_regions collector.first_on_line;
  }

type instrumented = { text : string; regions : (int * span) list }

let variable = "AGX_COVER"
let inside outer inner = outer.start <= inner.start && inner.stop <= outer.stop

(* Outer points first. The [else] added after an arm shares the span of the
   arm's region and goes around it. *)
let ordered points =
  let rank = function
    | Absent_else -> 0
    | Region | Left_false | Left_true -> 1
  in
  List.stable_sort
    (fun left right ->
      match Int.compare left.span.start right.span.start with
      | 0 -> (
          match Int.compare right.span.stop left.span.stop with
          | 0 -> Int.compare (rank left.shape) (rank right.shape)
          | order -> order)
      | order -> order)
    points

(* Keep points that nest: each lies wholly inside or wholly after the points
   before it. *)
let nested points =
  let rec go stack kept = function
    | [] -> List.rev kept
    | point :: rest -> (
        let stack =
          List.filter (fun open_ -> point.span.start < open_.stop) stack
        in
        match stack with
        | open_ :: _ when not (inside open_ point.span) -> go stack kept rest
        | _ -> go (point.span :: stack) (point :: kept) rest)
  in
  go [] [] (ordered points)

(* One line, so that every line of the source keeps its number. A module that
   another includes would shadow shared names, so each source has its own. The
   hits are written by any domain and only ever set, which the mode system
   cannot see. *)
let prelude ~key ~size =
  let name = Digest.to_hex (Digest.string key) in
  Printf.sprintf
    "let __agx_cover_%s = Stdlib.Bytes.make %d '0' let __agx_hit_%s index = \
     Stdlib.Bytes.unsafe_set (Stdlib.Obj.magic_uncontended __agx_cover_%s) \
     index '1' let () = Stdlib.at_exit (fun () -> match Stdlib.Sys.getenv_opt \
     %S with None | Some \"\" -> () | Some path -> let hits = \
     Stdlib.Bytes.to_string (Stdlib.Obj.magic_uncontended __agx_cover_%s) in \
     if Stdlib.String.contains hits '1' then try let channel = \
     Stdlib.open_out_gen [ Stdlib.Open_wronly; Stdlib.Open_append; \
     Stdlib.Open_creat; Stdlib.Open_binary ] 0o644 path in \
     Stdlib.output_string channel (%S ^ hits ^ \"\\n\"); Stdlib.close_out \
     channel with Stdlib.Sys_error _ -> ());; "
    name size name name variable name (key ^ " ")

(* The text on both sides of a wrapped expression, given the call [hit] that
   records the point. *)
let wrapper shape ~hit =
  match shape with
  | Region -> ("(" ^ hit ^ "; ", ")")
  | Absent_else -> ("", " else (" ^ hit ^ ")")
  | Left_false -> ("(if ", " then true else (" ^ hit ^ "; false))")
  | Left_true -> ("(if ", " then (" ^ hit ^ "; true) else false)")

let instrument ~key ?(skip = fun _ -> false) source plan =
  if String.exists (fun byte -> byte = ' ' || byte = '\n' || byte = '\r') key
  then invalid_arg "Cover.instrument: the key contains a space or a line break";
  match nested (List.filter (fun point -> not (skip point.id)) plan.points) with
  | [] -> { text = source; regions = [] }
  | kept ->
      let hit = "__agx_hit_" ^ Digest.to_hex (Digest.string key) in
      let output = Buffer.create (2 * String.length source) in
      let regions = ref [] in
      let text = Buffer.add_string output in
      let copy start stop =
        Buffer.add_substring output source start (stop - start)
      in
      let rec emit start stop = function
        | [] -> copy start stop
        | point :: rest ->
            copy start point.span.start;
            let contained, after =
              List.partition
                (fun other -> other.span.start < point.span.stop)
                rest
            in
            wrap point contained;
            emit point.span.stop stop after
      and wrap point contained =
        let start = Buffer.length output in
        let before, after =
          wrapper point.shape ~hit:(Printf.sprintf "%s %d" hit point.id)
        in
        text before;
        emit point.span.start point.span.stop contained;
        text after;
        regions :=
          (point.id, { start; stop = Buffer.length output }) :: !regions
      in
      text (prelude ~key ~size:(List.length plan.points));
      emit 0 (String.length source) kept;
      { text = Buffer.contents output; regions = List.rev !regions }

let bits text = String.for_all (fun byte -> byte = '0' || byte = '1') text

let record line =
  match String.index_opt line ' ' with
  | Some space when space > 0 ->
      let hits = String.sub line (space + 1) (String.length line - space - 1) in
      if hits <> "" && bits hits then Some (String.sub line 0 space, hits)
      else None
  | _ -> None

let union left right =
  if String.length left <> String.length right then None
  else
    Some
      (String.mapi
         (fun index byte -> if byte = '1' then '1' else right.[index])
         left)

type report = {
  lines : int;
  lines_hit : int;
  outcomes : int;
  outcomes_hit : int;
  missed_lines : int list;
  missed_outcomes : point list;
}

let report plan instrumented ~hit =
  let points = Array.of_list plan.points in
  let wrapped = Array.make (Array.length points) false in
  List.iter (fun (id, _) -> wrapped.(id) <- true) instrumented.regions;
  let rec owner id =
    if wrapped.(id) then Some id else Option.bind points.(id).parent owner
  in
  let lines, lines_hit, missed_lines =
    List.fold_left
      (fun ((lines, lines_hit, missed) as counted) (line, id) ->
        match owner id with
        | None -> counted
        | Some id when hit id -> (lines + 1, lines_hit + 1, missed)
        | Some _ -> (lines + 1, lines_hit, line :: missed))
      (0, 0, []) plan.lines
  in
  let outcomes, outcomes_hit, missed_outcomes =
    List.fold_left
      (fun ((outcomes, outcomes_hit, missed) as counted) point ->
        if not (wrapped.(point.id) && Option.is_some point.outcome) then counted
        else if hit point.id then (outcomes + 1, outcomes_hit + 1, missed)
        else (outcomes + 1, outcomes_hit, point :: missed))
      (0, 0, []) (ordered plan.points)
  in
  {
    lines;
    lines_hit;
    outcomes;
    outcomes_hit;
    missed_lines = List.rev missed_lines;
    missed_outcomes = List.rev missed_outcomes;
  }

let ranges numbers =
  List.fold_left
    (fun runs number ->
      match runs with
      | (first, last) :: rest when number = last + 1 -> (first, number) :: rest
      | _ -> (number, number) :: runs)
    [] numbers
  |> List.rev
