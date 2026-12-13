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
      String.equal attribute.Parsetree.attr_name.txt "no_coverage")
    attributes

(* Control never arrives at [assert false] or at a refuted case. *)
let excluded (expression : Parsetree.expression) =
  marked expression.Parsetree.pexp_attributes
  ||
  match expression.Parsetree.pexp_desc with
  | Parsetree.Pexp_unreachable
  | Parsetree.Pexp_assert
      {
        Parsetree.pexp_desc =
          Parsetree.Pexp_construct ({ txt = Lident "false"; _ }, None);
        _;
      } ->
      true
  | _ -> false

(* An expression that builds a value without running code: it cannot raise,
   so what follows it runs whenever it does. *)
let rec simple (expression : Parsetree.expression) =
  let all = List.for_all simple in
  let fields entries base =
    all (List.map snd entries) && Option.fold ~none:true ~some:simple base
  in
  match expression.Parsetree.pexp_desc with
  | Parsetree.Pexp_ident _ | Parsetree.Pexp_constant _
  | Parsetree.Pexp_function _ | Parsetree.Pexp_lazy _
  | Parsetree.Pexp_unboxed_unit | Parsetree.Pexp_unboxed_bool _
  | Parsetree.Pexp_construct (_, None)
  | Parsetree.Pexp_variant (_, None) ->
      true
  | Parsetree.Pexp_construct (_, Some inner)
  | Parsetree.Pexp_variant (_, Some inner)
  | Parsetree.Pexp_field (inner, _)
  | Parsetree.Pexp_unboxed_field (inner, _)
  | Parsetree.Pexp_constraint (inner, _, _)
  | Parsetree.Pexp_coerce (inner, _, _)
  | Parsetree.Pexp_stack inner
  | Parsetree.Pexp_newtype (_, _, inner)
  | Parsetree.Pexp_poly (inner, _) ->
      simple inner
  | Parsetree.Pexp_tuple parts | Parsetree.Pexp_unboxed_tuple parts ->
      all (List.map snd parts)
  | Parsetree.Pexp_array (_, elements) -> all elements
  | Parsetree.Pexp_record (entries, base)
  | Parsetree.Pexp_record_unboxed_product (entries, base) ->
      fields entries base
  | _ -> false

(* The location of an expression stops before the attributes written after
   it. A wrapper goes around both: [f x [@nontail]] must stay one call. *)
let extent (expression : Parsetree.expression) =
  List.fold_left
    (fun (location : Location.t) (attribute : Parsetree.attribute) ->
      if
        location.loc_end.pos_cnum
        < attribute.Parsetree.attr_loc.loc_end.pos_cnum
      then { location with loc_end = attribute.Parsetree.attr_loc.loc_end }
      else location)
    expression.Parsetree.pexp_loc expression.Parsetree.pexp_attributes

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

let plan source =
  let structure = parse source in
  let points = ref [] and count = ref 0 and owner = ref None in
  let lines = Hashtbl.create 64 in
  let located = located source in
  (* The point wraps the bytes of one location and is reported at the start
     of another, which is the same unless [at] is given. *)
  let add ?at (location : Location.t) shape outcome =
    let id = !count in
    incr count;
    let reported = (Option.value at ~default:location).loc_start in
    points :=
      {
        id;
        span =
          {
            start = location.loc_start.pos_cnum;
            stop = location.loc_end.pos_cnum;
          };
        shape;
        outcome;
        parent = !owner;
        line = reported.pos_lnum;
        column = reported.pos_cnum - reported.pos_bol;
      }
      :: !points;
    id
  in
  (* A line belongs to the region of the first expression that starts on it,
     whatever order the tree is visited in. *)
  let mark (expression : Parsetree.expression) =
    match !owner with
    | Some id when located expression.Parsetree.pexp_loc -> (
        let start = expression.Parsetree.pexp_loc.loc_start in
        match Hashtbl.find_opt lines start.pos_lnum with
        | Some (first, _) when first <= start.pos_cnum -> ()
        | _ -> Hashtbl.replace lines start.pos_lnum (start.pos_cnum, id))
    | _ -> ()
  in
  let rec expr (iterator : Ast_iterator.iterator)
      (expression : Parsetree.expression) =
    if not (excluded expression) then (
      mark expression;
      match expression.Parsetree.pexp_desc with
      | Parsetree.Pexp_ifthenelse (condition, consequent, alternative) -> (
          iterator.expr iterator condition;
          region iterator (Some "then") consequent;
          match alternative with
          | Some alternative -> region iterator (Some "else") alternative
          (* The [else] goes right after the arm: the [if] itself may be
             written in parentheses, which its location includes. *)
          | None ->
              if located (extent consequent) then
                ignore
                  (add ~at:expression.Parsetree.pexp_loc (extent consequent)
                     Absent_else (Some "else, not written")))
      | Parsetree.Pexp_match (scrutinee, [ only ]) ->
          iterator.expr iterator scrutinee;
          Option.iter (iterator.expr iterator) only.Parsetree.pc_guard;
          if simple scrutinee then iterator.expr iterator only.Parsetree.pc_rhs
          else region iterator None only.Parsetree.pc_rhs
      | Parsetree.Pexp_match (scrutinee, arms) ->
          iterator.expr iterator scrutinee;
          List.iter (case iterator (Some "case")) arms
      | Parsetree.Pexp_try (body, handlers) ->
          iterator.expr iterator body;
          List.iter (case iterator (Some "handler")) handlers
      | Parsetree.Pexp_function (parameters, _, body) -> (
          List.iter
            (fun (parameter : Parsetree.function_param) ->
              match parameter.Parsetree.pparam_desc with
              | Parsetree.Pparam_val (_, Some default, _) ->
                  iterator.expr iterator default
              | Parsetree.Pparam_val (_, None, _) | Parsetree.Pparam_newtype _
                ->
                  ())
            parameters;
          match body with
          (* A body that is a function is not wrapped: a sequence there would
             split one curried function into two. *)
          | Parsetree.Pfunction_body
              ({ Parsetree.pexp_desc = Parsetree.Pexp_function _; _ } as inner)
            ->
              iterator.expr iterator inner
          | Parsetree.Pfunction_body body -> region iterator None body
          | Parsetree.Pfunction_cases ([ only ], _, _) ->
              case iterator None only
          | Parsetree.Pfunction_cases (arms, _, _) ->
              List.iter (case iterator (Some "case")) arms)
      | Parsetree.Pexp_sequence (first, rest) ->
          iterator.expr iterator first;
          region iterator None rest
      | Parsetree.Pexp_let (_, _, bindings, body) ->
          List.iter (iterator.value_binding iterator) bindings;
          if
            List.for_all
              (fun (binding : Parsetree.value_binding) ->
                simple binding.Parsetree.pvb_expr)
              bindings
          then iterator.expr iterator body
          else region iterator None body
      | Parsetree.Pexp_letop { Parsetree.let_; Parsetree.ands; Parsetree.body }
        ->
          List.iter
            (fun (binding : Parsetree.binding_op) ->
              iterator.expr iterator binding.Parsetree.pbop_exp)
            (let_ :: ands);
          region iterator None body
      | Parsetree.Pexp_while (condition, body) ->
          iterator.expr iterator condition;
          region iterator (Some "loop body") body
      | Parsetree.Pexp_for (_, low, high, _, body) ->
          iterator.expr iterator low;
          iterator.expr iterator high;
          region iterator (Some "loop body") body
      | Parsetree.Pexp_lazy body -> region iterator None body
      | Parsetree.Pexp_apply
          ( {
              Parsetree.pexp_desc =
                Parsetree.Pexp_ident
                  { txt = Lident (("&&" | "||") as operator); _ };
              _;
            },
            [ (Parsetree.Nolabel, left); (Parsetree.Nolabel, right) ] ) ->
          let shape, outcome =
            if String.equal operator "&&" then (Left_false, "&& left false")
            else (Left_true, "|| left true")
          in
          if (not (excluded left)) && located (extent left) then
            ignore (add (extent left) shape (Some outcome));
          iterator.expr iterator left;
          region iterator (Some (operator ^ " right")) right
      | _ -> Ast_iterator.default_iterator.expr iterator expression)
  and case iterator outcome (case : Parsetree.case) =
    Option.iter (iterator.expr iterator) case.Parsetree.pc_guard;
    region iterator outcome case.Parsetree.pc_rhs
  and region iterator outcome (expression : Parsetree.expression) =
    if excluded expression then ()
    else if not (located (extent expression)) then
      iterator.expr iterator expression
    else
      let outer = !owner in
      owner := Some (add (extent expression) Region outcome);
      iterator.expr iterator expression;
      owner := outer
  in
  let value_binding (iterator : Ast_iterator.iterator) binding =
    if not (marked binding.Parsetree.pvb_attributes) then
      Ast_iterator.default_iterator.value_binding iterator binding
  in
  (* A top-level value that is computed is a region; a function or a constant
     is not, and [let rec] accepts no sequence on its right. *)
  let structure_item (iterator : Ast_iterator.iterator) item =
    let computation ~recursive (expression : Parsetree.expression) =
      if recursive || simple expression then iterator.expr iterator expression
      else region iterator None expression
    in
    match item.Parsetree.pstr_desc with
    | Parsetree.Pstr_eval (expression, attributes) ->
        if not (marked attributes) then computation ~recursive:false expression
    | Parsetree.Pstr_value (recursive, bindings) ->
        List.iter
          (fun (binding : Parsetree.value_binding) ->
            if not (marked binding.Parsetree.pvb_attributes) then
              computation
                ~recursive:(recursive = Asttypes.Recursive)
                binding.Parsetree.pvb_expr)
          bindings
    | _ -> Ast_iterator.default_iterator.structure_item iterator item
  in
  let iterator =
    {
      Ast_iterator.default_iterator with
      expr;
      value_binding;
      structure_item;
      attribute = (fun _ _ -> ());
      attributes = (fun _ _ -> ());
    }
  in
  iterator.structure iterator structure;
  { points = List.rev !points; lines = line_regions lines }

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
        let begin_ = Buffer.length output in
        let hit () = text (Printf.sprintf "%s %d" hit point.id) in
        let inner () = emit point.span.start point.span.stop contained in
        (match point.shape with
        | Region ->
            text "(";
            hit ();
            text "; ";
            inner ();
            text ")"
        | Absent_else ->
            inner ();
            text " else (";
            hit ();
            text ")"
        | Left_false ->
            text "(if ";
            inner ();
            text " then true else (";
            hit ();
            text "; false))"
        | Left_true ->
            text "(if ";
            inner ();
            text " then (";
            hit ();
            text "; true) else false)");
        regions :=
          (point.id, { start = begin_; stop = Buffer.length output })
          :: !regions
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
