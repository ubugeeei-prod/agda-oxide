type span = { start : int; stop : int }

type kind =
  | Flip
  | Literal of string
  | Skip_call
  | Binary of { left : span; right : span; operator : string; other : string }
  | Drop_right of { left : span; right : span; conjunction : bool }

type site = {
  id : int;
  span : span;
  kind : kind;
  line : int;
  column : int;
  description : string;
}

exception Syntax_error of string

(* Each operator is replaced by its nearest neighbour, which keeps the operand
   types; the replacement resolves in the same scope as the original. *)
let neighbours =
  [
    ("<", "<=");
    ("<=", "<");
    (">", ">=");
    (">=", ">");
    ("=", "<>");
    ("<>", "=");
    ("==", "!=");
    ("!=", "==");
    ("+", "-");
    ("-", "+");
  ]

let span_of (location : Location.t) =
  { start = location.loc_start.pos_cnum; stop = location.loc_end.pos_cnum }

let marked attributes =
  List.exists
    (fun (attribute : Parsetree.attribute) ->
      String.equal attribute.attr_name.txt "no_mutation")
    attributes

let rec last_name : Longident.t -> string = function
  | Lident name -> name
  | Ldot (_, name) -> name.txt
  | Lapply (_, right) -> last_name right.txt

let parse source =
  let lexbuf = Lexing.from_string source in
  try Parse.implementation lexbuf
  with error ->
    raise
      (Syntax_error
         (Printf.sprintf "line %d: %s" lexbuf.lex_curr_p.pos_lnum
            (Printexc.to_string error)))

(* The mutation of an operator application, if it has one. *)
let binary operator left right =
  match operator with
  | "&&" | "||" ->
      Some
        ( Drop_right { left; right; conjunction = String.equal operator "&&" },
          "right operand of " ^ operator ^ " dropped" )
  | _ ->
      List.assoc_opt operator neighbours
      |> Option.map (fun other ->
             ( Binary { left; right; operator; other },
               Printf.sprintf "%s -> %s" operator other ))

(* Discovery visits an outer site before the sites inside it; a stable sort
   by position keeps that order for sites that share a start. *)
let numbered ~first found =
  List.stable_sort
    (fun left right ->
      match Int.compare left.span.start right.span.start with
      | 0 -> Int.compare right.span.stop left.span.stop
      | order -> order)
    found
  |> List.mapi (fun index site -> { site with id = first + index })

(* [assert false] has any type only while its argument is the literal. *)
let assert_false (expression : Parsetree.expression) =
  match expression.pexp_desc with
  | Pexp_assert
      { pexp_desc = Pexp_construct ({ txt = Lident "false"; _ }, None); _ } ->
      true
  | _ -> false

(* A site at an expression, numbered later by [numbered]. *)
let site (expression : Parsetree.expression) kind description =
  let location = expression.pexp_loc in
  {
    id = 0;
    span = span_of location;
    kind;
    line = location.loc_start.pos_lnum;
    column = location.loc_start.pos_cnum - location.loc_start.pos_bol;
    description;
  }

(* The mutation at an expression, if it has one. The arguments of a [create]
   or [make] function are noted in [capacities] before the traversal reaches
   them, because an integer literal there is not mutated. *)
let mutation ~capacities (expression : Parsetree.expression) =
  match expression.pexp_desc with
  | Pexp_constant { pconst_desc = Pconst_integer (text, None); _ } -> (
      match int_of_string_opt text with
      | Some value
        when (not (Hashtbl.mem capacities expression.pexp_loc.loc_start))
             && value < max_int ->
          let other = string_of_int (value + 1) in
          Some (expression, Literal other, Printf.sprintf "%s -> %s" text other)
      | _ -> None)
  | Pexp_construct ({ txt = Lident (("true" | "false") as name); _ }, None) ->
      Some (expression, Flip, name ^ " flipped")
  | Pexp_apply
      ({ pexp_desc = Pexp_ident { txt = Lident "not"; _ }; _ }, [ (Nolabel, _) ])
    ->
      Some (expression, Flip, "not removed")
  | Pexp_apply
      ( { pexp_desc = Pexp_ident { txt = Lident operator; _ }; _ },
        [ (Nolabel, left); (Nolabel, right) ] ) ->
      binary operator (span_of left.pexp_loc) (span_of right.pexp_loc)
      |> Option.map (fun (kind, description) -> (expression, kind, description))
  | Pexp_apply ({ pexp_desc = Pexp_ident { txt = name; _ }; _ }, arguments)
    when List.mem (last_name name) [ "create"; "make" ] ->
      List.iter
        (fun (_, (argument : Parsetree.expression)) ->
          Hashtbl.replace capacities argument.pexp_loc.loc_start ())
        arguments;
      None
  | Pexp_ifthenelse (condition, _, _)
    when not (marked condition.pexp_attributes) ->
      Some (condition, Flip, "condition negated")
  | Pexp_sequence (({ pexp_desc = Pexp_apply _; _ } as call), _)
    when not (marked call.pexp_attributes) ->
      Some (call, Skip_call, "call skipped")
  | _ -> None

let sites ~first source =
  let structure = parse source in
  let found = ref [] in
  let capacities = Hashtbl.create 16 in
  let expr iterator (expression : Parsetree.expression) =
    if not (assert_false expression || marked expression.pexp_attributes) then (
      (match mutation ~capacities expression with
      | Some (place, kind, description) when not place.pexp_loc.loc_ghost ->
          found := site place kind description :: !found
      | _ -> ());
      Ast_iterator.default_iterator.expr iterator expression)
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
      attribute = (fun _ _ -> ());
      attributes = (fun _ _ -> ());
    }
  in
  iterator.structure iterator structure;
  numbered ~first (List.rev !found)

type instrumented = { text : string; regions : (int * span) list }

let inside outer inner = outer.start <= inner.start && inner.stop <= outer.stop

(* Keep sites that nest: each lies wholly inside or wholly after the sites
   before it. *)
let nested sites =
  let rec go stack kept = function
    | [] -> List.rev kept
    | site :: rest -> (
        let stack =
          List.filter (fun open_ -> site.span.start < open_.stop) stack
        in
        let operands_inside =
          match site.kind with
          | Binary { left; right; _ } | Drop_right { left; right; _ } ->
              inside site.span left && inside site.span right
              && left.stop <= right.start
          | _ -> true
        in
        match stack with
        | open_ :: _ when not (inside open_ site.span) -> go stack kept rest
        | _ when not operands_inside -> go stack kept rest
        | _ -> go (site.span :: stack) (site :: kept) rest)
  in
  go [] [] sites

let prelude =
  "let __agx_mutant =\n\
  \  match Stdlib.Sys.getenv_opt \"AGX_MUTANT\" with\n\
  \  | Some text -> Stdlib.Option.value (Stdlib.int_of_string_opt text) \
   ~default:(-1)\n\
  \  | None -> -1\n\n"

type piece = Text of string | Operand of span

(* The program that replaces a site. Each operand occurs once. *)
let replacement site =
  let active =
    Text (Printf.sprintf "(Stdlib.Int.equal __agx_mutant %d)" site.id)
  in
  let whole = Operand site.span in
  match site.kind with
  | Flip ->
      (* A polymorphic comparison can narrow the condition's inferred OxCaml
         mode, even when the operands both have type bool. *)
      [
        Text "(Stdlib.not (Stdlib.Bool.equal ";
        whole;
        Text " ";
        active;
        Text "))";
      ]
  | Literal other ->
      [
        Text "(if ";
        active;
        Text (Printf.sprintf " then (%s) else " other);
        whole;
        Text ")";
      ]
  | Skip_call ->
      [ Text "(if Stdlib.not "; active; Text " then "; whole; Text ")" ]
  | Binary { left; right; operator; other } ->
      [
        Text "(let __agx_right = ";
        Operand right;
        Text " in let __agx_left = ";
        Operand left;
        Text " in if ";
        active;
        Text
          (Printf.sprintf
             " then __agx_left %s __agx_right else __agx_left %s __agx_right)"
             other operator);
      ]
  | Drop_right { left; right; conjunction = true } ->
      [
        Text "(if ";
        Operand left;
        Text " then ";
        Operand right;
        Text " || ";
        active;
        Text " else false)";
      ]
  | Drop_right { left; right; conjunction = false } ->
      [
        Text "(if ";
        Operand left;
        Text " then true else ";
        Operand right;
        Text " && Stdlib.not ";
        active;
        Text ")";
      ]

let instrument source sites =
  match nested sites with
  | [] -> { text = source; regions = [] }
  | sites ->
      (* The switch is defined on the line of the first structure item, before
         any code that may use it. Sites exist, so the source parses. *)
      let line_start =
        match Parse.implementation (Lexing.from_string source) with
        | item :: _ -> item.pstr_loc.loc_start.pos_bol
        | [] -> 0
      in
      let output = Buffer.create (2 * String.length source) in
      let regions = ref [] in
      let copy start stop =
        Buffer.add_substring output source start (stop - start)
      in
      let rec emit start stop sites =
        let rec loop cursor = function
          | [] -> copy cursor stop
          | site :: rest when site.span.start < cursor -> loop cursor rest
          | site :: rest ->
              copy cursor site.span.start;
              let contained, after =
                List.partition
                  (fun other -> other.span.start < site.span.stop)
                  rest
              in
              wrap site contained;
              loop site.span.stop after
        in
        loop start sites
      and wrap site contained =
        let start = Buffer.length output in
        List.iter
          (function
            | Text text -> Buffer.add_string output text
            | Operand span ->
                Buffer.add_char output '(';
                emit span.start span.stop
                  (List.filter (fun inner -> inside span inner.span) contained);
                Buffer.add_char output ')')
          (replacement site);
        regions := (site.id, { start; stop = Buffer.length output }) :: !regions
      in
      copy 0 line_start;
      Buffer.add_string output prelude;
      emit line_start (String.length source) sites;
      { text = Buffer.contents output; regions = !regions }
