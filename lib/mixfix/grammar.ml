(* The grammar of Danielsson and Norell. At a precedence level an expression
   is one of three forms, where "tighter" is an expression of a strictly
   higher level or an application:

     tighter op tighter                       op not associative
     (prefix | tighter op)* tighter           op right-associative
     tighter (postfix | op tighter)*          op left-associative

   Prefix and postfix operators of the level belong to the right and the left
   form whatever associativity they declare. A section is the prefix or
   postfix operator that remains when an outer hole is left open. Inner holes
   take any expression. Candidates that share a first part are tried longest
   first, then in scope order. *)

type notation = Notation.notation

let fail, spend, first_success = Cursor.(fail, spend, first_success)
let level, origin, stops = Cursor.(level, origin, stops)
let starting, opened = Cursor.(starting, opened)

(* The hole that an expression fills. *)
type hole = {
  root : bool;  (** Whether the expression starts at the first token. *)
  stop : string option;  (** The part that the enclosing operator awaits. *)
  floor : float;  (** Every operator must be tighter than this. *)
}

(* An expression read so far, which a looser operator can take as its first
   operand. *)
type 'atom form = {
  tree : 'atom Notation.tree;
  reached : float;  (** Its level, infinite for an application. *)
  chain : bool;
      (** Whether it is a left-associative form, which may go on at its own
          level. *)
  next : int;
}

(* An operator after its first part. *)
type 'atom rest = {
  arguments : 'atom Notation.tree list;  (** The inner holes, in reverse. *)
  after : int;
  left_open : bool;  (** Whether the last part leaves its hole open. *)
}

(* An expression of a level above [floor]. *)
let rec expression (c : _ Cursor.t) ~stop floor position =
  Cursor.memoize c (position, floor, stop) (fun () ->
      start c { root = position = 0; stop; floor } position)

(* {1 Operands} *)

(* A prefix form of a level above the floor, or an application, and what
   continues it. *)
and start (c : _ Cursor.t) hole position =
  spend c;
  if position >= c.count || stops c hole.stop position then fail c position
  else
    let extend_application head next =
      let tree, next = application c ~stop:hole.stop head next in
      continue c hole { tree; reached = infinity; chain = false; next }
    in
    match c.tokens.(position) with
    | Atom atom -> extend_application (Notation.Leaf atom) (position + 1)
    | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _
      -> (
        try
          let head, next = closed c position in
          let result, next = extend_application head next in
          (* In [⟦ a ⟧ b + c ↘ d], only the continuation exposes ↘. *)
          if next < c.count && Cursor.prefix_tail c position next then
            Cursor.check_suffix c hole.stop next;
          (result, next)
        with Cursor.No_parse ->
          prefix_forms c ~stop:hole.stop
            (fun found -> found > hole.floor)
            position
          |> first_success c position |> continue c hole)

and application c ~stop head position =
  match arguments c ~stop [] position with
  | [], next -> (head, next)
  | found, next -> (Notation.Apply (head, List.rev found), next)

and arguments (c : _ Cursor.t) ~stop found position =
  if
    position < c.count
    && ((not (stops c stop position))
       || (c.nested_closed && Cursor.opens_closed c position))
  then
    match c.tokens.(position) with
    | Atom atom -> arguments c ~stop (Notation.Leaf atom :: found) (position + 1)
    | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _
      -> (
        match closed c position with
        | argument, next -> arguments c ~stop (argument :: found) next
        | exception Cursor.No_parse -> (found, position))
  else (found, position)

(* An operator with no outer hole, or with its outer holes left open: an
   atom of an application. *)
and closed (c : _ Cursor.t) position =
  let read (notation : notation) () =
    let { arguments; after; left_open } = first_part c notation position in
    if left_open <> notation.trailing then fail c position;
    let name = notation.name and arguments = List.rev arguments in
    let first = origin c position in
    let tree =
      match (notation.leading, notation.trailing) with
      | false, false -> Notation.Operator (name, first, arguments)
      | false, true -> Notation.Section (After, name, first, arguments)
      | true, false -> Notation.Section (Before, name, first, arguments)
      | true, true ->
          Notation.Section_ends (name, first, origin c (after - 1), arguments)
    in
    (tree, after)
  in
  let candidates =
    match c.tokens.(position) with
    | Opening _ | Qualified_opening _ ->
        opened c position Before (fun notation -> notation.leading)
    | _ ->
        let without_leading ~trailing =
          starting c position (fun notation ->
              (not notation.leading) && notation.trailing = trailing)
        in
        without_leading ~trailing:false @ without_leading ~trailing:true
  in
  first_success c position (List.map read candidates)

(* {1 The parts of an operator} *)

(* The operator whose first part is the token at [position]. *)
and first_part c notation position =
  let qualified = Cursor.is_qualified c position in
  inner_holes c ~qualified notation 1 (position + 1) []

(* The rest of an operator after its part [index - 1]. *)
and inner_holes (c : _ Cursor.t) ~qualified (notation : notation) index position
    arguments =
  let { Notation.parts; adjacent; binder_before; _ } = notation in
  let has_adjacent = Array.length adjacent > 0 in
  if index = Array.length parts then
    { arguments; after = position; left_open = false }
  else
    (* Leave a longer expression to the normal hole parser so the syntax
       elaborator can report that it is not a binder name. *)
    let binding =
      index < Array.length binder_before
      && binder_before.(index) && position < c.count
      && (parts.(index) = " "
         || Cursor.part_is c ~qualified (position + 1) notation index)
    in
    let single_atom =
      binding
      || (has_adjacent && (parts.(index) = " " || parts.(index - 1) = " "))
    in
    if single_atom then (
      spend c;
      if position >= c.count then fail c position;
      let argument =
        match c.tokens.(position) with
        | Atom atom -> atom
        | _ when binding -> origin c position
        | _ -> fail c position
      in
      let next = position + 1 in
      let arguments = Notation.Leaf argument :: arguments in
      if parts.(index) = " " then
        inner_holes c ~qualified notation (index + 1) next arguments
      else if Cursor.part_is c ~qualified next notation index then
        inner_holes c ~qualified notation (index + 1) (next + 1) arguments
      else fail c next)
    else if has_adjacent && adjacent.(index) then (
      spend c;
      next_part c ~qualified notation index position arguments)
    else
      (* Prefer ending the hole at the awaited part; fall back to letting the
         hole's expression consume a token with the same spelling. *)
      let attempt stop () =
        let argument, next = expression c ~stop neg_infinity position in
        next_part c ~qualified notation index next (argument :: arguments)
      in
      first_success c position [ attempt (Some parts.(index)); attempt None ]

(* The part [index] at [position], possibly with the last hole open. *)
and next_part c ~qualified (notation : notation) index position arguments =
  let next = position + 1 in
  if Cursor.part_is c ~qualified position notation index then
    inner_holes c ~qualified notation (index + 1) next arguments
  else if
    index = Array.length notation.parts - 1
    && notation.trailing
    && Cursor.opening_is c ~qualified position After notation index
  then { arguments; after = next; left_open = true }
  else fail c position

(* {1 The right form} *)

(* What follows a prefix or a right-associative operator of [here]: more of
   the same, then a tighter expression. *)
and right_form (c : _ Cursor.t) ~stop here position =
  if position >= c.count || stops c stop position then fail c position
  else
    (* A same-level prefix in [x ^ M.+ m +-[1+ n ]] strands the
       delimiter of a closed form. Let the tighter expression try it
       unless an enclosing hole or an infix can consume that part. *)
    let prefix attempt () =
      let { tree; next; _ } = attempt () in
      Cursor.check_suffix c stop next;
      (tree, next)
    in
    let prefixes = prefix_forms c ~stop (fun found -> found = here) position in
    first_success c position
      (List.map prefix prefixes
      @ [ (fun () -> tighter_then_infix c ~stop here position) ])

and tighter_then_infix (c : _ Cursor.t) ~stop here position =
  let left, next = expression c ~stop here position in
  let extend (notation : notation) () =
    let { arguments; after; left_open } = first_part c notation next in
    if left_open then fail c next;
    let right, after = right_form c ~stop here after in
    let arguments = left :: List.rev_append arguments [ right ] in
    (Notation.Operator (notation.name, origin c next, arguments), after)
  in
  let infixes =
    if next >= c.count || stops c stop next then []
    else
      starting c next (fun notation ->
          notation.leading && notation.trailing
          && notation.fixity.associativity = Right
          && level notation = here)
  in
  longest_or c (left, next) next (List.map extend infixes)

(* The first attempt that succeeds, or what was read without them. *)
and longest_or :
    'atom 'result.
    'atom Cursor.t -> 'result -> int -> (unit -> 'result) list -> 'result =
 fun c otherwise position attempts ->
  match attempts with
  | [] -> otherwise
  | attempts -> (
      match first_success c position attempts with
      | result -> result
      | exception Cursor.No_parse -> otherwise)

(* Prefix operators, and operators whose first hole is left open, that
   begin at [position] and whose level [fits]. *)
and prefix_forms c ~stop fits position =
  let read node (notation : notation) () =
    let { arguments; after; left_open } = first_part c notation position in
    if left_open then fail c position;
    let reached = level notation in
    let operand, next = right_form c ~stop reached after in
    let arguments = List.rev_append arguments [ operand ] in
    let tree = node notation.name (origin c position) arguments in
    { tree; reached; chain = false; next }
  in
  let operator name origin arguments =
    Notation.Operator (name, origin, arguments)
  and section name origin arguments =
    Notation.Section (Before, name, origin, arguments)
  in
  List.map (read operator)
    (starting c position (fun notation ->
         (not notation.leading) && notation.trailing && fits (level notation)))
  @ List.map (read section)
      (opened c position Before (fun notation ->
           notation.leading && notation.trailing && fits (level notation)))

(* {1 Continuations} *)

(* A following operator takes [form] as its first operand if the operator is
   looser, or continues its chain. *)
and continue (c : _ Cursor.t) hole form =
  let position = form.next in
  let at_delimiter = stops c hole.stop position in
  if position >= c.count || (at_delimiter && Cursor.ends_hole c position) then
    (form.tree, position)
  else
    let admitted (notation : notation) =
      let level = level notation in
      notation.leading
      && ((not at_delimiter) || Array.length notation.parts > 1)
      && level > hole.floor
      && (level < form.reached || (form.chain && level = form.reached))
    in
    let complete attempt notation () =
      let result, next = attempt c hole form notation in
      check_end c hole ~at_delimiter next;
      (result, next)
    in
    let operators = starting c position admitted in
    let sections =
      opened c position After (fun notation ->
          admitted notation && notation.trailing
          && Array.length notation.parts = 1)
    in
    longest_or c (form.tree, position) position
      (List.map (complete continue_operator) operators
      @ List.map (complete continue_section) sections)

(* Only an application consumes an atom, and an application never follows a
   complete operator form. A form that stops before an atom cannot be
   completed, so the next candidate is tried: in [x + y], a postfix [_+]
   would leave [y] behind where the infix [_+_] takes it. *)
and check_end :
    'atom. 'atom Cursor.t -> hole -> at_delimiter:bool -> int -> unit =
 fun c hole ~at_delimiter next ->
  (* A nested operator starting on the awaited part must leave room
     for the enclosing delimiter, even when both spellings coincide. *)
  if at_delimiter && next = c.count then fail c next;
  (* In the collision retry a longer notation can still strand
     a delimiter of a different operator. At the root only, no
     enclosing expression could ever consume that suffix. *)
  if hole.root && c.nested_before > 0 && next < c.count then fail c next;
  if next < c.count then
    match c.tokens.(next) with
    | Atom _ -> fail c next
    | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _ ->
        ()

(* [e ∙_]: an operator of one part with its last hole left open. *)
and continue_section c hole form (notation : notation) =
  let position = form.next in
  continue c hole
    {
      tree =
        Notation.Section (After, notation.name, origin c position, [ form.tree ]);
      reached = level notation;
      chain = true;
      next = position + 1;
    }

and continue_operator c hole form (notation : notation) =
  let { stop; floor; _ } = hole and position = form.next in
  let { arguments; after; left_open } = first_part c notation position in
  let name = notation.name and first = origin c position in
  let reached = level notation in
  let extended = reached = form.reached in
  if left_open then
    (* The last hole is left open: a postfix operator. *)
    let arguments = form.tree :: List.rev arguments in
    let tree = Notation.Section (After, name, first, arguments) in
    continue c hole { tree; reached; chain = true; next = after }
  else if not notation.trailing then
    let arguments = form.tree :: List.rev arguments in
    let tree = Notation.Operator (name, first, arguments) in
    continue c hole { tree; reached; chain = true; next = after }
  else
    let finish (right, next) ~chain =
      let arguments = form.tree :: List.rev_append arguments [ right ] in
      let tree = Notation.Operator (name, first, arguments) in
      let result, next = continue c hole { tree; reached; chain; next } in
      (* A looser infix can extend this form before the delimiter becomes
         visible. Inspect the first token that the whole continuation could
         not consume. *)
      if
        Array.length notation.parts = 1
        && Cursor.strands_part c ~stop ~floor position next
      then fail c next;
      (result, next)
    in
    match notation.fixity.associativity with
    | Left -> finish (expression c ~stop reached after) ~chain:true
    | (Non | Right) when extended -> fail c position
    | Non -> finish (expression c ~stop reached after) ~chain:false
    | Right -> finish (right_form c ~stop reached after) ~chain:false

let parse c =
  match expression c ~stop:None neg_infinity 0 with
  | tree, position when position = c.count -> Ok tree
  | _, position -> Error (min (c.count - 1) (max position c.furthest))
  | exception Cursor.No_parse -> Error (min (c.count - 1) c.furthest)
