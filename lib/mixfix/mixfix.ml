include Notation

exception Resource_exhausted
exception No_parse

(* A monomorphic test: polymorphic equality on [side] calls the runtime. *)
let same_side found side =
  match (found, side) with
  | Before, Before | After, After -> true
  | Within found, Within side -> found = side
  | (Before | After | Within _), _ -> false

(* The outcome of parsing an expression from one token, with the furthest
   failure and whether it met a delimiter collision. *)
type 'atom outcome =
  | Parsed of 'atom tree * int * int * bool
  | Failed of int * bool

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
let resolve_plain ~max_steps (tokens : 'atom token array) =
  let count = Array.length tokens in
  let furthest = ref 0 in
  let remaining = ref max_steps in
  let delimiter_collision = ref false in
  let nested_before = ref 0 in
  let fail position =
    if position > !furthest then furthest := position;
    raise No_parse
  in
  (* Backtracking over candidates is bounded: every attempt costs a step. *)
  let spend () =
    if !remaining = 0 then raise Resource_exhausted;
    decr remaining
  in
  let named (notation : notation) candidates =
    List.exists
      (fun (candidate : notation) -> candidate.name = notation.name)
      candidates
  in
  let qualified_part position =
    match tokens.(position) with
    | Qualified_part _ | Qualified_opening _ -> true
    | _ -> false
  in
  (* A qualified first part selects the notation. Its following parts
     are plain delimiters even when they do not name a visible operator. *)
  let part_is ~qualified position (notation : notation) index =
    position < count
    &&
    match tokens.(position) with
    | Part (_, spelling, candidates) ->
        spelling = notation.parts.(index)
        && ((qualified && index > 0) || named notation candidates)
    | Qualified_part (_, spelling, candidates) ->
        index = 0
        && spelling = notation.parts.(index)
        && named notation candidates
    | Atom _ | Qualified_opening _ | Opening _ | Joined _ -> false
  in
  (* Is it that part written with the hole on [side] left open? *)
  let opening_is position side (notation : notation) index =
    position < count
    &&
    match tokens.(position) with
    | Qualified_opening (_, spelling, candidates) ->
        side = Before && index = 0
        && spelling = notation.parts.(0)
        && named notation candidates
    | Opening (found, _, spelling, candidates) ->
        same_side found side
        && spelling = notation.parts.(index)
        && named notation candidates
    | Atom _ | Part _ | Qualified_part _ | Joined _ -> false
  in
  let longest_first candidates =
    List.stable_sort
      (fun (left : notation) (right : notation) ->
        compare (Array.length right.parts) (Array.length left.parts))
      candidates
  in
  (* Operators whose first part is the plain token at [position]. *)
  let starting position select =
    if position >= count then []
    else
      match tokens.(position) with
      | Part (_, _, candidates) | Qualified_part (_, _, candidates) ->
          longest_first
            (List.filter
               (fun notation ->
                 select notation && part_is ~qualified:false position notation 0)
               candidates)
      | Atom _ | Qualified_opening _ | Opening _ | Joined _ -> []
  in
  (* Operators whose first part is the token at [position] with the hole on
     [side] of it left open. *)
  let opened position side select =
    if position >= count then []
    else
      match tokens.(position) with
      | Qualified_opening (_, _, candidates) | Opening (_, _, _, candidates) ->
          longest_first
            (List.filter
               (fun notation ->
                 select notation && opening_is position side notation 0)
               candidates)
      | Atom _ | Part _ | Qualified_part _ | Joined _ -> []
  in
  let origin position =
    match tokens.(position) with
    | Part (atom, _, _)
    | Qualified_part (atom, _, _)
    | Qualified_opening (atom, _, _)
    | Atom atom
    | Opening (_, atom, _, _)
    | Joined (atom, _, _) ->
        atom
  in
  let rec first_success position = function
    | [] -> fail position
    | attempt :: rest -> (
        spend ();
        match attempt () with
        | result -> result
        | exception No_parse -> first_success position rest)
  in
  (* [stop] is the name part that the enclosing operator is waiting for.
     Compare spellings directly: this runs at every token of every attempt. *)
  let stops stop position =
    match stop with
    | None -> false
    | Some stop -> (
        position < count
        &&
        match tokens.(position) with
        | Part (_, spelling, _) | Opening (After, _, spelling, _) ->
            String.equal spelling stop
        | Atom _ | Qualified_part _ | Qualified_opening _
        | Opening ((Before | Within _), _, _, _)
        | Joined _ ->
            false)
  in
  let delimiter_boundary position =
    match tokens.(position) with
    | Part (_, spelling, candidates)
      when List.exists
             (fun (notation : notation) ->
               notation.leading
               && Array.length notation.parts > 1
               && notation.parts.(0) = spelling)
             candidates ->
        delimiter_collision := true;
        position >= !nested_before
    | _ -> true
  in
  let level (notation : notation) = notation.fixity.level in
  (* In [begin a = b by p], the tighter [_=_] in the operand of
     [begin_] would strand [by]. Leave [=] for the enclosing level's
     [_=_by_] when the next token can only be a delimiter. The same
     problem occurs earlier in [begin a = b ∨ c by p] when [_=_] and
     [_∨_] cannot associate. If the remaining token names only tighter
     one-part infixes, no enclosing level can consume it. *)
  let strands_part ~stop floor position next =
    match tokens.(position) with
    | Part (_, first, (_ :: _ :: _ as alternatives))
    | Qualified_part (_, first, (_ :: _ :: _ as alternatives)) -> (
        next < count
        && (not (stops stop next))
        &&
        match tokens.(next) with
        | Part (_, spelling, (op :: _ as candidates))
          when Array.length op.parts = 1
               && List.for_all
                    (fun (op : notation) ->
                      spend ();
                      op.leading && op.trailing
                      && Array.length op.parts = 1
                      && op.parts.(0) = spelling
                      && level op > floor)
                    candidates ->
            List.exists
              (fun (op : notation) ->
                spend ();
                op.leading
                && level op <= floor
                && Array.length op.parts > 1
                && op.parts.(0) = first)
              alternatives
        | Part (_, spelling, candidates) ->
            List.exists
              (fun (op : notation) ->
                spend ();
                op.leading
                && level op <= floor
                && Array.length op.parts > 1
                && op.parts.(1) = spelling
                && part_is ~qualified:false position op 0)
              candidates
            && List.for_all
                 (fun (op : notation) ->
                   spend ();
                   op.parts.(0) <> spelling)
                 candidates
        | _ -> false)
    | _ -> false
  in
  (* Backtracking parses the same hole from the same token again, for example
     at every step of a reasoning chain whose operators share a first part.
     The outcome depends only on the token, the floor, the awaited part, and
     the pass, so each pass remembers it. A repeated attempt replays the
     furthest failure and the delimiter collision it observed, and costs one
     step. *)
  let outcomes = Hashtbl.create 64 in
  (* An expression of a level above [floor]. *)
  let rec expression ~stop floor position =
    let key = (position, floor, stop) in
    match Hashtbl.find_opt outcomes key with
    | Some outcome -> (
        spend ();
        match outcome with
        | Parsed (tree, next, reached, collision) ->
            if reached > !furthest then furthest := reached;
            if collision then delimiter_collision := true;
            (tree, next)
        | Failed (reached, collision) ->
            if collision then delimiter_collision := true;
            fail reached)
    | None -> (
        let outer_furthest = !furthest in
        let outer_collision = !delimiter_collision in
        furthest := 0;
        delimiter_collision := false;
        let restore () =
          let reached = !furthest and collision = !delimiter_collision in
          if outer_furthest > reached then furthest := outer_furthest;
          if outer_collision then delimiter_collision := true;
          (reached, collision)
        in
        match
          let tree, reached, next = start ~stop floor position in
          continue ~root:(position = 0) ~stop floor tree reached false next
        with
        | tree, next ->
            let reached, collision = restore () in
            Hashtbl.replace outcomes key
              (Parsed (tree, next, reached, collision));
            (tree, next)
        | exception No_parse ->
            let reached, collision = restore () in
            Hashtbl.replace outcomes key (Failed (reached, collision));
            raise No_parse
        | exception error ->
            ignore (restore ());
            raise error)
  (* [tree] is complete at level [reached]. [chain] says that it is a
     left-associative form at that level, which may go on. A following
     operator takes it as its first operand if the operator is looser, or
     continues the chain. *)
  and continue ~root ~stop floor tree reached chain position =
    let at_delimiter = stops stop position in
    if position >= count || (at_delimiter && delimiter_boundary position) then
      (tree, position)
    else
      let admitted (notation : notation) =
        notation.leading
        && ((not at_delimiter) || Array.length notation.parts > 1)
        && level notation > floor
        && (level notation < reached || (chain && level notation = reached))
      in
      let plain =
        List.map
          (fun (notation : notation) () ->
            let arguments, next, open_ =
              parts ~qualified:(qualified_part position) notation 1
                (position + 1) []
            in
            let here = level notation in
            let extended = here = reached in
            if open_ then
              (* The last hole is left open: a postfix operator. *)
              continue ~root ~stop floor
                (Section
                   ( After,
                     notation.name,
                     origin position,
                     tree :: List.rev arguments ))
                here true next
            else if not notation.trailing then
              continue ~root ~stop floor
                (Operator
                   (notation.name, origin position, tree :: List.rev arguments))
                here true next
            else
              let finish right next chain =
                (* A looser infix can extend this form before the
                   delimiter becomes visible. Inspect the first token
                   that the whole continuation could not consume. *)
                let result =
                  continue ~root ~stop floor
                    (Operator
                       ( notation.name,
                         origin position,
                         tree :: List.rev_append arguments [ right ] ))
                    here chain next
                in
                if
                  Array.length notation.parts = 1
                  && strands_part ~stop floor position (snd result)
                then fail (snd result);
                result
              in
              match notation.fixity.associativity with
              | Left ->
                  let right, next = expression ~stop here next in
                  finish right next true
              | Non ->
                  if extended then fail position;
                  let right, next = expression ~stop here next in
                  finish right next false
              | Right ->
                  if extended then fail position;
                  let right, next = right_form ~stop here next in
                  finish right next false)
          (starting position admitted)
      in
      (* [e ∙_]: an operator of one part with its last hole left open. *)
      let sectioned =
        List.map
          (fun (notation : notation) () ->
            continue ~root ~stop floor
              (Section (After, notation.name, origin position, [ tree ]))
              (level notation) true (position + 1))
          (opened position After (fun notation ->
               admitted notation && notation.trailing
               && Array.length notation.parts = 1))
      in
      (* Only an application consumes an atom, and an application never
         follows a complete operator form. A form that stops before an atom
         cannot be completed, so the next candidate is tried: in [x + y],
         a postfix [_+] would leave [y] behind where the infix [_+_] takes
         it. *)
      let ends (tree, next) =
        (* A nested operator starting on the awaited part must leave room
           for the enclosing delimiter, even when both spellings coincide. *)
        if at_delimiter && next = count then fail next;
        (* In the collision retry a longer notation can still strand
           a delimiter of a different operator. At the root only, no
           enclosing expression could ever consume that suffix. *)
        if root && !nested_before > 0 && next < count then fail next;
        if next < count then
          match tokens.(next) with
          | Atom _ -> fail next
          | Part _ | Qualified_part _ | Qualified_opening _ | Opening _
          | Joined _ ->
              (tree, next)
        else (tree, next)
      in
      let complete attempt () = ends (attempt ()) in
      match List.map complete (plain @ sectioned) with
      | [] -> (tree, position)
      | attempts -> (
          match first_success position attempts with
          | result -> result
          | exception No_parse -> (tree, position))
  (* The rest of an operator after its part [index - 1]: the inner holes and
     parts, in reverse, the position after the last part, and whether that
     part was written with its hole left open. *)
  and parts ~qualified (notation : notation) index position arguments =
    (* Leave a longer expression to the normal hole parser so the syntax
       elaborator can report that it is not a binder name. *)
    let binding =
      index < Array.length notation.binder_before
      && notation.binder_before.(index)
      && position < count
      && (notation.parts.(index) = " "
         || part_is ~qualified (position + 1) notation index)
    in
    if index = Array.length notation.parts then (arguments, position, false)
    else if
      binding
      || Array.length notation.adjacent > 0
         && (notation.parts.(index) = " " || notation.parts.(index - 1) = " ")
    then (
      spend ();
      if position >= count then fail position;
      let argument =
        match tokens.(position) with
        | Atom atom -> atom
        | _ when binding -> origin position
        | _ -> fail position
      in
      let next = position + 1 in
      let arguments = Leaf argument :: arguments in
      if notation.parts.(index) = " " then
        parts ~qualified notation (index + 1) next arguments
      else if part_is ~qualified next notation index then
        parts ~qualified notation (index + 1) (next + 1) arguments
      else fail next)
    else if Array.length notation.adjacent > 0 && notation.adjacent.(index) then (
      spend ();
      if part_is ~qualified position notation index then
        parts ~qualified notation (index + 1) (position + 1) arguments
      else if
        index + 1 = Array.length notation.parts
        && notation.trailing
        && opening_is position After notation index
      then (arguments, position + 1, true)
      else fail position)
    else
      let last = index = Array.length notation.parts - 1 in
      (* Prefer ending the hole at the awaited part; fall back to letting the
         hole's expression consume a token with the same spelling. *)
      let attempt awaited () =
        let argument, next = expression ~stop:awaited neg_infinity position in
        if part_is ~qualified next notation index then
          parts ~qualified notation (index + 1) (next + 1)
            (argument :: arguments)
        else if
          last && notation.trailing && opening_is next After notation index
        then (argument :: arguments, next + 1, true)
        else fail next
      in
      first_success position
        [ attempt (Some notation.parts.(index)); attempt None ]
  (* What follows a prefix or a right-associative operator of [here]: more of
     the same, then a tighter expression. *)
  and right_form ~stop here position =
    if position >= count || stops stop position then fail position
    else
      let prefixes = prefix_forms ~stop (fun found -> found = here) position in
      let tighter () =
        let left, next = expression ~stop here position in
        let infixes =
          List.map
            (fun (notation : notation) () ->
              let arguments, after, open_ =
                parts ~qualified:(qualified_part next) notation 1 (next + 1) []
              in
              if open_ then fail next;
              let right, after = right_form ~stop here after in
              ( Operator
                  ( notation.name,
                    origin next,
                    left :: List.rev_append arguments [ right ] ),
                after ))
            (if next >= count || stops stop next then []
             else
               starting next (fun notation ->
                   notation.leading && notation.trailing
                   && notation.fixity.associativity = Right
                   && level notation = here))
        in
        match infixes with
        | [] -> (left, next)
        | attempts -> (
            match first_success next attempts with
            | result -> result
            | exception No_parse -> (left, next))
      in
      (* A same-level prefix in [x ^ M.+ m +-[1+ n ]] strands the
         delimiter of a closed form. Let the tighter expression try it
         unless an enclosing hole or an infix can consume that part. *)
      let prefix attempt () =
        let tree, _, next = attempt () in
        (if next < count && not (stops stop next) then
           match tokens.(next) with
           | Part (_, spelling, candidates)
             when List.for_all
                    (fun (op : notation) ->
                      spend ();
                      not (op.leading && op.parts.(0) = spelling))
                    candidates ->
               fail next
           | _ -> ());
        (tree, next)
      in
      first_success position (List.map prefix prefixes @ [ tighter ])
  (* Prefix operators, and operators whose first hole is left open, that
     begin at [position] and whose level [fits]. *)
  and prefix_forms ~stop fits position =
    let build node (notation : notation) () =
      let arguments, next, open_ =
        parts ~qualified:(qualified_part position) notation 1 (position + 1) []
      in
      if open_ then fail position;
      let here = level notation in
      let operand, next = right_form ~stop here next in
      (node notation (List.rev_append arguments [ operand ]), here, next)
    in
    List.map
      (build (fun notation arguments ->
           Operator (notation.name, origin position, arguments)))
      (starting position (fun notation ->
           (not notation.leading) && notation.trailing && fits (level notation)))
    @ List.map
        (build (fun notation arguments ->
             Section (Before, notation.name, origin position, arguments)))
        (opened position Before (fun notation ->
             notation.leading && notation.trailing && fits (level notation)))
  (* A prefix form of a level above [floor], or an application. *)
  and start ~stop floor position =
    spend ();
    if position >= count || stops stop position then fail position
    else
      match tokens.(position) with
      | Atom atom ->
          let tree, next = application ~stop (Leaf atom) (position + 1) in
          (tree, infinity, next)
      | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _
        -> (
          match closed position with
          | head, next ->
              let tree, next = application ~stop head next in
              (tree, infinity, next)
          | exception No_parse ->
              first_success position
                (prefix_forms ~stop (fun found -> found > floor) position))
  (* An operator with no outer hole, or with its outer holes left open: an
     atom of an application. *)
  and closed position =
    let build node select candidates =
      List.map
        (fun (notation : notation) () ->
          let arguments, next, open_ =
            parts ~qualified:(qualified_part position) notation 1 (position + 1)
              []
          in
          if open_ <> select then fail position;
          (node notation (List.rev arguments), next))
        candidates
    in
    let candidates =
      match tokens.(position) with
      | Opening (Before, _, _, _) | Qualified_opening _ ->
          List.map
            (fun (notation : notation) () ->
              let arguments, next, open_ =
                parts ~qualified:(qualified_part position) notation 1
                  (position + 1) []
              in
              if open_ <> notation.trailing then fail position;
              let arguments = List.rev arguments in
              let left = origin position in
              let tree =
                if open_ then
                  Section_ends
                    (notation.name, left, origin (next - 1), arguments)
                else Section (Before, notation.name, left, arguments)
              in
              (tree, next))
            (opened position Before (fun notation -> notation.leading))
      | _ ->
          build
            (fun notation arguments ->
              Operator (notation.name, origin position, arguments))
            false
            (starting position (fun notation ->
                 (not notation.leading) && not notation.trailing))
          @ build
              (fun notation arguments ->
                Section (After, notation.name, origin position, arguments))
              true
              (starting position (fun notation ->
                   (not notation.leading) && notation.trailing))
    in
    first_success position candidates
  and application ~stop head position =
    let arguments = ref [] in
    let position = ref position in
    let running = ref true in
    while !running && !position < count && not (stops stop !position) do
      match tokens.(!position) with
      | Atom atom ->
          arguments := Leaf atom :: !arguments;
          incr position
      | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _
        -> (
          match closed !position with
          | argument, next ->
              arguments := argument :: !arguments;
              position := next
          | exception No_parse -> running := false)
    done;
    if !arguments = [] then (head, !position)
    else (Apply (head, List.rev !arguments), !position)
  in
  (* For a chain of one non-associative ternary notation with identical
     parts, only the middle hole admits another occurrence. Pair the
     delimiters from the outside in, ignoring application widths. The
     second half must close holes. Keep the general retry for mixed input. *)
  let closing_suffix () =
    let rec inward name left right =
      spend ();
      if left > right then left
      else
        match (tokens.(left), tokens.(right)) with
        | Atom _, _ -> inward name (left + 1) right
        | _, Atom _ -> inward name left (right - 1)
        | Part (_, a, [ op ]), Part (_, b, [ other ])
          when left < right && op.leading && op.trailing
               && op.fixity.associativity = Non
               && Array.length op.parts = 2
               && Array.length op.adjacent = 0
               && a = op.parts.(0)
               && a = op.parts.(1)
               && b = a && other.name = op.name && other.fixity = op.fixity
               && (name = "" || name = op.name) ->
            inward op.name (left + 1) (right - 1)
        | _ -> count
    in
    inward "" 0 (count - 1)
  in
  let parse () =
    match expression ~stop:None neg_infinity 0 with
    | tree, position when position = count -> Ok tree
    | _, position -> Error (min (count - 1) (max position !furthest))
    | exception No_parse -> Error (min (count - 1) !furthest)
  in
  match parse () with
  | Error _ when !delimiter_collision ->
      (* The first parse cut a hole short at a name part that can also
         continue it. Try that reading with the original step budget. *)
      nested_before := closing_suffix ();
      Hashtbl.reset outcomes;
      parse ()
  | result -> result

(* Every token is an atom. Build the arguments from right to left so the
   application already owns its final list when it leaves the loop. *)
let resolve_atoms tokens =
  let leaf index =
    match tokens.(index) with
    | Atom atom -> Leaf atom
    | Part _ | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _ ->
        assert false
  in
  match Array.length tokens with
  | 0 -> Error (-1)
  | 1 -> Ok (leaf 0)
  | count ->
      let mutable arguments = [] in
      for index = count - 1 downto 1 do
        arguments <- leaf index :: arguments
      done;
      Ok (Apply (leaf 0, arguments))

let resolve ?(max_steps = 1_000_000) (tokens : 'atom token array) =
  if max_steps < 0 then invalid_arg "Mixfix.resolve: negative limit";
  if max_steps = 0 then raise Resource_exhausted;
  if Array.for_all (function Atom _ -> true | _ -> false) tokens then
    resolve_atoms tokens
  else if not (Array.exists (function Joined _ -> true | _ -> false) tokens)
  then resolve_plain ~max_steps tokens
  else Joined.resolve ~resolve_plain ~max_steps tokens
