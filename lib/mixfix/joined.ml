(* A [Joined] token is consecutive parts around holes that are left open, and
   an empty piece at either end opens the outer hole on that side. Each
   inner hole is filled with the token's own atom, which marks it. The sequence is
   resolved as if it had been written out; and the operator that holds marked
   atoms as arguments becomes a section with those holes open. *)
let resolve ~resolve_plain ~max_steps (tokens : 'atom Notation.token array) =
  let expanded = ref [] in
  let positions = ref [] in
  let marks = ref [] in
  Array.iteri
    (fun position token ->
      match token with
      | Notation.Joined (atom, pieces, candidates) ->
          (* A leading hole starts a section even in argument position.
             A dummy operand there could be consumed by a preceding call
             or compete with an enclosing infix at the same precedence. *)
          let leading = String.equal (List.hd pieces) "" in
          (* With its last hole open the token ends the operator, as
             [else_] does, so what follows cannot fill that hole: Agda
             reads [if c then_else_ a b] as the section applied to [a]
             and [b]. *)
          let last = List.length pieces - 1 in
          let trailing = String.equal (List.nth pieces last) "" in
          List.iteri
            (fun index piece ->
              if
                index > 0
                && (not (leading && index = 1))
                && not (trailing && index = last)
              then (
                expanded := Notation.Atom atom :: !expanded;
                positions := position :: !positions);
              if not (String.equal piece "") then (
                expanded :=
                  (if leading && index = 1 then
                     Notation.Opening (Notation.Before, atom, piece, candidates)
                   else if trailing && index = last - 1 then
                     Notation.Opening (Notation.After, atom, piece, candidates)
                   else Notation.Part (atom, piece, candidates))
                  :: !expanded;
                positions := position :: !positions))
            pieces;
          marks := atom :: !marks
      | token ->
          expanded := token :: !expanded;
          positions := position :: !positions)
    tokens;
  let positions = Array.of_list (List.rev !positions) in
  let marked atom = List.exists (fun mark -> mark == atom) !marks in
  let rec close = function
    | (Notation.Leaf _ | Notation.Section_operand _) as leaf -> leaf
    | Notation.Apply (head, arguments) ->
        Notation.Apply (close head, List.map close arguments)
    | Notation.Section (side, name, origin, arguments) -> (
        (* The plain resolver leaves only an outer hole open. *)
        let holes, others =
          collect ~before:(side = Notation.Before)
            ~after:(side = Notation.After) arguments
        in
        match holes with
        | [ _ ] -> Notation.Section (side, name, origin, others)
        | _ -> Notation.Section_holes (name, origin, holes, others))
    | Notation.Section_ends (name, left, right, arguments) -> (
        let holes, others = collect ~before:true ~after:true arguments in
        match holes with
        | [ _; _ ] -> Notation.Section_ends (name, left, right, others)
        | _ -> Notation.Section_holes (name, left, holes, others))
    | Notation.Section_holes (name, origin, holes, arguments) ->
        Notation.Section_holes (name, origin, holes, List.map close arguments)
    | Notation.Operator (name, origin, arguments) -> (
        let holes, others = collect ~before:false ~after:false arguments in
        match holes with
        | [] -> Notation.Operator (name, origin, others)
        | [ index ] ->
            Notation.Section (Notation.Within index, name, origin, others)
        | _ -> Notation.Section_holes (name, origin, holes, others))
  (* A joined delimiter marks positions only. Keep the first part for
     qualified lookup and close each retained subtree exactly once. *)
  and collect ~before ~after arguments =
    let rec loop index holes others = function
      | [] ->
          ( List.rev_append holes (if after then [ index ] else []),
            List.rev others )
      | Notation.Leaf atom :: rest when marked atom ->
          loop (index + 1) (index :: holes) others rest
      | argument :: rest ->
          loop (index + 1) holes (close argument :: others) rest
    in
    if before then loop 1 [ 0 ] [] arguments else loop 0 [] [] arguments
  in
  match resolve_plain ~max_steps (Array.of_list (List.rev !expanded)) with
  | Ok tree -> Ok (close tree)
  | Error position ->
      Error positions.(min position (Array.length positions - 1))
