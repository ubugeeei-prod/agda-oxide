(* Name parts that one operator awaits and another can begin. *)

(* A delimiter that also begins an operator without a leading hole, as the
   second bar of [∣ g ∣ x ∣ ∣] does. *)
let opens_closed (tokens : 'atom Notation.token array) position =
  match tokens.(position) with
  | Notation.Part (_, spelling, candidates) ->
      List.exists
        (fun (notation : Notation.notation) ->
          (not notation.leading) && notation.parts.(0) = spelling)
        candidates
  | Notation.Atom _ | Notation.Qualified_part _ | Notation.Qualified_opening _
  | Notation.Opening _ | Notation.Joined _ ->
      false

(* For a chain of one non-associative ternary notation with identical
   parts, only the middle hole admits another occurrence. Pair the
   delimiters from the outside in, ignoring application widths. The
   second half must close holes. Keep the general retry for mixed input. *)
let closing_suffix ~spend (tokens : 'atom Notation.token array) =
  let count = Array.length tokens in
  let rec inward name left right =
    spend ();
    if left > right then left
    else
      match (tokens.(left), tokens.(right)) with
      | Notation.Atom _, _ -> inward name (left + 1) right
      | _, Notation.Atom _ -> inward name left (right - 1)
      | Notation.Part (_, a, [ op ]), Notation.Part (_, b, [ other ])
        when left < right && op.leading && op.trailing
             && op.fixity.associativity = Notation.Non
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
