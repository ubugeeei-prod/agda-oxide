(* Name parts that one operator awaits and another can begin. *)

let stranded ~spend = function
  | Notation.Part (_, spelling, candidates) ->
      List.for_all
        (fun (op : Notation.notation) ->
          spend ();
          not (op.leading && op.parts.(0) = spelling))
        candidates
  | _ -> false

(* A closed application can leave the closing delimiter of a surrounding
   expression. Retry it as a prefix only if that prefix could actually
   consume the stranded part. *)
let prefix_tail ~spend tokens start next =
  match (tokens.(start), tokens.(next)) with
  | ( ( Notation.Part (_, first, candidates)
      | Notation.Qualified_part (_, first, candidates) ),
      Notation.Part (_, part, _) ) ->
      List.exists
        (fun (op : Notation.notation) ->
          spend ();
          let rec later i =
            i < Array.length op.parts
            &&
            (spend ();
             op.parts.(i) = part || later (i + 1))
          in
          (not op.leading) && op.trailing && op.parts.(0) = first && later 1)
        candidates
  | _ -> false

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
