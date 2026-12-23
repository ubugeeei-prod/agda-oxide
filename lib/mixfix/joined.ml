(* A [Joined] token is consecutive parts around holes that are left open, and
   an empty piece at either end opens the outer hole on that side. Each
   inner hole is filled with the token's own atom, which marks it. The sequence is
   resolved as if it had been written out; and the operator that holds marked
   atoms as arguments becomes a section with those holes open. *)

type 'atom token = 'atom Notation.token

(* The tokens written out, each with the position it came from, and the
   atoms that mark open holes. *)
type 'atom expansion = {
  tokens : 'atom token array;
  positions : int array;
  marks : 'atom list;
}

(* The parts of one joined token, separated by its atom for each inner hole.

   A leading hole starts a section even in argument position. A dummy operand
   there could be consumed by a preceding call or compete with an enclosing
   infix at the same precedence. With its last hole open the token ends the
   operator, as [else_] does, so what follows cannot fill that hole: Agda
   reads [if c then_else_ a b] as the section applied to [a] and [b]. *)
let write_out atom pieces candidates : 'atom token list =
  let is_hole piece = String.equal piece "" in
  let last = List.length pieces - 1 in
  let leading = is_hole (List.hd pieces) in
  let trailing = is_hole (List.nth pieces last) in
  let part index piece : 'atom token =
    if leading && index = 1 then Opening (Before, atom, piece, candidates)
    else if trailing && index = last - 1 then
      Opening (After, atom, piece, candidates)
    else Part (atom, piece, candidates)
  in
  let follows_inner_hole index =
    index > 0 && (not (leading && index = 1)) && not (trailing && index = last)
  in
  List.concat
    (List.mapi
       (fun index piece : 'atom token list ->
         let written = if is_hole piece then [] else [ part index piece ] in
         if follows_inner_hole index then Atom atom :: written else written)
       pieces)

let expand (tokens : 'atom token array) =
  let written = ref [] and marks = ref [] in
  Array.iteri
    (fun position (token : 'atom token) ->
      let add token = written := (token, position) :: !written in
      match token with
      | Joined (atom, pieces, candidates) ->
          List.iter add (write_out atom pieces candidates);
          marks := atom :: !marks
      | token -> add token)
    tokens;
  let written = Array.of_list (List.rev !written) in
  {
    tokens = Array.map fst written;
    positions = Array.map snd written;
    marks = !marks;
  }

(* Open the holes whose arguments are marks. Keep the first part for
   qualified lookup and close each retained subtree exactly once. *)
let open_marked marks tree =
  let marked atom = List.exists (fun mark -> mark == atom) marks in
  let rec close (tree : 'atom Notation.tree) : 'atom Notation.tree =
    match tree with
    | Leaf _ | Section_operand _ -> tree
    | Apply (head, arguments) -> Apply (close head, List.map close arguments)
    | Operator (name, origin, arguments) -> (
        match collect ~before:false ~after:false arguments with
        | [], others -> Operator (name, origin, others)
        | [ index ], others -> Section (Within index, name, origin, others)
        | holes, others -> Section_holes (name, origin, holes, others))
    | Section (side, name, origin, arguments) -> (
        (* The plain resolver leaves only an outer hole open. *)
        match
          collect ~before:(side = Before) ~after:(side = After) arguments
        with
        | [ _ ], others -> Section (side, name, origin, others)
        | holes, others -> Section_holes (name, origin, holes, others))
    | Section_ends (name, left, right, arguments) -> (
        match collect ~before:true ~after:true arguments with
        | [ _; _ ], others -> Section_ends (name, left, right, others)
        | holes, others -> Section_holes (name, left, holes, others))
    | Section_holes (name, origin, holes, arguments) ->
        Section_holes (name, origin, holes, List.map close arguments)
  (* The indices of the open holes in order, and the other arguments. *)
  and collect ~before ~after arguments =
    let rec loop index holes others : 'atom Notation.tree list -> _ = function
      | [] ->
          ( List.rev_append holes (if after then [ index ] else []),
            List.rev others )
      | Leaf atom :: rest when marked atom ->
          loop (index + 1) (index :: holes) others rest
      | argument :: rest ->
          loop (index + 1) holes (close argument :: others) rest
    in
    if before then loop 1 [ 0 ] [] arguments else loop 0 [] [] arguments
  in
  close tree

let resolve ~resolve_plain ~max_steps tokens =
  let { tokens; positions; marks } = expand tokens in
  match resolve_plain ~max_steps tokens with
  | Ok tree -> Ok (open_marked marks tree)
  | Error position ->
      Error positions.(min position (Array.length positions - 1))
