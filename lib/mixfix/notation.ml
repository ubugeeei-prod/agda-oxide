type associativity = Left | Right | Non
type fixity = { associativity : associativity; level : float }

type notation = {
  name : string;
  parts : string array;
  adjacent : bool array;
  binder_before : bool array;
  leading : bool;
  trailing : bool;
  fixity : fixity;
}

let default_fixity = { associativity = Non; level = 20.0 }

(* [_+_] has the single part [+] with a hole on each side; [if_then_else_]
   has three parts and only a trailing hole. Names without a hole, and names
   with an empty inner part, are not operators. *)
let notation name fixity =
  if name = "_" || not (String.contains name '_') then None
  else
    let pieces = String.split_on_char '_' name in
    let leading = List.hd pieces = "" in
    let trailing = List.nth pieces (List.length pieces - 1) = "" in
    let parts = List.filter (fun piece -> piece <> "") pieces in
    let holes = List.length pieces - 1 in
    let expected =
      List.length parts - 1
      + (if leading then 1 else 0)
      + if trailing then 1 else 0
    in
    if parts = [] || holes <> expected then None
    else if not (String.contains name ' ') then
      Some
        {
          name;
          parts = Array.of_list parts;
          adjacent = [||];
          binder_before = [||];
          leading;
          trailing;
          fixity;
        }
    else
      (* A single space between two inner holes separates atoms,
         with no delimiter token. Preserve it as a distinct part so
         longer runs are tried before shorter ones. *)
      let last = List.length parts - 1 in
      let groups =
        List.mapi
          (fun i part ->
            if i > 0 && i < last && part = " " then [ part ]
            else String.split_on_char ' ' part)
          parts
      in
      let words = List.concat_map Fun.id groups in
      if List.exists (String.equal "") words then None
      else
        let parts = Array.of_list words in
        let adjacent = Array.make (Array.length parts) true in
        ignore
          (List.fold_left
             (fun index group ->
               adjacent.(index) <- false;
               index + List.length group)
             0 groups);
        Some
          {
            name;
            parts;
            adjacent;
            binder_before = [||];
            leading;
            trailing;
            fixity;
          }

let with_binding_holes notation holes =
  if holes = [] then notation
  else
    let binding_holes = Array.make (Array.length notation.parts + 1) false in
    List.iter
      (fun hole ->
        if hole >= 0 && hole < Array.length binding_holes then
          binding_holes.(hole) <- true)
      holes;
    let hole = ref (if notation.leading then 1 else 0) in
    let binder_before =
      Array.init (Array.length notation.parts) (fun part ->
          if
            part = 0
            || (Array.length notation.adjacent > 0 && notation.adjacent.(part))
          then false
          else
            let binds = binding_holes.(!hole) in
            incr hole;
            binds)
    in
    (* A leading binder belongs to the notation itself. The trailing
       expression uses the prefix grammar, including another prefix
       operator at the same precedence. *)
    let fixity =
      if notation.leading && notation.trailing && binding_holes.(0) then
        { notation.fixity with associativity = Right }
      else notation.fixity
    in
    { notation with binder_before; fixity }

let holes notation =
  Array.length notation.parts
  - Array.fold_left
      (fun count next -> if next then count + 1 else count)
      0 notation.adjacent
  - 1
  + (if notation.leading then 1 else 0)
  + if notation.trailing then 1 else 0

type side = Before | After | Within of int

type 'atom token =
  | Atom of 'atom
  | Part of 'atom * string * notation list
  | Qualified_part of 'atom * string * notation list
  | Qualified_opening of 'atom * string * notation list
  | Opening of side * 'atom * string * notation list
  | Joined of 'atom * string list * notation list

module Spelling = struct
  type t = string

  let compare = String.compare
end

module Parts = Set.MakePortable (Spelling)
module Heads = Map.MakePortable (Spelling)

let all_delimiters_required ~step tokens =
  let rec collect required available index =
    if index = Array.length tokens then required = available
    else (
      step ();
      match tokens.(index) with
      | Atom _, false -> collect required available (index + 1)
      | Part (_, name, candidates), _
        when List.for_all
               (fun candidate ->
                 step ();
                 candidate.parts.(0) <> name)
               candidates ->
          collect required (available + 1) (index + 1)
      | Part (_, _, [ candidate ]), false
        when not (Array.mem " " candidate.parts) ->
          collect
            (required + Array.length candidate.parts - 1)
            available (index + 1)
      | _ -> false)
  in
  collect 0 0 0

(* The spellings of all parts, or [None] unless every token is an atom or a
   plain part. *)
let plain_spellings ~step tokens =
  let plain = ref true in
  let spellings =
    Array.fold_left
      (fun found (token, _) ->
        step ();
        match token with
        | Part (_, name, _) -> Parts.add name found
        | Atom _ -> found
        | Qualified_part _ | Qualified_opening _ | Opening _ | Joined _ ->
            plain := false;
            found)
      (Parts.of_list []) tokens
  in
  if !plain then Some spellings else None

(* The notations that begin at some token and whose parts all occur, by name.
   Declarations that disagree on their binding holes bind nothing. *)
let possible_notations ~step tokens spellings =
  let is_possible name candidate =
    candidate.parts.(0) = name
    && Array.for_all
         (fun part ->
           step ();
           part = " " || Parts.mem part spellings)
         candidate.parts
  in
  let merge candidate = function
    | None -> Some candidate
    | Some earlier when earlier.binder_before = candidate.binder_before ->
        Some earlier
    | Some earlier -> Some { earlier with binder_before = [||] }
  in
  Array.fold_left
    (fun found (token, _) ->
      step ();
      match token with
      | Part (_, name, candidates) ->
          List.fold_left
            (fun found candidate ->
              step ();
              if is_possible name candidate then
                Heads.update candidate.name (merge candidate) found
              else found)
            found candidates
      | _ -> found)
    (Heads.of_list []) tokens

let rec later_part ~step spelling parts index =
  index < Array.length parts
  &&
  (step ();
   parts.(index) = spelling || later_part ~step spelling parts (index + 1))

(* Whether [spelling] occurs only as the second part of [candidate], after a
   single binder. *)
let is_binding_tail ~step spelling candidate =
  Array.length candidate.binder_before > 1
  && candidate.binder_before.(1)
  && candidate.parts.(0) <> spelling
  && candidate.parts.(1) = spelling
  && not (later_part ~step spelling candidate.parts 2)

(* Whether the part at [at] can only be a tail that follows a binder. *)
let must_be_tail ~step tokens possible at name candidates =
  let can_be_binder =
    at + 1 < Array.length tokens
    &&
    match tokens.(at + 1) with
    | Part (_, next, options), _ ->
        List.exists
          (fun candidate ->
            step ();
            Heads.mem candidate.name possible
            && later_part ~step next candidate.parts 1)
          options
    | _ -> false
  in
  (not can_be_binder)
  && List.for_all
       (fun candidate ->
         step ();
         match Heads.find_opt candidate.name possible with
         | Some candidate -> is_binding_tail ~step name candidate
         | None -> true)
       candidates

(* An unshared part must be consumed. A tail that only follows a single
   binder can force the head two tokens before it. Treat a candidate as
   possible whenever all its parts occur, ignoring order and precedence. *)
let (forced_binding_heads @ portable) ~step tokens =
  let forced possible at =
    match (tokens.(at), tokens.(at - 2)) with
    | (Part (_, tail, candidates), false), (Part (head, start, heads), true)
      when must_be_tail ~step tokens possible at tail candidates
           && List.exists
                (fun head ->
                  step ();
                  head.parts.(0) = start
                  && Heads.mem head.name possible
                  && is_binding_tail ~step tail head)
                heads ->
        Some head
    | _ -> None
  in
  let rec collect possible at found =
    if at = Array.length tokens then List.rev found
    else (
      step ();
      match forced possible at with
      | Some head -> collect possible (at + 1) (head :: found)
      | None -> collect possible (at + 1) found)
  in
  match plain_spellings ~step tokens with
  | None -> []
  | Some spellings ->
      let possible = possible_notations ~step tokens spellings in
      let has_adjacent_hole =
        Heads.exists (fun _ candidate -> Array.mem " " candidate.parts) possible
      in
      if has_adjacent_hole then []
      else collect possible (min 2 (Array.length tokens)) []

type 'atom tree =
  | Leaf of 'atom
  | Apply of 'atom tree * 'atom tree list
  | Operator of string * 'atom * 'atom tree list
  | Section of side * string * 'atom * 'atom tree list
  | Section_ends of string * 'atom * 'atom * 'atom tree list
  | Section_holes of string * 'atom * int list * 'atom tree list
  | Section_operand of 'atom * int
