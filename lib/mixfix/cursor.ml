(* The tokens of one resolution, what its attempts have found so far, and the
   questions the grammar asks about a position. *)

type 'atom token = 'atom Notation.token
type notation = Notation.notation

exception Resource_exhausted
exception No_parse

(* What parsing an expression from one token found: the tree and the next
   position if it succeeded, the furthest failure and whether it met a
   delimiter collision. *)
type 'atom outcome = {
  parsed : ('atom Notation.tree * int) option;
  reached : int;
  collided : bool;
}

type 'atom t = {
  tokens : 'atom token array;
  count : int;
  mutable remaining : int;  (** Steps left. *)
  mutable furthest : int;  (** The furthest failure. *)
  mutable delimiter_collision : bool;
      (** Whether a hole ended at a part that could also continue it. *)
  mutable nested_before : int;
      (** Before this position such a part continues the hole instead. *)
  mutable nested_closed : bool;
      (** Whether an argument may begin with the awaited delimiter. *)
  outcomes : (int * float * string option, 'atom outcome) Hashtbl.t;
      (** By token, floor and awaited part, within one pass. *)
}

let create ~max_steps tokens =
  {
    tokens;
    count = Array.length tokens;
    remaining = max_steps;
    furthest = 0;
    delimiter_collision = false;
    nested_before = 0;
    nested_closed = false;
    outcomes = Hashtbl.create 64;
  }

(* {1 Attempts} *)

let fail t position =
  if position > t.furthest then t.furthest <- position;
  raise No_parse

(* Backtracking over candidates is bounded: every attempt costs a step. *)
let spend t =
  if t.remaining = 0 then raise Resource_exhausted;
  t.remaining <- t.remaining - 1

let rec first_success t position = function
  | [] -> fail t position
  | attempt :: rest -> (
      spend t;
      match attempt () with
      | result -> result
      | exception No_parse -> first_success t position rest)

let note t outcome =
  if outcome.reached > t.furthest then t.furthest <- outcome.reached;
  if outcome.collided then t.delimiter_collision <- true

(* Parse once for each key. Later calls replay the furthest failure and the
   delimiter collision for one step. *)
let memoize t key parse =
  match Hashtbl.find_opt t.outcomes key with
  | Some outcome -> (
      spend t;
      note t outcome;
      match outcome.parsed with Some result -> result | None -> raise No_parse)
  | None -> (
      let furthest = t.furthest and collision = t.delimiter_collision in
      t.furthest <- 0;
      t.delimiter_collision <- false;
      let settle parsed =
        let reached = t.furthest and collided = t.delimiter_collision in
        t.furthest <- furthest;
        t.delimiter_collision <- collision;
        let outcome = { parsed; reached; collided } in
        note t outcome;
        outcome
      in
      match parse () with
      | result ->
          Hashtbl.replace t.outcomes key (settle (Some result));
          result
      | exception No_parse ->
          Hashtbl.replace t.outcomes key (settle None);
          raise No_parse
      | exception error ->
          ignore (settle None);
          raise error)

(* {1 Tokens} *)

let origin t position =
  match t.tokens.(position) with
  | Part (atom, _, _)
  | Qualified_part (atom, _, _)
  | Qualified_opening (atom, _, _)
  | Atom atom
  | Opening (_, atom, _, _)
  | Joined (atom, _, _) ->
      atom

(* A monomorphic test: polymorphic equality on [side] calls the runtime. *)
let same_side (found : Notation.side) (side : Notation.side) =
  match (found, side) with
  | Before, Before | After, After -> true
  | Within found, Within side -> found = side
  | (Before | After | Within _), _ -> false

let named (notation : notation) candidates =
  List.exists
    (fun (candidate : notation) -> candidate.name = notation.name)
    candidates

let is_qualified t position =
  match t.tokens.(position) with
  | Qualified_part _ | Qualified_opening _ -> true
  | _ -> false

(* A qualified first part selects the notation. Its following parts
   are plain delimiters even when they do not name a visible operator. *)
let part_is t ~qualified position (notation : notation) index =
  position < t.count
  &&
  match t.tokens.(position) with
  | Part (_, spelling, candidates) ->
      spelling = notation.parts.(index)
      && ((qualified && index > 0) || named notation candidates)
  | Qualified_part (_, spelling, candidates) ->
      index = 0
      && spelling = notation.parts.(index)
      && named notation candidates
  | Atom _ | Qualified_opening _ | Opening _ | Joined _ -> false

let opening_is t ~qualified position side (notation : notation) index =
  position < t.count
  &&
  match t.tokens.(position) with
  | Qualified_opening (_, spelling, candidates) ->
      same_side Before side && index = 0
      && spelling = notation.parts.(0)
      && named notation candidates
  | Opening (found, _, spelling, candidates) ->
      same_side found side
      && spelling = notation.parts.(index)
      && ((qualified && index > 0) || named notation candidates)
  | Atom _ | Part _ | Qualified_part _ | Joined _ -> false

let longest_first candidates =
  List.stable_sort
    (fun (left : notation) (right : notation) ->
      compare (Array.length right.parts) (Array.length left.parts))
    candidates

(* Operators whose first part is the plain token at [position]. *)
let starting t position select =
  if position >= t.count then []
  else
    match t.tokens.(position) with
    | Part (_, _, candidates) | Qualified_part (_, _, candidates) ->
        longest_first
          (List.filter
             (fun notation ->
               select notation && part_is t ~qualified:false position notation 0)
             candidates)
    | Atom _ | Qualified_opening _ | Opening _ | Joined _ -> []

(* Operators whose first part is the token at [position] with the hole on
   [side] of it left open. *)
let opened t position side select =
  if position >= t.count then []
  else
    match t.tokens.(position) with
    | Qualified_opening (_, _, candidates) | Opening (_, _, _, candidates) ->
        longest_first
          (List.filter
             (fun notation ->
               select notation
               && opening_is t ~qualified:false position side notation 0)
             candidates)
    | Atom _ | Part _ | Qualified_part _ | Joined _ -> []

(* {1 Delimiters} *)

(* [stop] is the name part that the enclosing operator is waiting for.
   Compare spellings directly: this runs at every token of every attempt. *)
let stops t stop position =
  match stop with
  | None -> false
  | Some stop -> (
      position < t.count
      &&
      match t.tokens.(position) with
      | Part (_, spelling, _) | Opening (After, _, spelling, _) ->
          String.equal spelling stop
      | Atom _ | Qualified_part _ | Qualified_opening _
      | Opening ((Before | Within _), _, _, _)
      | Joined _ ->
          false)

(* Whether the awaited part at [position] ends the hole. It may also begin a
   longer infix there, which a later pass can prefer. *)
let ends_hole t position =
  match t.tokens.(position) with
  | Part (_, spelling, candidates)
    when List.exists
           (fun (notation : notation) ->
             notation.leading
             && Array.length notation.parts > 1
             && notation.parts.(0) = spelling)
           candidates ->
      t.delimiter_collision <- true;
      position >= t.nested_before
  | _ -> true

let opens_closed t position = Delimiters.opens_closed t.tokens position

let check_suffix t stop next =
  if
    next < t.count
    && (not (stops t stop next))
    && Delimiters.stranded ~spend:(fun () -> spend t) t.tokens.(next)
  then fail t next

let prefix_tail t position next =
  Delimiters.prefix_tail ~spend:(fun () -> spend t) t.tokens position next

let level (notation : notation) = notation.fixity.level

(* In [begin a = b by p], the tighter [_=_] in the operand of [begin_] would
   strand [by]. Leave [=] for the enclosing level's [_=_by_] when the next
   token can only be a delimiter. The same problem occurs earlier in
   [begin a = b ∨ c by p] when [_=_] and [_∨_] cannot associate. If the
   remaining token names only tighter one-part infixes, no enclosing level
   can consume it. *)
let strands_part t ~stop ~floor position next =
  let every_candidate holds =
    List.for_all (fun (op : notation) ->
        spend t;
        holds op)
  in
  let is_tighter_infix spelling (op : notation) =
    op.leading && op.trailing
    && Array.length op.parts = 1
    && op.parts.(0) = spelling
    && level op > floor
  in
  (* A longer operator that an enclosing level could read here. *)
  let some_enclosing holds =
    List.exists (fun (op : notation) ->
        spend t;
        op.leading && level op <= floor && Array.length op.parts > 1 && holds op)
  in
  match t.tokens.(position) with
  | Part (_, first, (_ :: _ :: _ as alternatives))
  | Qualified_part (_, first, (_ :: _ :: _ as alternatives)) -> (
      next < t.count
      && (not (stops t stop next))
      &&
      match t.tokens.(next) with
      | Part (_, spelling, (op :: _ as candidates))
        when Array.length op.parts = 1
             && every_candidate (is_tighter_infix spelling) candidates ->
          some_enclosing (fun op -> op.parts.(0) = first) alternatives
      | Part (_, spelling, candidates) ->
          some_enclosing
            (fun op ->
              op.parts.(1) = spelling
              && part_is t ~qualified:false position op 0)
            candidates
          && every_candidate (fun op -> op.parts.(0) <> spelling) candidates
      | _ -> false)
  | _ -> false
