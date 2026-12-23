include Notation

exception Resource_exhausted = Cursor.Resource_exhausted

(* Read a name part that can both end a hole and continue it as the end
   first. If that fails, try the other readings with the steps that remain. *)
let resolve_plain ~max_steps tokens =
  let cursor = Cursor.create ~max_steps tokens in
  let retry () =
    Hashtbl.reset cursor.outcomes;
    Grammar.parse cursor
  in
  (* An application argument can itself be a closed operator that begins
     with the delimiter its enclosing operator awaits. Only after every
     other reading fails, let the argument take that delimiter first. *)
  let nested_arguments failed =
    let rec any position =
      position < cursor.count
      && (Cursor.opens_closed cursor position || any (position + 1))
    in
    if any 0 then (
      cursor.nested_closed <- true;
      retry ())
    else failed
  in
  match Grammar.parse cursor with
  | Error _ when cursor.delimiter_collision -> (
      (* The first parse cut a hole short at a name part that can also
         continue it. Try that reading with the original step budget. *)
      let spend () = Cursor.spend cursor in
      cursor.nested_before <- Delimiters.closing_suffix ~spend tokens;
      match retry () with
      | Error _ as failed -> nested_arguments failed
      | result -> result)
  | Error _ as failed -> nested_arguments failed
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
