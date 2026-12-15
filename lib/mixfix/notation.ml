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
    { notation with binder_before }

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

type 'atom tree =
  | Leaf of 'atom
  | Apply of 'atom tree * 'atom tree list
  | Operator of string * 'atom * 'atom tree list
  | Section of side * string * 'atom * 'atom tree list
  | Section_ends of string * 'atom * 'atom * 'atom tree list
  | Section_holes of string * 'atom * int list * 'atom tree list
  | Section_operand of 'atom * int
