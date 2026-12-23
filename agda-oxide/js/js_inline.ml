(* What the program's expressions and exports do with each definition. *)
type uses = {
  counts : (int, int) Hashtbl.t;
  captured : (int, Erase.expr list) Hashtbl.t;
      (** What the last closure or call passes before the final argument. *)
}

let count uses id =
  let before = Option.value ~default:0 (Hashtbl.find_opt uses.counts id) in
  Hashtbl.replace uses.counts id (before + 1)

let rec expr uses (e : Erase.expr) =
  (match e with
  | Constant id -> count uses id
  | Call (id, args) -> (
      count uses id;
      (* A lambda applied on the spot: the captured locals, then the
         argument. *)
      match List.rev args with
      | _ :: reversed -> Hashtbl.replace uses.captured id (List.rev reversed)
      | [] -> ())
  | Closure (id, captured) ->
      count uses id;
      Hashtbl.replace uses.captured id captured
  | _ -> ());
  List.iter (expr uses) (Erase.operands e)

let rec stmt uses s =
  List.iter (expr uses) (Erase.expressions s);
  List.iter (stmt uses) (Erase.continuations s)

(* The bound local and the body of a definition that can be an arrow function
   where it is used. *)
let arrow uses (d : Erase.definition) =
  match (d.body, List.rev d.parameters) with
  | Return body, bound :: reversed ->
      let own = List.rev_map (fun index -> Erase.Local index) reversed in
      if
        Hashtbl.find_opt uses.counts d.id = Some 1
        && Hashtbl.find_opt uses.captured d.id = Some own
      then Some (bound, body)
      else None
  | _ -> None

(* A lifted definition that only one closure uses, over exactly the locals
   it captured, is written back as an arrow function in place: lifting keeps
   local numbers, so the body reads the same names there. JavaScript has
   closures, and the definitions would otherwise roughly triple a module
   such as ag2o-ui's. Native code keeps them lifted. *)
let arrows program =
  let uses = { counts = Hashtbl.create 64; captured = Hashtbl.create 64 } in
  let definitions = Erase.definitions program in
  List.iter (fun (d : Erase.definition) -> stmt uses d.body) definitions;
  List.iter
    (fun (export : Erase.export) -> count uses export.target)
    (Erase.exports program);
  let found = Hashtbl.create 64 in
  List.iter
    (fun (d : Erase.definition) ->
      Option.iter (Hashtbl.replace found d.id) (arrow uses d))
    definitions;
  found
