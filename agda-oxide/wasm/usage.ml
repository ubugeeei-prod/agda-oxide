(* {1 What a program uses}

   Imports and table slots take their indices before any code is emitted, so
   one traversal gathers them from the definitions first. *)

type t = {
  closures : int list;  (** Closure targets, in order of their slots. *)
  slots : (int, int) Hashtbl.t;  (** Closure target to its table slot. *)
  texts : string list;  (** Text literals, by first use. *)
  foreign : string list;  (** Binding codes, by first use. *)
  uses_strings : bool;
}

(* Distinct keys in order of first use, each with its position. *)
type 'key uses = {
  positions : ('key, int) Hashtbl.t;
  mutable reversed : 'key list;
}

let no_uses () = { positions = Hashtbl.create 16; reversed = [] }

let use uses key =
  if not (Hashtbl.mem uses.positions key) then (
    Hashtbl.replace uses.positions key (Hashtbl.length uses.positions);
    uses.reversed <- key :: uses.reversed)

let in_order uses = List.rev uses.reversed

let handles_strings (op : Erase.primitive) =
  match op with
  | Erase.Show_char | Erase.Show_string | Erase.Show_nat | Erase.Show_int _
  | Erase.String_to_list _ | Erase.String_from_list _ | Erase.String_uncons _
  | Erase.String_append | Erase.String_equal ->
      true
  | _ -> false

let scan definitions =
  let closures = no_uses () and texts = no_uses () and foreign = no_uses () in
  let string_primitives = ref false in
  let literal = function Erase.Text text -> use texts text | _ -> () in
  let rec expr (e : Erase.expr) =
    match e with
    | Erase.Closure (id, args) ->
        use closures id;
        List.iter expr args
    | Erase.Primitive (op, args) ->
        if handles_strings op then string_primitives := true;
        List.iter expr args
    | Erase.Construct (_, args) | Erase.Call (_, args) -> List.iter expr args
    | Erase.Apply (fn, args) -> List.iter expr (fn :: args)
    | Erase.Lambda (_, body) -> expr body
    | Erase.Field (record, _, _) -> expr record
    | Erase.If (condition, yes, no, _) -> List.iter expr [ condition; yes; no ]
    | Erase.Lazy_record (_, values) -> Array.iter expr values
    | Erase.Literal value -> literal value
    | Erase.Foreign code -> use foreign code
    | Erase.Local _ | Erase.Erased | Erase.Constant _ -> ()
  in
  let rec stmt (s : Erase.stmt) =
    match s with
    | Erase.Return e -> expr e
    | Erase.Let (_, e, rest) ->
        expr e;
        stmt rest
    | Erase.Switch { arms; default; _ } ->
        List.iter (fun (arm : Erase.arm) -> stmt arm.body) arms;
        Option.iter stmt default
    | Erase.Literal_switch { arms; default; _ } ->
        List.iter
          (fun (value, body) ->
            literal value;
            stmt body)
          arms;
        stmt default
    | Erase.Again args -> List.iter expr args
    | Erase.Unreachable -> ()
  in
  List.iter (fun (d : Erase.definition) -> stmt d.body) definitions;
  let texts = in_order texts in
  {
    closures = in_order closures;
    slots = closures.positions;
    texts;
    foreign = in_order foreign;
    uses_strings = !string_primitives || texts <> [];
  }
