module Names = Js_names
module Runtime = Js_runtime
module Expressions = Js_expressions
module Declarations = Js_declarations
module Inline = Js_inline

type output = { javascript : string; declarations : string }

let mangle, export_names, generated_header =
  Names.(mangle, export_names, generated_header)

let access = Names.access
let expr, local, global = Expressions.(expr, local, global)

(* {1 Statements} *)

(* Where statements go: whole lines at one indentation. *)
type writer = { names : Expressions.names; buffer : Buffer.t; indent : string }

let line out format =
  Buffer.add_string out.buffer out.indent;
  Printf.kbprintf (fun buffer -> Buffer.add_char buffer '\n') out.buffer format

let deeper out = { out with indent = out.indent ^ "  " }
let declare out index value = line out "const %s = %s;" (local index) value

let bind_fields out (arm : Erase.arm) read =
  List.iter (fun (index, field) -> declare out index (read field)) arm.binds

let rec stmt out (s : Erase.stmt) =
  match s with
  | Return e -> line out "return %s;" (expr out.names e)
  | Let (index, e, rest) ->
      declare out index (expr out.names e);
      stmt out rest
  | Unreachable -> line out "return $unreachable();"
  | Again args -> again out args
  | Literal_switch { arms = []; default; _ } -> stmt out default
  | Literal_switch { scrutinee; arms; default } ->
      List.iteri
        (fun i (value, body) ->
          line out "%s (%s === %s) {"
            (if i = 0 then "if" else "} else if")
            (local scrutinee) (Runtime.literal value);
          stmt (deeper out) body)
        arms;
      line out "} else {";
      stmt (deeper out) default;
      line out "}"
  | Switch { scrutinee; kind; arms; default; _ } -> (
      let fallback = Option.value default ~default:Erase.Unreachable in
      let scrutinee = local scrutinee in
      let field name = scrutinee ^ access name in
      match (kind, arms, default) with
      | Natural_switch, _, _ ->
          (* The successor arm binds its predecessor. *)
          two_way out (scrutinee ^ " === 0") arms fallback ~yes:0 ~no:1
            ~read:(fun _ -> "$pred(" ^ scrutinee ^ ")")
      | Boolean_switch, _, _ ->
          two_way out scrutinee arms fallback ~yes:1 ~no:0 ~read:field
      | Record_split, [ arm ], _ | Tagged_switch, [ arm ], None ->
          bind_fields out arm field;
          stmt out arm.body
      | Record_split, _, _ -> stmt out fallback
      | Tagged_switch, _, _ ->
          line out "switch (%s.tag) {" scrutinee;
          let case = deeper out in
          List.iter
            (fun (arm : Erase.arm) ->
              line case "case %d: {" arm.tag;
              bind_fields (deeper case) arm field;
              stmt (deeper case) arm.body;
              line case "}")
            arms;
          line case "default:";
          stmt (deeper case) fallback;
          line out "}")

(* Run the arm with tag [yes] if [test] holds and the arm with tag [no]
   otherwise. *)
and two_way out test arms fallback ~yes ~no ~read =
  let inner = deeper out in
  let branch tag =
    match List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms with
    | Some arm ->
        bind_fields inner arm read;
        stmt inner arm.body
    | None -> stmt inner fallback
  in
  line out "if (%s) {" test;
  branch yes;
  line out "} else {";
  branch no;
  line out "}"

(* Evaluate every argument before assigning any of them. *)
and again out args =
  let fused =
    match (args, out.names.fused) with
    | Erase.Local first :: _, Some rest -> first = rest
    | _ -> false
  in
  let numbered = List.mapi (fun i arg -> (i, arg)) args in
  (* In a fold's loop the rest of the list is the next code point. *)
  let assigned = if fused then List.tl numbered else numbered in
  let inner = deeper out in
  line out "{";
  List.iter
    (fun (i, arg) -> line inner "const t%d = %s;" i (expr out.names arg))
    assigned;
  List.iter (fun (i, _) -> line inner "a%d = t%d;" i i) assigned;
  if fused then line inner "$i = $next;";
  line inner "continue;";
  line out "}"

(* {1 Definitions} *)

let define out (d : Erase.definition) =
  let name = global out.names d.id in
  let inner = deeper out in
  line out "// %s"
    (String.map (fun c -> if c = '\n' then ' ' else c) d.agda_name);
  match d.parameters with
  | [] ->
      (* A constant, computed on first use. *)
      line out "let %s$v = $U;" name;
      line out "function %s() {" name;
      line inner "if (%s$v === $U) %s$v = %s$init();" name name name;
      line inner "return %s$v;" name;
      line out "}";
      line out "function %s$init() {" name;
      stmt inner d.body;
      line out "}"
  | parameters when d.loops ->
      let slots = List.mapi (fun i _ -> "a" ^ string_of_int i) parameters in
      line out "function %s(%s) {" name (String.concat ", " slots);
      line inner "for (;;) {";
      List.iter2 (declare (deeper inner)) parameters slots;
      stmt (deeper inner) d.body;
      line inner "}";
      line out "}"
  | parameters ->
      line out "function %s(%s) {" name
        (String.concat ", " (List.map local parameters));
      stmt inner d.body;
      line out "}"

(* A fold over the list of a string's characters, as a loop over its code
   points. *)
let define_fold out ((id, nil, cons), (fold : Erase.string_fold)) =
  let d = Hashtbl.find out.names.definitions id in
  let rest = List.tl d.parameters in
  let slots = List.mapi (fun i _ -> "a" ^ string_of_int (i + 1)) rest in
  let inner = deeper out in
  let loop = deeper inner in
  line out "function %s$chars%d_%d(%s) {" (global out.names id) nil cons
    (String.concat ", " ("$s" :: slots));
  line inner "let $i = 0;";
  line inner "for (;;) {";
  List.iter2 (declare loop) rest slots;
  line loop "if ($i >= $s.length) {";
  stmt (deeper loop) fold.on_nil;
  line loop "}";
  line loop "const $cp = $s.codePointAt($i);";
  line loop "const $next = $i + ($cp > 0xffff ? 2 : 1);";
  Option.iter
    (fun head -> declare loop head "String.fromCodePoint($cp)")
    fold.head;
  out.names.fused <- Some fold.tail;
  stmt loop fold.on_cons;
  out.names.fused <- None;
  line inner "}";
  line out "}"

(* Every fold used on a string. A loop may use further folds. *)
let define_folds out =
  let emitted = Hashtbl.create 8 in
  let rec round () =
    let pending =
      Hashtbl.fold
        (fun key found pending ->
          match found with
          | Some fold when not (Hashtbl.mem emitted key) ->
              (key, fold) :: pending
          | _ -> pending)
        out.names.folds []
      |> List.sort compare
    in
    if pending <> [] then (
      List.iter
        (fun ((key, _) as pending) ->
          Hashtbl.replace emitted key ();
          define_fold out pending)
        pending;
      round ())
  in
  round ()

(* {1 Modules} *)

(* The runtime and the foreign code that the definitions need. *)
let write_prelude out ~module_name program =
  let add = Buffer.add_string out.buffer in
  add (generated_header ~module_name);
  line out "// Trusted foreign bindings: %s."
    (match Erase.trusted program with
    | [] -> "none"
    | trusted -> String.concat ", " trusted);
  add Runtime.runtime;
  if out.names.text then (
    add (Lazy.force Runtime.unicode_tables);
    add Runtime.text_runtime);
  List.iter (fun block -> line out "%s" block) (Erase.blocks program);
  Hashtbl.fold (fun tag () tags -> tag :: tags) out.names.nullary []
  |> List.sort compare
  |> List.iter (fun tag ->
         line out "const $k%d = Object.freeze({ tag: %d });" tag tag)

let write_exports out exports =
  let functions, constants =
    List.partition
      (fun (_, (export : Erase.export)) ->
        match export.ty with Erase.Ty_function _ -> true | _ -> false)
      exports
  in
  List.iter
    (fun (name, (export : Erase.export)) ->
      line out "export const %s = %s();" name (global out.names export.target))
    constants;
  line out "export { natToNumber, natFromNumber, natCompare };";
  let exported (name, (export : Erase.export)) =
    let internal = global out.names export.target in
    if String.equal internal name then name else internal ^ " as " ^ name
  in
  if functions <> [] then
    line out "export { %s };" (String.concat ", " (List.map exported functions))

let emit ?(inline = true) ~module_name program =
  let globals, exports = Names.name_tables program in
  let inline = if inline then Inline.arrows program else Hashtbl.create 1 in
  let names = Expressions.new_names ~standalone:false ~inline globals in
  let definitions = Erase.definitions program in
  List.iter
    (fun (d : Erase.definition) -> Hashtbl.replace names.definitions d.id d)
    definitions;
  (* The definitions decide which parts of the runtime the prelude has. *)
  let body = { names; buffer = Buffer.create 4096; indent = "" } in
  List.iter
    (fun (d : Erase.definition) ->
      if not (Hashtbl.mem inline d.id) then define body d)
    definitions;
  define_folds body;
  let size = Buffer.length body.buffer + 4096 in
  let output = { body with buffer = Buffer.create size } in
  write_prelude output ~module_name program;
  Buffer.add_buffer output.buffer body.buffer;
  write_exports output exports;
  {
    javascript = Buffer.contents output.buffer;
    declarations = Declarations.declarations ~module_name program;
  }

let expression value =
  let inline = Hashtbl.create 1 in
  expr (Expressions.new_names ~standalone:true ~inline (Hashtbl.create 1)) value
