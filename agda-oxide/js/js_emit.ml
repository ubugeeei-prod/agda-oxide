module Names = Js_names
module Runtime = Js_runtime

type output = { javascript : string; declarations : string }

let mangle, export_names, generated_header =
  Names.(mangle, export_names, generated_header)

let string_literal, property, access = Names.(string_literal, property, access)

(* {1 Expressions} *)

type names = {
  globals : (int, string) Hashtbl.t;
  nullary : (int, unit) Hashtbl.t;
  standalone : bool;
  mutable text : bool;
  inline : (int, int * Erase.expr) Hashtbl.t;
      (** Lifted definitions to write back in place, by id: the bound local and
          the body. *)
  definitions : (int, Erase.definition) Hashtbl.t;
  folds : (int * int * int, Erase.string_fold option) Hashtbl.t;
      (** String folds by definition and list constructor tags, found on first
          use; a found one is emitted as a loop over the string. *)
  mutable fused : int option;
      (** In a fold's loop, the local of the rest of the list. *)
}

let new_names ~standalone ~inline globals =
  {
    globals;
    nullary = Hashtbl.create 8;
    standalone;
    text = false;
    inline;
    definitions = Hashtbl.create 64;
    folds = Hashtbl.create 8;
    fused = None;
  }

let local index = "v" ^ string_of_int index

let global names id =
  match Hashtbl.find_opt names.globals id with
  | Some name -> name
  | None -> failwith ("Js_emit: unnamed global " ^ string_of_int id)

let rec expr names (e : Erase.expr) =
  match e with
  | Local index -> local index
  | Erased -> "$E"
  | Literal value -> Runtime.literal value
  | Constant id -> global names id ^ "()"
  | Call (id, args) when Hashtbl.mem names.inline id -> (
      match List.rev args with
      | argument :: _ ->
          inlined_arrow names id ^ "(" ^ expr names argument ^ ")"
      | [] -> failwith "Js_emit: inlined call without an argument")
  | Call
      (id, (Primitive (String_to_list { nil; cons }, [ text ]) :: rest as args))
    -> (
      match fold names ~nil ~cons id with
      | Some _ ->
          Printf.sprintf "%s$chars%d_%d(%s)" (global names id) nil cons
            (arguments names (text :: rest))
      | None -> global names id ^ "(" ^ arguments names args ^ ")")
  | Call (id, args) -> global names id ^ "(" ^ arguments names args ^ ")"
  | Apply (fn, args) ->
      let head =
        match fn with
        | Local _ | Call _ | Constant _ | Apply _ -> expr names fn
        | _ -> "(" ^ expr names fn ^ ")"
      in
      head
      ^ String.concat "" (List.map (fun a -> "(" ^ expr names a ^ ")") args)
  | If (condition, yes, no, _) ->
      "(" ^ atom names condition ^ " ? " ^ expr names yes ^ " : "
      ^ expr names no ^ ")"
  | Closure (id, _) when Hashtbl.mem names.inline id -> inlined_arrow names id
  | Closure (id, []) -> global names id
  | Closure (id, captured) ->
      "(($a) => " ^ global names id ^ "(" ^ arguments names captured ^ ", $a))"
  | Lambda (index, body) -> arrow names index body
  | Construct (shape, args) -> construct names shape args
  | Field (record, _, name) -> atom names record ^ access name
  | Primitive (op, args) -> primitive names op args
  | Foreign code -> "(" ^ code ^ ")"
  | Lazy_record (fields, values) ->
      "$lazyRecord(["
      ^ String.concat ", " (Array.to_list (Array.map string_literal fields))
      ^ "], ["
      ^ String.concat ", "
          (Array.to_list
             (Array.map (fun v -> "() => " ^ body_expr names v) values))
      ^ "])"

and arrow names bound body =
  "((" ^ local bound ^ ") => " ^ body_expr names body ^ ")"

and inlined_arrow names id =
  let bound, body = Hashtbl.find names.inline id in
  arrow names bound body

(* Decision 1362's string-fold fusion: a fold over [primStringToList s]
   becomes a loop over the code points of [s]. *)
and fold names ~nil ~cons id =
  match Hashtbl.find_opt names.folds (id, nil, cons) with
  | Some found -> found
  | None ->
      let found =
        match Hashtbl.find_opt names.definitions id with
        | Some d -> Erase.string_fold ~nil ~cons d
        | None -> None
      in
      Hashtbl.replace names.folds (id, nil, cons) found;
      found

(* An arrow body that is an object literal needs parentheses. *)
and body_expr names (e : Erase.expr) =
  match e with
  | Construct (Record _, _) | Construct (Tagged _, _) ->
      "(" ^ expr names e ^ ")"
  | _ -> expr names e

and atom names (e : Erase.expr) =
  match e with
  | Local _ | Call _ | Constant _ | Field _ -> expr names e
  | _ -> "(" ^ expr names e ^ ")"

and arguments names args = String.concat ", " (List.map (expr names) args)

and construct names (shape : Erase.shape) args =
  match (shape, args) with
  | Natural_zero, _ -> "0"
  | Natural_suc, [ x ] -> "$suc(" ^ expr names x ^ ")"
  | Boolean_constructor b, _ -> if b then "true" else "false"
  | Tagged { tag; fields = 0; _ }, _ ->
      if names.standalone then "{ tag: " ^ string_of_int tag ^ " }"
      else (
        Hashtbl.replace names.nullary tag ();
        "$k" ^ string_of_int tag)
  | Tagged { tag; _ }, args ->
      "{ tag: " ^ string_of_int tag
      ^ String.concat ""
          (List.mapi
             (fun i a -> ", f" ^ string_of_int i ^ ": " ^ expr names a)
             args)
      ^ " }"
  | Record { names = fields; _ }, args ->
      "{ "
      ^ String.concat ", "
          (List.mapi
             (fun i a -> property fields.(i) ^ ": " ^ expr names a)
             args)
      ^ " }"
  | Natural_suc, _ -> failwith "Js_emit: successor arity"

and primitive names (op : Erase.primitive) args =
  let call name = name ^ "(" ^ arguments names args ^ ")" in
  let binary operator =
    match args with
    | [ x; y ] -> "(" ^ atom names x ^ " " ^ operator ^ " " ^ atom names y ^ ")"
    | _ -> failwith "Js_emit: binary primitive arity"
  in
  let unary format =
    match args with
    | [ x ] -> format (atom names x)
    | _ -> failwith "Js_emit: unary primitive arity"
  in
  (* A function of the text runtime. *)
  let text_call name =
    names.text <- true;
    call name
  in
  match op with
  | Nat_add -> call "$natAdd"
  | Nat_sub -> call "$natSub"
  | Nat_mul -> call "$natMul"
  | Nat_equal -> comparison names args ~operator:"===" ~otherwise:binary
  | Nat_less -> comparison names args ~operator:"<" ~otherwise:binary
  | Nat_div_helper -> call "$divHelper"
  | Nat_mod_helper -> call "$modHelper"
  | Char_to_nat -> call "$charToNat"
  | Nat_to_char -> call "$natToChar"
  | Char_equal -> binary "==="
  | Char_property name ->
      names.text <- true;
      unary (fun x -> "$charProperty(" ^ string_literal name ^ ", " ^ x ^ ")")
  | Char_upper -> text_call "$toUpper"
  | Char_lower -> text_call "$toLower"
  | Show_char -> text_call "$showChar"
  | Show_string -> text_call "$showString"
  | Show_nat -> call "String"
  | Show_int { positive } ->
      unary (fun x ->
          "(" ^ x ^ ".tag === " ^ string_of_int positive ^ " ? String(" ^ x
          ^ ".f0) : \"-\" + String($suc(" ^ x ^ ".f0)))")
  | String_to_list { nil; cons } ->
      unary (fun x -> Printf.sprintf "$toList(%s, %d, %d)" x nil cons)
  | String_from_list { cons; _ } ->
      unary (fun x -> Printf.sprintf "$fromList(%s, %d)" x cons)
  | String_uncons { nothing; just; pair } ->
      let pair =
        match pair with
        | [| first; second |] ->
            Printf.sprintf "(c, t) => ({ %s: c, %s: t })" (property first)
              (property second)
        | _ -> failwith "Js_emit: string pair fields"
      in
      unary (fun x ->
          Printf.sprintf "$uncons(%s, %d, %d, %s)" x nothing just pair)
  | String_append -> binary "+"
  | String_equal -> binary "==="
  | Float_equal -> binary "==="
  | Float_less -> binary "<"
  | Float_le -> binary "<="
  | Float_infinite ->
      unary (fun x -> "(" ^ x ^ " === Infinity || " ^ x ^ " === -Infinity)")
  | Float_nan -> unary (fun x -> "Number.isNaN(" ^ x ^ ")")
  | Float_negative_zero -> unary (fun x -> "Object.is(" ^ x ^ ", -0)")
  | Float_safe_integer -> unary (fun x -> "Number.isSafeInteger(" ^ x ^ ")")
  | Float_add -> binary "+"
  | Float_sub -> binary "-"
  | Float_mul -> binary "*"
  | Float_div -> binary "/"
  | Float_negate -> unary (fun x -> "(-" ^ x ^ ")")
  | Float_sqrt -> call "Math.sqrt"
  | Float_from_nat -> call "Number"
  | Word_to_nat -> call "$nat"
  | Word_from_nat -> unary (fun x -> "$word($big(" ^ x ^ "))")
  | Force -> (
      match args with
      | [ x; f ] -> atom names f ^ "(" ^ atom names x ^ ")"
      | _ -> failwith "Js_emit: force arity")

(* Naturals are normalised, so [===] and [<] compare a number with a bigint
   correctly. Comparing the code points of two characters, or one with a small
   literal, reads no natural at all. *)
and comparison names args ~operator ~otherwise =
  let reads_character : Erase.expr -> bool = function
    | Primitive (Char_to_nat, _) -> true
    | _ -> false
  in
  let code_point : Erase.expr -> string option = function
    | Primitive (Char_to_nat, [ character ]) ->
        Some (atom names character ^ ".codePointAt(0)")
    | Literal (Natural digits) when String.length digits <= 7 -> Some digits
    | _ -> None
  in
  match args with
  | [ x; y ] when reads_character x || reads_character y -> (
      match (code_point x, code_point y) with
      | Some x, Some y -> "(" ^ x ^ " " ^ operator ^ " " ^ y ^ ")"
      | _ -> otherwise operator)
  | _ -> otherwise operator

(* {1 Statements} *)

(* Where statements go: whole lines at one indentation. *)
type writer = { names : names; buffer : Buffer.t; indent : string }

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

(* {1 Modules} *)

(* A lifted definition that only one closure uses, over exactly the locals
   it captured, is written back as an arrow function in place: lifting keeps
   local numbers, so the body reads the same names there. JavaScript has
   closures, and the definitions would otherwise roughly triple a module
   such as ag2o-ui's. Native code keeps them lifted. *)
let inlined program =
  let uses = Hashtbl.create 64 in
  let use id =
    Hashtbl.replace uses id
      (1 + Option.value ~default:0 (Hashtbl.find_opt uses id))
  in
  let closures = Hashtbl.create 64 in
  let rec expr (e : Erase.expr) =
    match e with
    | Constant id -> use id
    | Call (id, args) ->
        use id;
        (* A lambda applied on the spot: the captured locals, then the
           argument. *)
        (match List.rev args with
        | _ :: reversed -> Hashtbl.replace closures id (List.rev reversed)
        | [] -> ());
        List.iter expr args
    | Closure (id, captured) ->
        use id;
        Hashtbl.replace closures id captured;
        List.iter expr captured
    | Apply (fn, args) ->
        expr fn;
        List.iter expr args
    | Construct (_, args) | Primitive (_, args) -> List.iter expr args
    | Lambda (_, body) -> expr body
    | Field (record, _, _) -> expr record
    | If (c, t, f, _) -> List.iter expr [ c; t; f ]
    | Lazy_record (_, values) -> Array.iter expr values
    | Local _ | Erased | Literal _ | Foreign _ -> ()
  and stmt (s : Erase.stmt) =
    match s with
    | Return e -> expr e
    | Let (_, e, rest) ->
        expr e;
        stmt rest
    | Switch { arms; default; _ } ->
        List.iter (fun (arm : Erase.arm) -> stmt arm.body) arms;
        Option.iter stmt default
    | Literal_switch { arms; default; _ } ->
        List.iter (fun (_, body) -> stmt body) arms;
        stmt default
    | Again args -> List.iter expr args
    | Unreachable -> ()
  in
  List.iter
    (fun (d : Erase.definition) -> stmt d.body)
    (Erase.definitions program);
  List.iter
    (fun (export : Erase.export) -> use export.target)
    (Erase.exports program);
  let table = Hashtbl.create 64 in
  List.iter
    (fun (d : Erase.definition) ->
      match (d.body, Hashtbl.find_opt closures d.id, List.rev d.parameters) with
      | Erase.Return body, Some captured, bound :: reversed
        when Hashtbl.find_opt uses d.id = Some 1
             && captured
                = List.map (fun index -> Erase.Local index) (List.rev reversed)
        ->
          Hashtbl.replace table d.id (bound, body)
      | _ -> ())
    (Erase.definitions program);
  table

(* {2 Definitions} *)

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
  let inline = if inline then inlined program else Hashtbl.create 1 in
  let names = new_names ~standalone:false ~inline globals in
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
    declarations = Names.declarations ~module_name program;
  }

let expression value =
  let inline = Hashtbl.create 1 in
  expr (new_names ~standalone:true ~inline (Hashtbl.create 1)) value
