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

let local index = "v" ^ string_of_int index

let global names id =
  match Hashtbl.find_opt names.globals id with
  | Some name -> name
  | None -> failwith ("Js_emit: unnamed global " ^ string_of_int id)

let rec expr names (e : Erase.expr) =
  match e with
  | Erase.Local index -> local index
  | Erase.Erased -> "$E"
  | Erase.Literal value -> Runtime.literal value
  | Erase.Constant id -> global names id ^ "()"
  | Erase.Call (id, args) when Hashtbl.mem names.inline id -> (
      let bound, body = Hashtbl.find names.inline id in
      match List.rev args with
      | argument :: _ ->
          "((" ^ local bound ^ ") => " ^ body_expr names body ^ ")("
          ^ expr names argument ^ ")"
      | [] -> failwith "Js_emit: inlined call without an argument")
  | Erase.Call
      ( id,
        (Erase.Primitive (Erase.String_to_list { nil; cons }, [ text ]) :: rest
         as args) ) -> (
      match fold names ~nil ~cons id with
      | Some _ ->
          Printf.sprintf "%s$chars%d_%d(%s)" (global names id) nil cons
            (arguments names (text :: rest))
      | None -> global names id ^ "(" ^ arguments names args ^ ")")
  | Erase.Call (id, args) -> global names id ^ "(" ^ arguments names args ^ ")"
  | Erase.Apply (fn, args) ->
      let head =
        match fn with
        | Erase.Local _ | Erase.Call _ | Erase.Constant _ | Erase.Apply _ ->
            expr names fn
        | _ -> "(" ^ expr names fn ^ ")"
      in
      head
      ^ String.concat "" (List.map (fun a -> "(" ^ expr names a ^ ")") args)
  | Erase.If (condition, yes, no, _) ->
      "(" ^ atom names condition ^ " ? " ^ expr names yes ^ " : "
      ^ expr names no ^ ")"
  | Erase.Closure (id, _) when Hashtbl.mem names.inline id ->
      let bound, body = Hashtbl.find names.inline id in
      "((" ^ local bound ^ ") => " ^ body_expr names body ^ ")"
  | Erase.Closure (id, []) -> global names id
  | Erase.Closure (id, captured) ->
      "(($a) => " ^ global names id ^ "(" ^ arguments names captured ^ ", $a))"
  | Erase.Lambda (index, body) ->
      "((" ^ local index ^ ") => " ^ body_expr names body ^ ")"
  | Erase.Construct (shape, args) -> construct names shape args
  | Erase.Field (record, _, name) -> atom names record ^ access name
  | Erase.Primitive (op, args) -> primitive names op args
  | Erase.Foreign code -> "(" ^ code ^ ")"
  | Erase.Lazy_record (fields, values) ->
      "$lazyRecord(["
      ^ String.concat ", " (Array.to_list (Array.map string_literal fields))
      ^ "], ["
      ^ String.concat ", "
          (Array.to_list
             (Array.map (fun v -> "() => " ^ body_expr names v) values))
      ^ "])"

(* An arrow body that is an object literal needs parentheses. *)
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

and body_expr names e =
  match e with
  | Erase.Construct (Erase.Record _, _) | Erase.Construct (Erase.Tagged _, _) ->
      "(" ^ expr names e ^ ")"
  | _ -> expr names e

and atom names e =
  match e with
  | Erase.Local _ | Erase.Call _ | Erase.Constant _ | Erase.Field _ ->
      expr names e
  | _ -> "(" ^ expr names e ^ ")"

and arguments names args = String.concat ", " (List.map (expr names) args)

and construct names shape args =
  match (shape, args) with
  | Erase.Natural_zero, _ -> "0"
  | Erase.Natural_suc, [ x ] -> "$suc(" ^ expr names x ^ ")"
  | Erase.Boolean_constructor b, _ -> if b then "true" else "false"
  | Erase.Tagged { tag; fields = 0; _ }, _ ->
      if names.standalone then "{ tag: " ^ string_of_int tag ^ " }"
      else (
        Hashtbl.replace names.nullary tag ();
        "$k" ^ string_of_int tag)
  | Erase.Tagged { tag; _ }, args ->
      "{ tag: " ^ string_of_int tag
      ^ String.concat ""
          (List.mapi
             (fun i a -> ", f" ^ string_of_int i ^ ": " ^ expr names a)
             args)
      ^ " }"
  | Erase.Record { names = fields; _ }, args ->
      "{ "
      ^ String.concat ", "
          (List.mapi
             (fun i a -> property fields.(i) ^ ": " ^ expr names a)
             args)
      ^ " }"
  | Erase.Natural_suc, _ -> failwith "Js_emit: successor arity"

and primitive names op args =
  let a = List.map (atom names) args in
  let call name =
    name ^ "(" ^ String.concat ", " (List.map (expr names) args) ^ ")"
  in
  let binary operator =
    match a with
    | [ x; y ] -> "(" ^ x ^ " " ^ operator ^ " " ^ y ^ ")"
    | _ -> failwith "Js_emit: binary primitive arity"
  in
  let unary f =
    match a with [ x ] -> f x | _ -> failwith "Js_emit: unary primitive arity"
  in
  match (op : Erase.primitive) with
  | Erase.Nat_add -> call "$natAdd"
  | Erase.Nat_sub -> call "$natSub"
  | Erase.Nat_mul -> call "$natMul"
  (* Naturals are normalised, so [===] and [<] compare a number with a
     bigint correctly. Comparing the code points of two characters, or one
     with a small literal, reads no natural at all. *)
  | Erase.Nat_equal | Erase.Nat_less -> (
      let operator = if op = Erase.Nat_equal then " === " else " < " in
      let code e =
        match e with
        | Erase.Primitive (Erase.Char_to_nat, [ c ]) ->
            Some (atom names c ^ ".codePointAt(0)")
        | Erase.Literal (Erase.Natural digits) when String.length digits <= 7 ->
            Some digits
        | _ -> None
      in
      match args with
      | [ (Erase.Primitive (Erase.Char_to_nat, _) as x); y ]
      | [ y; (Erase.Primitive (Erase.Char_to_nat, _) as x) ] -> (
          match (code x, code y) with
          | Some cx, Some cy ->
              let left, right =
                if List.hd args == x then (cx, cy) else (cy, cx)
              in
              "(" ^ left ^ operator ^ right ^ ")"
          | _ -> binary (String.trim operator))
      | _ -> binary (String.trim operator))
  | Erase.Nat_div_helper -> call "$divHelper"
  | Erase.Nat_mod_helper -> call "$modHelper"
  | Erase.Char_to_nat -> call "$charToNat"
  | Erase.Nat_to_char -> call "$natToChar"
  | Erase.Char_equal -> binary "==="
  | Erase.Char_property name ->
      names.text <- true;
      unary (fun x -> "$charProperty(" ^ string_literal name ^ ", " ^ x ^ ")")
  | Erase.Char_upper ->
      names.text <- true;
      call "$toUpper"
  | Erase.Char_lower ->
      names.text <- true;
      call "$toLower"
  | Erase.Show_char ->
      names.text <- true;
      call "$showChar"
  | Erase.Show_string ->
      names.text <- true;
      call "$showString"
  | Erase.Show_nat -> call "String"
  | Erase.Show_int { positive } ->
      unary (fun x ->
          "(" ^ x ^ ".tag === " ^ string_of_int positive ^ " ? String(" ^ x
          ^ ".f0) : \"-\" + String($suc(" ^ x ^ ".f0)))")
  | Erase.String_to_list { nil; cons } ->
      unary (fun x -> Printf.sprintf "$toList(%s, %d, %d)" x nil cons)
  | Erase.String_from_list { cons; _ } ->
      unary (fun x -> Printf.sprintf "$fromList(%s, %d)" x cons)
  | Erase.String_uncons { nothing; just; pair } ->
      let pair =
        match pair with
        | [| first; second |] ->
            Printf.sprintf "(c, t) => ({ %s: c, %s: t })" (property first)
              (property second)
        | _ -> failwith "Js_emit: string pair fields"
      in
      unary (fun x ->
          Printf.sprintf "$uncons(%s, %d, %d, %s)" x nothing just pair)
  | Erase.String_append -> binary "+"
  | Erase.String_equal -> binary "==="
  | Erase.Float_equal -> binary "==="
  | Erase.Float_less -> binary "<"
  | Erase.Float_le -> binary "<="
  | Erase.Float_infinite ->
      unary (fun x -> "(" ^ x ^ " === Infinity || " ^ x ^ " === -Infinity)")
  | Erase.Float_nan -> unary (fun x -> "Number.isNaN(" ^ x ^ ")")
  | Erase.Float_negative_zero -> unary (fun x -> "Object.is(" ^ x ^ ", -0)")
  | Erase.Float_safe_integer ->
      unary (fun x -> "Number.isSafeInteger(" ^ x ^ ")")
  | Erase.Float_add -> binary "+"
  | Erase.Float_sub -> binary "-"
  | Erase.Float_mul -> binary "*"
  | Erase.Float_div -> binary "/"
  | Erase.Float_negate -> unary (fun x -> "(-" ^ x ^ ")")
  | Erase.Float_sqrt -> call "Math.sqrt"
  | Erase.Float_from_nat -> call "Number"
  | Erase.Word_to_nat -> call "$nat"
  | Erase.Word_from_nat -> unary (fun x -> "$word($big(" ^ x ^ "))")
  | Erase.Force -> (
      match a with
      | [ x; f ] -> f ^ "(" ^ x ^ ")"
      | _ -> failwith "Js_emit: force arity")

(* {1 Statements} *)

let rec stmt names buffer indent (s : Erase.stmt) =
  let line text =
    Buffer.add_string buffer indent;
    Buffer.add_string buffer text;
    Buffer.add_char buffer '\n'
  in
  let block indent body = stmt names buffer indent body in
  let binds scrutinee (arm : Erase.arm) inner =
    List.iter
      (fun (index, field) ->
        Buffer.add_string buffer inner;
        Buffer.add_string buffer
          ("const " ^ local index ^ " = " ^ local scrutinee ^ access field
         ^ ";\n"))
      arm.binds
  in
  match s with
  | Erase.Return e -> line ("return " ^ expr names e ^ ";")
  | Erase.Let (index, e, rest) ->
      line ("const " ^ local index ^ " = " ^ expr names e ^ ";");
      stmt names buffer indent rest
  | Erase.Unreachable -> line "return $unreachable();"
  | Erase.Again (Erase.Local first :: _ as args) when names.fused = Some first
    ->
      (* The rest of the list is the next code point. *)
      let temporaries = List.tl (List.mapi (fun i a -> (i, a)) args) in
      line "{";
      List.iter
        (fun (i, a) ->
          line ("  const t" ^ string_of_int i ^ " = " ^ expr names a ^ ";"))
        temporaries;
      List.iter
        (fun (i, _) ->
          line ("  a" ^ string_of_int i ^ " = t" ^ string_of_int i ^ ";"))
        temporaries;
      line "  $i = $next;";
      line "  continue;";
      line "}"
  | Erase.Again args ->
      let temporaries = List.mapi (fun i a -> (i, a)) args in
      line "{";
      List.iter
        (fun (i, a) ->
          line ("  const t" ^ string_of_int i ^ " = " ^ expr names a ^ ";"))
        temporaries;
      List.iter
        (fun (i, _) ->
          line ("  a" ^ string_of_int i ^ " = t" ^ string_of_int i ^ ";"))
        temporaries;
      line "  continue;";
      line "}"
  | Erase.Literal_switch { scrutinee; arms; default } ->
      List.iteri
        (fun i (value, body) ->
          line
            ((if i = 0 then "if (" else "} else if (")
            ^ local scrutinee ^ " === " ^ Runtime.literal value ^ ") {");
          block (indent ^ "  ") body)
        arms;
      if arms = [] then block indent default
      else (
        line "} else {";
        block (indent ^ "  ") default;
        line "}")
  | Erase.Switch { scrutinee; kind; arms; default; _ } -> (
      let inner = indent ^ "  " in
      let find tag =
        List.find_opt (fun (arm : Erase.arm) -> arm.tag = tag) arms
      in
      let fallback =
        match default with Some d -> d | None -> Erase.Unreachable
      in
      let two_way test ~yes ~no ~yes_binds =
        line ("if (" ^ test ^ ") {");
        (match yes with
        | Some (arm : Erase.arm) ->
            yes_binds arm;
            block inner arm.body
        | None -> block inner fallback);
        line "} else {";
        (match no with
        | Some (arm : Erase.arm) -> block inner arm.body
        | None -> block inner fallback);
        line "}"
      in
      match kind with
      | Erase.Natural_switch ->
          (* The successor arm binds its predecessor. *)
          line ("if (" ^ local scrutinee ^ " === 0) {");
          (match find 0 with
          | Some arm -> block inner arm.body
          | None -> block inner fallback);
          line "} else {";
          (match find 1 with
          | Some arm ->
              List.iter
                (fun (index, _) ->
                  Buffer.add_string buffer
                    (inner ^ "const " ^ local index ^ " = $pred("
                   ^ local scrutinee ^ ");\n"))
                arm.binds;
              block inner arm.body
          | None -> block inner fallback);
          line "}"
      | Erase.Boolean_switch ->
          two_way (local scrutinee) ~yes:(find 1) ~no:(find 0) ~yes_binds:ignore
      | Erase.Record_split -> (
          match arms with
          | [ arm ] ->
              binds scrutinee arm indent;
              block indent arm.body
          | _ -> block indent fallback)
      | Erase.Tagged_switch -> (
          match (arms, default) with
          | [ arm ], None ->
              binds scrutinee arm indent;
              block indent arm.body
          | _ ->
              line ("switch (" ^ local scrutinee ^ ".tag) {");
              List.iter
                (fun (arm : Erase.arm) ->
                  line ("  case " ^ string_of_int arm.tag ^ ": {");
                  binds scrutinee arm (inner ^ "  ");
                  block (inner ^ "  ") arm.body;
                  line "  }")
                arms;
              line "  default:";
              block (inner ^ "  ") fallback;
              line "}"))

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
    | Erase.Constant id -> use id
    | Erase.Call (id, args) ->
        use id;
        (* A lambda applied on the spot: the captured locals, then the
           argument. *)
        (match List.rev args with
        | _ :: reversed -> Hashtbl.replace closures id (List.rev reversed)
        | [] -> ());
        List.iter expr args
    | Erase.Closure (id, captured) ->
        use id;
        Hashtbl.replace closures id captured;
        List.iter expr captured
    | Erase.Apply (fn, args) ->
        expr fn;
        List.iter expr args
    | Erase.Construct (_, args) | Erase.Primitive (_, args) ->
        List.iter expr args
    | Erase.Lambda (_, body) -> expr body
    | Erase.Field (record, _, _) -> expr record
    | Erase.If (c, t, f, _) -> List.iter expr [ c; t; f ]
    | Erase.Lazy_record (_, values) -> Array.iter expr values
    | Erase.Local _ | Erase.Erased | Erase.Literal _ | Erase.Foreign _ -> ()
  and stmt (s : Erase.stmt) =
    match s with
    | Erase.Return e -> expr e
    | Erase.Let (_, e, rest) ->
        expr e;
        stmt rest
    | Erase.Switch { arms; default; _ } ->
        List.iter (fun (arm : Erase.arm) -> stmt arm.body) arms;
        Option.iter stmt default
    | Erase.Literal_switch { arms; default; _ } ->
        List.iter (fun (_, body) -> stmt body) arms;
        stmt default
    | Erase.Again args -> List.iter expr args
    | Erase.Unreachable -> ()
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

let emit ?(inline = true) ~module_name program =
  let globals, exports = Names.name_tables program in
  let names =
    {
      globals;
      nullary = Hashtbl.create 8;
      standalone = false;
      text = false;
      inline = (if inline then inlined program else Hashtbl.create 1);
      definitions = Hashtbl.create 64;
      folds = Hashtbl.create 8;
      fused = None;
    }
  in
  List.iter
    (fun (d : Erase.definition) -> Hashtbl.replace names.definitions d.id d)
    (Erase.definitions program);
  let body = Buffer.create 4096 in
  List.iter
    (fun (d : Erase.definition) ->
      if not (Hashtbl.mem names.inline d.id) then (
        let name = global names d.id in
        Buffer.add_string body
          ("// "
          ^ String.map (fun c -> if c = '\n' then ' ' else c) d.agda_name
          ^ "\n");
        match d.parameters with
        | [] ->
            Buffer.add_string body
              ("let " ^ name ^ "$v = $U;\nfunction " ^ name ^ "() {\n");
            Buffer.add_string body
              ("  if (" ^ name ^ "$v === $U) " ^ name ^ "$v = " ^ name
             ^ "$init();\n");
            Buffer.add_string body
              ("  return " ^ name ^ "$v;\n}\nfunction " ^ name ^ "$init() {\n");
            stmt names body "  " d.body;
            Buffer.add_string body "}\n"
        | parameters when d.loops ->
            Buffer.add_string body
              ("function " ^ name ^ "("
              ^ String.concat ", "
                  (List.mapi (fun i _ -> "a" ^ string_of_int i) parameters)
              ^ ") {\n  for (;;) {\n");
            List.iteri
              (fun i p ->
                Buffer.add_string body
                  ("    const " ^ local p ^ " = a" ^ string_of_int i ^ ";\n"))
              parameters;
            stmt names body "    " d.body;
            Buffer.add_string body "  }\n}\n"
        | parameters ->
            Buffer.add_string body
              ("function " ^ name ^ "("
              ^ String.concat ", " (List.map local parameters)
              ^ ") {\n");
            stmt names body "  " d.body;
            Buffer.add_string body "}\n"))
    (Erase.definitions program);
  (* Each fold used on a string, as a loop over its code points; a loop may
     use further folds. *)
  let emitted = Hashtbl.create 8 in
  let rec emit_folds () =
    let pending =
      Hashtbl.fold
        (fun key found acc ->
          match found with
          | Some fold when not (Hashtbl.mem emitted key) -> (key, fold) :: acc
          | _ -> acc)
        names.folds []
      |> List.sort compare
    in
    if pending <> [] then (
      List.iter
        (fun (((id, nil, cons) as key), (fold : Erase.string_fold)) ->
          Hashtbl.replace emitted key ();
          let d = Hashtbl.find names.definitions id in
          let rest = List.tl d.parameters in
          Printf.bprintf body
            "function %s$chars%d_%d($s%s) {\n  let $i = 0;\n  for (;;) {\n"
            (global names id) nil cons
            (String.concat ""
               (List.mapi (fun i _ -> ", a" ^ string_of_int (i + 1)) rest));
          List.iteri
            (fun i p ->
              Printf.bprintf body "    const %s = a%d;\n" (local p) (i + 1))
            rest;
          Buffer.add_string body "    if ($i >= $s.length) {\n";
          names.fused <- None;
          stmt names body "      " fold.on_nil;
          Buffer.add_string body
            "    }\n\
            \    const $cp = $s.codePointAt($i);\n\
            \    const $next = $i + ($cp > 0xffff ? 2 : 1);\n";
          Option.iter
            (fun head ->
              Printf.bprintf body "    const %s = String.fromCodePoint($cp);\n"
                (local head))
            fold.head;
          names.fused <- Some fold.tail;
          stmt names body "    " fold.on_cons;
          names.fused <- None;
          Buffer.add_string body "  }\n}\n")
        pending;
      emit_folds ())
  in
  emit_folds ();
  let output = Buffer.create (Buffer.length body + 4096) in
  let add text = Buffer.add_string output text in
  add (generated_header ~module_name);
  (match Erase.trusted program with
  | [] -> add "// Trusted foreign bindings: none.\n"
  | trusted ->
      add ("// Trusted foreign bindings: " ^ String.concat ", " trusted ^ ".\n"));
  add Runtime.runtime;
  if names.text then (
    add (Lazy.force Runtime.unicode_tables);
    add Runtime.text_runtime);
  List.iter (fun block -> add (block ^ "\n")) (Erase.blocks program);
  Hashtbl.fold (fun tag () acc -> tag :: acc) names.nullary []
  |> List.sort compare
  |> List.iter (fun tag ->
         add
           ("const $k" ^ string_of_int tag ^ " = Object.freeze({ tag: "
          ^ string_of_int tag ^ " });\n"));
  Buffer.add_buffer output body;
  let functions, constants =
    List.partition
      (fun (_, (export : Erase.export)) ->
        match export.ty with Erase.Ty_function _ -> true | _ -> false)
      exports
  in
  List.iter
    (fun (name, (export : Erase.export)) ->
      add ("export const " ^ name ^ " = " ^ global names export.target ^ "();\n"))
    constants;
  add "export { natToNumber, natFromNumber, natCompare };\n";
  if functions <> [] then
    add
      ("export { "
      ^ String.concat ", "
          (List.map
             (fun (name, (export : Erase.export)) ->
               let internal = global names export.target in
               if String.equal internal name then name
               else internal ^ " as " ^ name)
             functions)
      ^ " };\n");
  {
    javascript = Buffer.contents output;
    declarations = Names.declarations ~module_name program;
  }

let expression value =
  expr
    {
      globals = Hashtbl.create 1;
      nullary = Hashtbl.create 1;
      standalone = true;
      text = false;
      inline = Hashtbl.create 1;
      definitions = Hashtbl.create 1;
      folds = Hashtbl.create 1;
      fused = None;
    }
    value
