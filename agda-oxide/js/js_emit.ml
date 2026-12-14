type output = { javascript : string; declarations : string }

let reserved =
  [
    "arguments";
    "await";
    "break";
    "case";
    "catch";
    "class";
    "const";
    "continue";
    "debugger";
    "default";
    "delete";
    "do";
    "else";
    "enum";
    "eval";
    "export";
    "extends";
    "false";
    "finally";
    "for";
    "function";
    "if";
    "implements";
    "import";
    "in";
    "instanceof";
    "interface";
    "let";
    "new";
    "null";
    "package";
    "private";
    "protected";
    "public";
    "return";
    "static";
    "super";
    "switch";
    "this";
    "throw";
    "true";
    "try";
    "typeof";
    "undefined";
    "var";
    "void";
    "while";
    "with";
    "yield";
    "NaN";
    "Infinity";
    "Object";
    "String";
    "BigInt";
    "Number";
    "Math";
    "Symbol";
    "Array";
    "Error";
  ]

let code_points text f =
  let length = String.length text in
  let rec go index =
    if index < length then (
      let decoded = String.get_utf_8_uchar text index in
      f (Uchar.to_int (Uchar.utf_decode_uchar decoded));
      go (index + Uchar.utf_decode_length decoded))
  in
  go 0

let mangle text =
  let output = Buffer.create (String.length text) in
  code_points text (fun scalar ->
      match scalar with
      | _
        when (scalar >= 0x41 && scalar <= 0x5a)
             || (scalar >= 0x61 && scalar <= 0x7a)
             || (scalar >= 0x30 && scalar <= 0x39)
             || scalar = 0x5f ->
          Buffer.add_char output (Char.chr scalar)
      | _ when scalar > 0x7f && Unicode.is_alpha scalar ->
          Buffer.add_utf_8_uchar output (Uchar.of_int scalar)
      | 0x2d -> Buffer.add_char output '_'
      | 0x2e -> Buffer.add_char output '$'
      | _ -> Printf.bprintf output "$%x$" scalar);
  let name = Buffer.contents output in
  let name =
    if name = "" then "$"
    else match name.[0] with '0' .. '9' -> "$" ^ name | _ -> name
  in
  if List.mem name reserved then name ^ "$" else name

(* Distinct names in first-come order. *)
let uniquely used base =
  let rec pick n =
    let candidate = if n = 0 then base else base ^ "$" ^ string_of_int n in
    if Hashtbl.mem used candidate then pick (n + 1)
    else (
      Hashtbl.replace used candidate ();
      candidate)
  in
  pick 0

let string_literal text =
  let output = Buffer.create (String.length text + 2) in
  Buffer.add_char output '"';
  code_points text (fun scalar ->
      match scalar with
      | 0x22 -> Buffer.add_string output "\\\""
      | 0x5c -> Buffer.add_string output "\\\\"
      | 0x0a -> Buffer.add_string output "\\n"
      | 0x0d -> Buffer.add_string output "\\r"
      | 0x09 -> Buffer.add_string output "\\t"
      | _ when scalar >= 0x20 && scalar < 0x7f ->
          Buffer.add_char output (Char.chr scalar)
      | _ -> Printf.bprintf output "\\u{%x}" scalar);
  Buffer.add_char output '"';
  Buffer.contents output

let character_literal scalar =
  let buffer = Buffer.create 4 in
  Buffer.add_utf_8_uchar buffer (Uchar.of_int scalar);
  string_literal (Buffer.contents buffer)

let float_literal x =
  if Float.is_nan x then "NaN"
  else if Float.is_infinite x then if x < 0. then "(-Infinity)" else "Infinity"
  else if x = 0. && Float.sign_bit x then "(-0)"
  else
    let text = Printf.sprintf "%.17g" x in
    if x < 0. then "(" ^ text ^ ")" else text

let identifier_like name =
  name <> ""
  && (match name.[0] with
     | 'A' .. 'Z' | 'a' .. 'z' | '_' | '$' -> true
     | _ -> false)
  && String.for_all
       (function
         | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' | '$' -> true | _ -> false)
       name
  && not (List.mem name reserved)

let property name = if identifier_like name then name else string_literal name

let access name =
  if identifier_like name then "." ^ name else "[" ^ string_literal name ^ "]"

(* {1 The runtime} *)

let runtime =
  {|const $E = function $E() { return $E; };
const $U = Symbol("unset");
function $unreachable() { throw new Error("agda-oxide: reached a clause the checker proved unreachable"); }
function $natSub(a, b) { return a > b ? a - b : 0n; }
function $divHelper(k, m, n, j) { return n > j ? k + 1n + (n - j - 1n) / (m + 1n) : k; }
function $modHelper(k, m, n, j) { return n > j ? (n - j - 1n) % (m + 1n) : k + n; }
function $natToChar(n) { let c = Number(n % 1114112n); if (c >= 0xd800 && c <= 0xdfff) c = 0xfffd; return String.fromCodePoint(c); }
function $charToNat(c) { return BigInt(c.codePointAt(0)); }
const $props = {
  isLower: /^\p{Ll}$/u, isAlpha: /^\p{L}$/u, isPrint: /^[^\p{Cc}\p{Cf}\p{Cs}\p{Co}\p{Cn}\p{Zl}\p{Zp}]$/u,
};
function $charProperty(name, c) {
  const n = c.codePointAt(0);
  switch (name) {
    case "isDigit": return n >= 48 && n <= 57;
    case "isHexDigit": return (n >= 48 && n <= 57) || ((n | 32) >= 97 && (n | 32) <= 102);
    case "isAscii": return n < 128;
    case "isLatin1": return n < 256;
    case "isSpace": return n === 32 || (n >= 9 && n <= 13) || n === 0xa0 || (n > 0xff && /^\p{Zs}$/u.test(c));
    default: return $props[name].test(c);
  }
}
function $simpleCase(c, mapped) { return Array.from(mapped).length === 1 ? mapped : c; }
const $controls = ["NUL","SOH","STX","ETX","EOT","ENQ","ACK","a","b","t","n","v","f","r","SO","SI","DLE","DC1","DC2","DC3","DC4","NAK","SYN","ETB","CAN","EM","SUB","ESC","FS","GS","RS","US"];
function $escape(n) {
  if (n === 34) return "\\\"";
  if (n === 92) return "\\\\";
  if (n === 127) return "\\DEL";
  if (n < 32) return "\\" + $controls[n];
  if (n > 127 && !$props.isPrint.test(String.fromCodePoint(n))) return "\\" + n;
  return null;
}
function $showChar(c) { const e = $escape(c.codePointAt(0)); return "'" + (e === null ? c : e) + "'"; }
function $showString(s) {
  const cs = Array.from(s); let out = "\"";
  for (let i = 0; i < cs.length; i++) {
    const n = cs[i].codePointAt(0); const e = $escape(n);
    if (e === null) { out += cs[i]; continue; }
    out += e;
    const next = i + 1 < cs.length ? cs[i + 1] : "";
    if ((n === 14 && next === "H") || (n > 127 && next >= "0" && next <= "9" && next.length === 1)) out += "\\&";
  }
  return out + "\"";
}
function $toList(s, nil, cons) { const cs = Array.from(s); let r = { tag: nil }; for (let i = cs.length - 1; i >= 0; i--) r = { tag: cons, f0: cs[i], f1: r }; return r; }
function $fromList(l, cons) { let s = ""; while (l.tag === cons) { s += l.f0; l = l.f1; } return s; }
function $uncons(s, nothing, just, pair) { if (s === "") return { tag: nothing }; const c = String.fromCodePoint(s.codePointAt(0)); return { tag: just, f0: pair(c, s.slice(c.length)) }; }
function $word(n) { return n & 0xffffffffffffffffn; }
function $lazyRecord(names, thunks) {
  const r = {};
  names.forEach((name, i) => {
    let v = $U;
    Object.defineProperty(r, name, { enumerable: true, get() { if (v === $U) v = thunks[i](); return v; } });
  });
  return r;
}
|}

(* {1 Expressions} *)

type names = {
  globals : (int, string) Hashtbl.t;
  nullary : (int, unit) Hashtbl.t;
  standalone : bool;
}

let local index = "v" ^ string_of_int index

let global names id =
  match Hashtbl.find_opt names.globals id with
  | Some name -> name
  | None -> failwith ("Js_emit: unnamed global " ^ string_of_int id)

let literal (value : Erase.literal) =
  match value with
  | Erase.Natural digits -> digits ^ "n"
  | Erase.Text text -> string_literal text
  | Erase.Character scalar -> character_literal scalar
  | Erase.Float x -> float_literal x
  | Erase.Word digits -> digits ^ "n"
  | Erase.Boolean b -> if b then "true" else "false"

let rec expr names (e : Erase.expr) =
  match e with
  | Erase.Local index -> local index
  | Erase.Erased -> "$E"
  | Erase.Literal value -> literal value
  | Erase.Constant id -> global names id ^ "()"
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
  | Erase.If (condition, yes, no) ->
      "(" ^ atom names condition ^ " ? " ^ expr names yes ^ " : "
      ^ expr names no ^ ")"
  | Erase.Closure (id, []) -> global names id
  | Erase.Closure (id, captured) ->
      "(($a) => " ^ global names id ^ "(" ^ arguments names captured ^ ", $a))"
  | Erase.Lambda (index, body) ->
      "((" ^ local index ^ ") => " ^ body_expr names body ^ ")"
  | Erase.Construct (shape, args) -> construct names shape args
  | Erase.Field (record, name) -> atom names record ^ access name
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
  | Erase.Natural_zero, _ -> "0n"
  | Erase.Natural_suc, [ x ] -> "(" ^ expr names x ^ " + 1n)"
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
  | Erase.Nat_add -> binary "+"
  | Erase.Nat_sub -> call "$natSub"
  | Erase.Nat_mul -> binary "*"
  | Erase.Nat_equal -> binary "==="
  | Erase.Nat_less -> binary "<"
  | Erase.Nat_div_helper -> call "$divHelper"
  | Erase.Nat_mod_helper -> call "$modHelper"
  | Erase.Char_to_nat -> call "$charToNat"
  | Erase.Nat_to_char -> call "$natToChar"
  | Erase.Char_equal -> binary "==="
  | Erase.Char_property name ->
      unary (fun x -> "$charProperty(" ^ string_literal name ^ ", " ^ x ^ ")")
  | Erase.Char_upper ->
      unary (fun x -> "$simpleCase(" ^ x ^ ", " ^ x ^ ".toUpperCase())")
  | Erase.Char_lower ->
      unary (fun x -> "$simpleCase(" ^ x ^ ", " ^ x ^ ".toLowerCase())")
  | Erase.Show_char -> call "$showChar"
  | Erase.Show_string -> call "$showString"
  | Erase.Show_nat -> call "String"
  | Erase.Show_int { positive } ->
      unary (fun x ->
          "(" ^ x ^ ".tag === " ^ string_of_int positive ^ " ? String(" ^ x
          ^ ".f0) : \"-\" + String(" ^ x ^ ".f0 + 1n))")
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
  | Erase.Word_to_nat -> unary Fun.id
  | Erase.Word_from_nat -> call "$word"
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
            ^ local scrutinee ^ " === " ^ literal value ^ ") {");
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
          line ("if (" ^ local scrutinee ^ " === 0n) {");
          (match find 0 with
          | Some arm -> block inner arm.body
          | None -> block inner fallback);
          line "} else {";
          (match find 1 with
          | Some arm ->
              List.iter
                (fun (index, _) ->
                  Buffer.add_string buffer
                    (inner ^ "const " ^ local index ^ " = " ^ local scrutinee
                   ^ " - 1n;\n"))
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

(* Internal names come first, then exports, so an exported constant never
   shadows a definition. *)
let name_tables program =
  let used = Hashtbl.create 64 in
  List.iter (fun name -> Hashtbl.replace used name ()) reserved;
  let globals = Hashtbl.create 64 in
  List.iter
    (fun (d : Erase.definition) ->
      Hashtbl.replace globals d.id (uniquely used (mangle d.agda_name)))
    (Erase.definitions program);
  let exports =
    List.map
      (fun (export : Erase.export) ->
        let internal = Hashtbl.find_opt globals export.target in
        let base = mangle export.name in
        let name =
          match (internal, export.ty) with
          | Some internal, Erase.Ty_function _ when String.equal internal base
            ->
              base
          | _ -> uniquely used base
        in
        (name, export))
      (Erase.exports program)
  in
  (globals, exports)

let export_name_table program = snd (name_tables program)

let export_names program =
  List.map
    (fun (name, (export : Erase.export)) -> (name, export.name))
    (export_name_table program)

let rec ts_type datatypes (ty : Erase.ty) =
  match ty with
  | Erase.Ty_natural | Erase.Ty_word -> "bigint"
  | Erase.Ty_boolean -> "boolean"
  | Erase.Ty_string | Erase.Ty_character -> "string"
  | Erase.Ty_float -> "number"
  | Erase.Ty_variable name -> name
  | Erase.Ty_data (id, args) -> (
      match Hashtbl.find_opt datatypes id with
      | None -> "unknown"
      | Some name ->
          if args = [] then name
          else
            name ^ "<"
            ^ String.concat ", " (List.map (ts_type datatypes) args)
            ^ ">")
  | Erase.Ty_function (params, result) ->
      "("
      ^ String.concat ", "
          (List.mapi
             (fun i p -> "a" ^ string_of_int i ^ ": " ^ ts_type datatypes p)
             params)
      ^ ") => " ^ ts_type datatypes result
  | Erase.Ty_closure (argument, result) ->
      "((x: " ^ ts_type datatypes argument ^ ") => " ^ ts_type datatypes result
      ^ ")"
  | Erase.Ty_unknown -> "unknown"

let rec ground (ty : Erase.ty) : Erase.ty =
  match ty with
  | Erase.Ty_variable _ -> Erase.Ty_unknown
  | Erase.Ty_data (id, args) -> Erase.Ty_data (id, List.map ground args)
  | Erase.Ty_function (params, result) ->
      Erase.Ty_function (List.map ground params, ground result)
  | Erase.Ty_closure (a, b) -> Erase.Ty_closure (ground a, ground b)
  | other -> other

let declarations ~module_name program =
  let buffer = Buffer.create 1024 in
  let add text = Buffer.add_string buffer text in
  add
    ("// Generated by ag2o from the Agda module " ^ module_name
   ^ ". Do not edit.\n");
  let used = Hashtbl.create 16 in
  let datatypes = Hashtbl.create 16 in
  List.iter
    (fun (data : Erase.datatype) ->
      let short =
        match String.rindex_opt data.data_name '.' with
        | Some at ->
            String.sub data.data_name (at + 1)
              (String.length data.data_name - at - 1)
        | None -> data.data_name
      in
      Hashtbl.replace datatypes data.data_id (uniquely used (mangle short)))
    (Erase.datatypes program);
  List.iter
    (fun (data : Erase.datatype) ->
      let name = Hashtbl.find datatypes data.data_id in
      let generics =
        if data.generics = [] then ""
        else "<" ^ String.concat ", " data.generics ^ ">"
      in
      let alternative (constructor, (shape : Erase.shape), fields) =
        let fields = List.map (ts_type datatypes) fields in
        match shape with
        | Erase.Tagged { tag; _ } ->
            "{ readonly tag: " ^ string_of_int tag
            ^ String.concat ""
                (List.mapi
                   (fun i f -> "; readonly f" ^ string_of_int i ^ ": " ^ f)
                   fields)
            ^ " } /* " ^ constructor ^ " */"
        | Erase.Record { names; _ } ->
            "{ "
            ^ String.concat "; "
                (List.mapi
                   (fun i f ->
                     "readonly "
                     ^ property
                         (if i < Array.length names then names.(i) else "_")
                     ^ ": " ^ f)
                   fields)
            ^ " }"
        | _ -> "unknown"
      in
      let alternatives = List.map alternative data.constructors in
      add
        ("/** " ^ data.data_name ^ " */\nexport type " ^ name ^ generics
       ^ " =\n  | "
        ^ (if alternatives = [] then "never"
           else String.concat "\n  | " alternatives)
        ^ ";\n"))
    (Erase.datatypes program);
  List.iter
    (fun (name, (export : Erase.export)) ->
      match export.ty with
      | Erase.Ty_function (params, result) ->
          let generics =
            if export.generic = [] then ""
            else "<" ^ String.concat ", " export.generic ^ ">"
          in
          add
            ("export declare function " ^ name ^ generics ^ "("
            ^ String.concat ", "
                (List.mapi
                   (fun i p ->
                     "a" ^ string_of_int i ^ ": " ^ ts_type datatypes p)
                   params)
            ^ "): " ^ ts_type datatypes result ^ ";\n")
      | ty ->
          add
            ("export declare const " ^ name ^ ": "
            ^ ts_type datatypes (ground ty)
            ^ ";\n"))
    (export_name_table program);
  Buffer.contents buffer

let emit ~module_name program =
  let globals, exports = name_tables program in
  let names = { globals; nullary = Hashtbl.create 8; standalone = false } in
  let body = Buffer.create 4096 in
  List.iter
    (fun (d : Erase.definition) ->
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
          Buffer.add_string body "}\n")
    (Erase.definitions program);
  let output = Buffer.create (Buffer.length body + 4096) in
  let add text = Buffer.add_string output text in
  add
    ("// Generated by ag2o from the Agda module " ^ module_name
   ^ ". Do not edit.\n");
  (match Erase.trusted program with
  | [] -> add "// Trusted foreign bindings: none.\n"
  | trusted ->
      add ("// Trusted foreign bindings: " ^ String.concat ", " trusted ^ ".\n"));
  add runtime;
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
    declarations = declarations ~module_name program;
  }

let expression value =
  expr
    {
      globals = Hashtbl.create 1;
      nullary = Hashtbl.create 1;
      standalone = true;
    }
    value
