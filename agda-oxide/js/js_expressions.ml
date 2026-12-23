module Names = Js_names
module Runtime = Js_runtime

let string_literal, property, access = Names.(string_literal, property, access)

(* {1 What expressions refer to} *)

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

(* {1 Expressions} *)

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
