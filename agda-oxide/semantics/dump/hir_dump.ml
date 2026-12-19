module Output = Hir_output

type error = Output.error = Output_limit | Node_limit | Depth_limit

let error_message = Output.error_message
let add, visit, space = Output.(add, visit, space)
let int, bool, numbered = Output.(int, bool, numbered)
let def, con, meta = Output.(def, con, meta)
let binding, literal = Output.(binding, literal)

(* Left operands of an application admit another application. Right operands
   admit projections and atoms. The receiver of a projection admits another
   projection. Arrow and lambda bodies admit all terms. *)
type precedence = Arrow | Application | Projection

let group out outer own body =
  if outer > own then (
    add out "(";
    body ();
    add out ")")
  else body ()

let projected out id index =
  add out ".[";
  def out id;
  add out ", ";
  int out index;
  add out "]"

let enclosed out opening closing write =
  add out opening;
  write ();
  add out closing

let rec term out depth outer (node : Term.term) =
  visit out depth;
  let child = depth + 1 in
  match node with
  | Var index -> numbered out "%" index
  | Def id -> def out id
  | Con id -> con out id
  | Meta id -> meta out id
  | Lam (binder, body) ->
      group out outer Arrow (fun () ->
          add out "λ ";
          binding out binder (fun () -> ());
          add out " → ";
          term out child Arrow body)
  | Pi (binder, domain, codomain) ->
      group out outer Arrow (fun () ->
          binding out binder (fun () ->
              add out " : ";
              term out child Arrow domain);
          add out " → ";
          term out child Arrow codomain)
  | App (fn, argument) ->
      group out outer Application (fun () ->
          term out child Application fn;
          space out;
          term out child Projection argument)
  | Proj (record, index, id) ->
      term out child Projection record;
      space out;
      projected out id index
  | Sort (Universe level) ->
      enclosed out "Set[" "]" (fun () -> term out child Arrow level)
  | Sort (Proposition level) ->
      enclosed out "Prop[" "]" (fun () -> term out child Arrow level)
  | Sort (Omega level) -> enclosed out "Setω[" "]" (fun () -> int out level)
  | Sort (Strict level) ->
      enclosed out "SSet[" "]" (fun () -> term out child Arrow level)
  | Sort (Strict_omega level) ->
      enclosed out "SSetω[" "]" (fun () -> int out level)
  | Sort (Proposition_omega level) ->
      enclosed out "Propω[" "]" (fun () -> int out level)
  | Sort Interval_universe -> add out "IUniv"
  | Sort Level_universe -> add out "LevelUniv"
  | Sort Size_universe -> add out "SizeUniv"
  | Lit atom -> literal out atom

let rec separated out item = function
  | [] -> ()
  | [ last ] -> item last
  | first :: rest ->
      item first;
      add out ", ";
      separated out item rest

let rec value out depth (node : Term.value) =
  visit out depth;
  let child = depth + 1 in
  match node with
  | VCall (_, _, result) -> value out child result
  | VRigid (level, spine) ->
      numbered out "^" level;
      eliminations out child spine
  | VFlex (id, spine) ->
      meta out id;
      eliminations out child spine
  | VDef (id, spine)
  | VField_transport (id, spine)
  | VPending { callee = id; arguments = spine; _ } ->
      def out id;
      eliminations out child spine
  | VBlocked (id, spine, blocker) ->
      enclosed out "blocked[" "]" (fun () ->
          if blocker = Term.rigid then add out "rigid"
          else if Term.is_undefined blocker then
            def out (Term.undefined_function blocker)
          else meta out blocker;
          add out ", ";
          def out id;
          eliminations out child spine)
  (* The dump prints operands as they are stored, without forcing them. *)
  | VCon (id, arguments) ->
      con out id;
      enclosed out "(" ")" (fun () ->
          separated out
            (fun (argument : Term.operand) ->
              value out child argument.operand_raw)
            arguments)
  | VLam (binder, body) ->
      add out "λ ";
      binding out binder (fun () -> ());
      add out " → ";
      closure out child body
  | VPi (binder, domain, codomain) ->
      binding out binder (fun () ->
          add out " : ";
          value out child domain);
      add out " → ";
      closure out child codomain
  | VSort (VUniverse level) ->
      enclosed out "Set[" "]" (fun () -> value out child level)
  | VSort (VProposition level) ->
      enclosed out "Prop[" "]" (fun () -> value out child level)
  | VSort (VOmega level) -> enclosed out "Setω[" "]" (fun () -> int out level)
  | VSort (VStrict level) ->
      enclosed out "SSet[" "]" (fun () -> value out child level)
  | VSort (VStrict_omega level) ->
      enclosed out "SSetω[" "]" (fun () -> int out level)
  | VSort (VProposition_omega level) ->
      enclosed out "Propω[" "]" (fun () -> int out level)
  | VSort VInterval_universe -> add out "IUniv"
  | VSort VLevel_universe -> add out "LevelUniv"
  | VSort VSize_universe -> add out "SizeUniv"
  | VLit atom -> literal out atom
  | VLevel (base, atoms) ->
      enclosed out "level[" "]" (fun () ->
          int out base;
          List.iter
            (fun (atom, offset) ->
              add out ", (";
              value out child atom;
              add out ", ";
              int out offset;
              add out ")")
            atoms)

and closure out depth (body : Term.closure) =
  visit out depth;
  enclosed out "⟨" "⟩" (fun () ->
      term out (depth + 1) Arrow body.body;
      enclosed out " | [" "]" (fun () ->
          separated out
            (fun (cell : Term.operand) ->
              value out (depth + 1) cell.operand_raw)
            body.env))

and eliminations out depth (spine : Term.spine) =
  match spine with
  | [] -> ()
  | _ ->
      enclosed out "[" "]" (fun () ->
          separated out
            (fun (elim : Term.elim) ->
              visit out depth;
              match elim with
              | EApp argument -> value out (depth + 1) argument.operand_raw
              | EProj (index, id) -> projected out id index)
            spine)

let line out indent =
  add out "\n";
  for _ = 1 to indent do
    add out "  "
  done

external shared_get : 'a array @ shared -> int -> 'a @ shared @@ portable
  = "%array_safe_get"

external shared_length : 'a array @ shared -> int @@ portable = "%array_length"

let attribute out key write value =
  add out key;
  add out "=";
  write out value

let arm out (definition @ shared) ordinal =
  match (definition : Term.definition) with
  | Datatype data when ordinal < shared_length data.constructors ->
      con out (shared_get data.constructors ordinal);
      add out " [";
      attribute out "ordinal" int ordinal
  | _ ->
      add out "[";
      attribute out "ordinal" int ordinal

let rec tree (out : Output.output) depth indent (node @ shared) =
  visit out depth;
  line out indent;
  match (node : Term.tree) with
  | Body body ->
      add out "return ";
      term out (depth + 1) Arrow body
  | Bind rest ->
      add out "bind";
      tree out (depth + 1) indent rest
  | Bound (bound, rest) ->
      add out "bind = ";
      term out (depth + 1) Arrow bound;
      tree out (depth + 1) indent rest
  | Split_literal { slot; cases; fallback } ->
      add out "split_literal ";
      numbered out "$" slot;
      add out " {";
      for index = 0 to Iarray.length cases - 1 do
        visit out (depth + 1);
        let key, branch = Iarray.get cases index in
        line out (indent + 1);
        add out "| ";
        literal out key;
        add out " → {";
        tree out (depth + 2) (indent + 2) branch;
        line out (indent + 1);
        add out "}"
      done;
      line out (indent + 1);
      add out "| _ → {";
      tree out (depth + 2) (indent + 2) fallback;
      line out (indent + 1);
      add out "}";
      line out indent;
      add out "}"
  | Split { slot; data; branches; _ } ->
      add out "split ";
      numbered out "$" slot;
      add out " : ";
      def out data;
      add out " {";
      let _, datatype = Check.Hir.definition out.checked data in
      for ordinal = 0 to Iarray.length branches - 1 do
        visit out (depth + 1);
        line out (indent + 1);
        add out "| ";
        arm out datatype ordinal;
        match Iarray.get branches ordinal with
        | None -> add out "] → missing"
        | Some (fields, body) ->
            add out ", ";
            attribute out "fields" int fields;
            add out "] → {";
            tree out (depth + 2) (indent + 2) body;
            line out (indent + 1);
            add out "}"
      done;
      line out indent;
      add out "}"
  | Unreachable -> add out "unreachable"
  | Copattern { record; fields } ->
      add out "copattern ";
      def out record;
      add out " [";
      Iarray.iteri
        (fun index field ->
          if index > 0 then add out ", ";
          def out field)
        fields;
      add out "]"

let builtin (node : Term.builtin) =
  match node with
  | Nat_plus -> "nat-plus"
  | Nat_minus -> "nat-minus"
  | Nat_times -> "nat-times"
  | Nat_equal -> "nat-equal"
  | Nat_less -> "nat-less"
  | Nat_div_helper -> "nat-div-helper"
  | Nat_mod_helper -> "nat-mod-helper"

let primitive out (node : Term.primitive) =
  match node with
  | Level_type -> add out "level-type"
  | Level_zero -> add out "level-zero"
  | Level_suc -> add out "level-suc"
  | Level_max -> add out "level-max"
  | Text_type Character_type -> add out "character-type"
  | Text_type String_type -> add out "string-type"
  | Word_type -> add out "word64-type"
  | Word_operation Word_to_nat -> add out "word64-to-nat"
  | Word_operation Word_from_nat -> add out "word64-from-nat"
  | Float_operation operation ->
      add out
        (match operation with
        | Float_equal -> "float-equality"
        | Float_le -> "float-inequality"
        | Float_less -> "float-less"
        | Float_infinite -> "float-is-infinite"
        | Float_nan -> "float-is-nan"
        | Float_negative_zero -> "float-is-negative-zero"
        | Float_safe_integer -> "float-is-safe-integer"
        | Float_add -> "float-plus"
        | Float_sub -> "float-minus"
        | Float_mul -> "float-times"
        | Float_div -> "float-div"
        | Float_negate -> "float-negate"
        | Float_sqrt -> "float-sqrt"
        | Float_function f -> (
            match f with
            | Exp -> "float-exp"
            | Log -> "float-log"
            | Sin -> "float-sin"
            | Cos -> "float-cos"
            | Tan -> "float-tan"
            | Asin -> "float-asin"
            | Acos -> "float-acos"
            | Atan -> "float-atan"
            | Sinh -> "float-sinh"
            | Cosh -> "float-cosh"
            | Tanh -> "float-tanh"
            | Asinh -> "float-asinh"
            | Acosh -> "float-acosh"
            | Atanh -> "float-atanh")
        | Float_binary Pow -> "float-pow"
        | Float_binary Atan2 -> "float-atan2"
        | Float_from_nat -> "nat-to-float"
        | Float_from_int _ -> "int-to-float"
        | Float_to_word _ -> "float-to-word64"
        | Float_round (Nearest_even, _, _) -> "float-round"
        | Float_round (Floor, _, _) -> "float-floor"
        | Float_round (Ceiling, _, _) -> "float-ceiling"
        | Float_decode _ -> "float-decode"
        | Float_encode _ -> "float-encode"
        | Float_to_ratio _ -> "float-to-ratio")
  | Erase_equality refl ->
      add out "erase-equality[";
      con out refl;
      add out "]"
  | Conversion_injective (conversion, refl) ->
      add out
        (match conversion with
        | Word_to_nat_injective -> "word64-to-nat-injective["
        | Char_to_nat_injective -> "char-to-nat-injective["
        | String_to_list_injective -> "string-to-list-injective["
        | String_from_list_injective -> "string-from-list-injective["
        | Float_to_word_injective -> "float-to-word64-injective["
        | Meta_to_nat_injective -> "meta-to-nat-injective["
        | Name_to_words_injective -> "name-to-word64s-injective[");
      con out refl;
      add out "]"
  | Text_operation Char_to_nat -> add out "char-to-nat"
  | Text_operation Nat_to_char -> add out "nat-to-char"
  | Text_operation Char_equal -> add out "char-equal"
  | Text_operation (Char_property property) ->
      add out
        (match property with
        | Lower -> "char-is-lower"
        | Digit -> "char-is-digit"
        | Alpha -> "char-is-alpha"
        | Space -> "char-is-space"
        | Ascii -> "char-is-ascii"
        | Latin1 -> "char-is-latin1"
        | Print -> "char-is-print"
        | Hex_digit -> "char-is-hex-digit")
  | Text_operation Char_upper -> add out "char-to-upper"
  | Text_operation Char_lower -> add out "char-to-lower"
  | Text_operation Show_char -> add out "show-char"
  | Text_operation Show_string -> add out "show-string"
  | Text_operation (String_to_list _) -> add out "string-to-list"
  | Text_operation (String_from_list _) -> add out "string-from-list"
  | Text_operation (String_uncons _) -> add out "string-uncons"
  | Text_operation String_append -> add out "string-append"
  | Text_operation String_equal -> add out "string-equal"
  | Text_operation Show_nat -> add out "show-nat"
  | Text_operation (Show_int { positive; negative }) ->
      add out "show-int[";
      con out positive;
      add out ",";
      con out negative;
      add out "]"
  | Strict Force -> add out "force"
  | Strict (Force_lemma id) ->
      add out "force-lemma[";
      con out id;
      add out "]"
  | Interval_type -> add out "interval"
  | Interval_zero -> add out "interval-zero"
  | Interval_one -> add out "interval-one"
  | Interval_min -> add out "interval-min"
  | Interval_max -> add out "interval-max"
  | Interval_negation _ -> add out "interval-negation"
  | Name_operation Name_equal -> add out "name-equal"
  | Name_operation Name_less -> add out "name-less"
  | Name_operation Show_name -> add out "show-name"
  | Name_operation (Name_fixity _) -> add out "name-fixity"
  (* Neither primitive computes a value. Natural equality can observe
     repeated projections without evaluating the name conversion. *)
  | Unevaluated | Name_to_words -> add out "unevaluated"
  | Partial_union _ -> add out "partial-union"
  | Kan (Transport, _) -> add out "transport"
  | Kan (Homogeneous_composition, _) -> add out "homogeneous-composition"
  | Kan (Composition _, _) -> add out "composition"
  | Kan (Glue_universe _, _) -> add out "glue-universe"
  | Kan (Unglue_universe _, _) -> add out "unglue-universe"
  | Kan (Face_forall, _) -> add out "face-forall"
  | Kan (Glue_type _, _) -> add out "glue-type"
  | Kan (Glue _, _) -> add out "glue"
  | Kan (Unglue _, _) -> add out "unglue"
  | Path_apply -> add out "path-apply"
  | Sub_out _ -> add out "sub-out"

let array out label item (entries @ shared) =
  let count = shared_length entries in
  if count > 0 then (
    line out 1;
    add out label;
    enclosed out " [" "]" (fun () ->
        for index = 0 to count - 1 do
          visit out 1;
          if index <> 0 then add out ", ";
          item out (shared_get entries index)
        done))

let header out kind ref_name id type_ =
  add out kind;
  space out;
  ref_name out id;
  add out " : ";
  term out 1 Arrow type_

let declaration out id type_ (node @ shared) =
  match (node : Term.definition) with
  | Axiom -> header out "axiom" def id type_
  | Function fn -> (
      header out "fn" def id type_;
      Option.iter
        (fun op ->
          add out " [builtin=";
          add out (builtin op);
          add out "]")
        fn.builtin;
      match (fn.constant, fn.tree) with
      | None, None -> ()
      | constant, body ->
          add out " {";
          Option.iter
            (fun constant ->
              line out 1;
              add out "constant = ";
              value out 1 constant)
            constant;
          (match body with None -> () | Some body -> tree out 2 1 body);
          add out "\n}")
  | Datatype data ->
      header out (if data.record then "record" else "data") def id type_;
      add out " [";
      attribute out "params" int data.parameters;
      add out ", ";
      attribute out "indices" int data.indices;
      add out ", ";
      attribute out "eta" bool data.eta;
      add out ", ";
      attribute out "defined" bool data.defined;
      add out "] {";
      array out "constructors" con data.constructors;
      array out "projections" def data.projections;
      array out "irrelevant" bool data.irrelevant;
      array out "positive" bool data.positive;
      add out "\n}"
  | Constructor ctor ->
      header out "ctor" con id type_;
      add out " [";
      attribute out "data" def ctor.datatype;
      add out ", ";
      attribute out "ordinal" int ctor.ordinal;
      add out ", ";
      attribute out "params" int ctor.parameters;
      add out ", ";
      attribute out "fields" int ctor.fields;
      add out "]"
  | Primitive implementation ->
      header out "primitive" def id type_;
      add out " = ";
      primitive out implementation

let byte_limit, node_limit, depth_limit =
  Output.(byte_limit, node_limit, depth_limit)

let render ?(max_bytes = byte_limit) ?(max_nodes = node_limit)
    ?(max_depth = depth_limit) checked =
  if
    max_bytes < 0 || max_bytes > byte_limit || max_nodes < 0
    || max_nodes > node_limit || max_depth < 0 || max_depth > depth_limit
  then invalid_arg "Hir_dump.render: invalid limits";
  try
    let count = Check.Hir.global_count checked in
    let definitions = count - Check.Hir.first_definition in
    if definitions > max_nodes then raise_notrace (Output.Limit Node_limit);
    let out = Output.create checked count ~max_bytes ~max_nodes ~max_depth in
    add out "agx-ir hir v2\n";
    (match Check.Hir.module_name checked with
    | None -> add out "source"
    | Some (bytes, start, length) ->
        add out "module ";
        Output.name_slice out bytes ~start ~length);
    add out " [";
    attribute out "bytes" int (Check.Hir.source_bytes checked);
    add out ", ";
    attribute out "own" int (Check.declarations checked);
    add out ", ";
    attribute out "checked" int definitions;
    add out "]\n";
    for id = Check.Hir.first_definition to count - 1 do
      visit out 0;
      let type_, entry = Check.Hir.definition checked id in
      add out "\n";
      declaration out id type_ entry;
      add out "\n"
    done;
    while not (Queue.is_empty out.pending_metas) do
      visit out 0;
      let id = Queue.take out.pending_metas in
      let origin, frozen, kept, solution = Check.Hir.meta checked id in
      add out "\n";
      meta out id;
      add out " [";
      attribute out "token" int origin;
      add out ", ";
      attribute out "frozen" bool frozen;
      add out ", ";
      attribute out "kept" bool kept;
      add out "] = ";
      (match solution with
      | None -> add out "unsolved"
      | Some solution -> value out 1 solution);
      add out "\n"
    done;
    Ok (Build.contents out.text)
  with Output.Limit error -> Error error
