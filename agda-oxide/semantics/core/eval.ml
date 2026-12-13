open Term

let ascii_digit scalar = scalar >= 0x30 && scalar <= 0x39

let character_property property scalar =
  match property with
  | Lower -> Unicode.is_lower scalar
  | Digit -> ascii_digit scalar
  | Alpha -> Unicode.is_alpha scalar
  | Space -> Unicode.is_space scalar
  | Ascii -> scalar < 0x80
  | Latin1 -> scalar < 0x100
  | Print -> Unicode.is_print scalar
  | Hex_digit ->
      let lowered = scalar lor 0x20 in
      ascii_digit scalar || (lowered >= 0x61 && lowered <= 0x66)

let character_escape scalar =
  match scalar with
  | 7 -> Some "\\a"
  | 8 -> Some "\\b"
  | 9 -> Some "\\t"
  | 10 -> Some "\\n"
  | 11 -> Some "\\v"
  | 12 -> Some "\\f"
  | 13 -> Some "\\r"
  | 34 -> Some "\\\""
  | 92 -> Some "\\\\"
  | 127 -> Some "\\DEL"
  | scalar when scalar < 32 ->
      Some ("\\" ^ Iarray.get Unicode.ascii_control_names scalar)
  | scalar when scalar > 127 && not (Unicode.is_print scalar) ->
      Some ("\\" ^ string_of_int scalar)
  | _ -> None

let display_character scalar =
  match character_escape scalar with
  | Some escaped -> "'" ^ escaped ^ "'"
  | None ->
      let width =
        if scalar < 0x80 then 1
        else if scalar < 0x800 then 2
        else if scalar < 0x10000 then 3
        else 4
      in
      let output = Bytes.make (width + 2) '\'' in
      ignore (Utf8.encode_into output ~offset:1 scalar);
      Bytes.unsafe_to_string output

let display_string st bytes ~start =
  let stop = String.length bytes in
  let length = stop - start in
  charge st 2;
  charge st length;
  let skip position =
    if position >= stop then position
    else
      let byte = String.unsafe_get bytes position in
      if byte >= ' ' && byte < '\x7f' && byte <> '"' && byte <> '\\' then
        Scan.printable_ascii bytes ~start:position ~stop ~first:'"' ~second:'\\'
      else position
  in
  let needs_separator scalar next =
    next < stop
    &&
    let following = String.unsafe_get bytes next in
    if scalar = 14 then following = 'H'
    else scalar > 127 && ascii_digit (Char.code following)
  in
  let rec size position extra =
    let position = skip position in
    if position = stop then extra
    else
      let decoded = Utf8.decode bytes ~offset:position in
      let next = position + decoded.#width in
      match character_escape decoded.#scalar with
      | None -> size next extra
      | Some escape ->
          let added =
            String.length escape - decoded.#width
            + if needs_separator decoded.#scalar next then 2 else 0
          in
          charge st added;
          size next (extra + added)
  in
  let extra = size start 0 in
  if length > Sys.max_string_length - extra - 2 then
    raise (Resource_exhausted Literal);
  let output = Bytes.create (length + extra + 2) in
  Bytes.unsafe_set output 0 '"';
  let rec copy position start target =
    let position = skip position in
    let copy_span () =
      let span = position - start in
      Bytes.blit_string bytes start output target span;
      target + span
    in
    if position = stop then Bytes.unsafe_set output (copy_span ()) '"'
    else
      let decoded = Utf8.decode bytes ~offset:position in
      let next = position + decoded.#width in
      match character_escape decoded.#scalar with
      | None -> copy next start target
      | Some escape ->
          let target = copy_span () in
          let width = String.length escape in
          Bytes.blit_string escape 0 output target width;
          let target = target + width in
          let target =
            if needs_separator decoded.#scalar next then (
              Bytes.unsafe_set output target '\\';
              Bytes.unsafe_set output (target + 1) '&';
              target + 2)
            else target
          in
          copy next next target
  in
  if extra = 0 then (
    Bytes.blit_string bytes start output 1 length;
    Bytes.unsafe_set output (length + 1) '"')
  else copy start start 1;
  Bytes.unsafe_to_string output

let string_to_list st { nil; cons } bytes ~start =
  let length = String.length bytes in
  charge st (length - start);
  let rec first_byte position =
    if
      position > start
      && Char.code (String.unsafe_get bytes position) land 0xc0 = 0x80
    then first_byte (position - 1)
    else position
  in
  let rec prepend stop tail =
    if stop = start then tail
    else (
      (* Each scalar retains a kernel literal, a constructor and its fields. *)
      charge st 16;
      let position = first_byte (stop - 1) in
      let decoded = Utf8.decode bytes ~offset:position in
      if decoded.#scalar < 0 || position + decoded.#width <> stop then
        raise (Internal "invalid UTF-8 in a checked string");
      prepend position (VCon (cons, [ tail; VLit (Character decoded.#scalar) ])))
  in
  prepend length (VCon (nil, []))

(* A level as a term: the maximum of its shifted atoms and its constant. *)
let level_term constant atoms =
  let rec successor term count =
    if count = 0 then term else successor (App (Def level_suc, term)) (count - 1)
  in
  let append left (atom, offset) =
    App (App (Def level_max, left), successor atom offset)
  in
  match atoms with
  | (atom, offset) :: rest when constant <= 0 ->
      List.fold_left append (successor atom offset) rest
  | _ -> List.fold_left append (successor (Def level_zero) constant) atoms

let rec literal_branch st cases fallback literal lower upper =
  if lower >= upper then fallback
  else (
    tick st;
    let middle = lower + ((upper - lower) / 2) in
    let key, branch = Iarray.unsafe_get cases middle in
    (match (literal, key) with
    | Text (left, start), Text (right, other_start) ->
        let length = String.length left - start in
        if length >= 64 && length = String.length right - other_start then
          charge st (length lsr 6)
    | _ -> ());
    let order = compare_literals literal key in
    if order = 0 then branch
    else if order < 0 then literal_branch st cases fallback literal lower middle
    else literal_branch st cases fallback literal (middle + 1) upper)

(* The outcome of matching a rewrite rule: it applies, it cannot apply, it
   may apply once the blocker is resolved, or agx cannot decide whether two
   occurrences of a variable are convertible, which leaves the application
   stuck without trying the remaining rules. *)
type rewrite_match = Matched | Unmatched | Waiting of int | Undecided

let[@inline] rewriting_active st = Iarray.length st.rewriting.heads <> 0

let with_operand_capture ?omega_quotation st ~quotation ~return (action @ local)
    =
  let previous = st.operand_capture in
  st.operand_capture <-
    Some
      { quotation; omega_quotation; return; operands = [||]; next_operand = 0 };
  Fun.protect ~finally:(fun () -> st.operand_capture <- previous) action

let same_operand_key left right =
  match (left, right) with
  | Application_operand left, Application_operand right -> left == right
  | Bound_operand left, Bound_operand right -> left == right
  | _ -> false

let find_operand st key =
  match st.operand_capture with
  | None -> None
  | Some capture ->
      let capacity = Array.length capture.operands in
      let rec search left index =
        if left = 0 then None
        else
          let index = if index = 0 then capacity - 1 else index - 1 in
          match capture.operands.(index) with
          | Some (candidate, operand) when same_operand_key key candidate ->
              Some operand
          | Some _ -> search (left - 1) index
          | None -> None
      in
      search capacity capture.next_operand

let captured_operand st computation =
  find_operand st (Application_operand computation)

let captured_binding st env = find_operand st (Bound_operand env)

let remember_operand st capture key operand =
  tick st;
  (* TC computations are normally consumed in evaluation order. A bounded
     window keeps the source of recent calls without retaining an entire
     metaprogram's evaluation history. *)
  if Array.length capture.operands = 0 then
    capture.operands <- Array.make 64 None;
  let index = capture.next_operand in
  capture.operands.(index) <- Some (key, operand);
  capture.next_operand <-
    (if index + 1 = Array.length capture.operands then 0 else index + 1)

let captures_operation st capture id =
  (id = capture.quotation || Some id = capture.return)
  && rewrite_rules_for st id = []

let captures_omega st capture id =
  Some id = capture.omega_quotation && rewrite_rules_for st id = []

let captures_operand st capture = function
  | App (App (Def id, _), _) -> captures_operation st capture id
  | App (Def id, _) -> captures_omega st capture id
  | _ -> false

let captures_continuation st capture id = function
  | [ EApp _; EApp _ ] -> captures_operation st capture id
  | [ EApp _ ] -> captures_omega st capture id
  | _ -> false

(* Terms that a Kan reduction builds, written with variables as OCaml
   functions as upstream writes them with [NamesT]. A [built] term takes the
   number of binders above it. Its other free variables are the values that
   [capture] records, which [Build.environment] lists in order. *)
module Build = struct
  type t = { mutable captured : value list; mutable count : int }
  type built = int -> term

  let create () = { captured = []; count = 0 }

  let capture builder value : built =
    let index = builder.count in
    builder.captured <- value :: builder.captured;
    builder.count <- index + 1;
    fun depth -> Var (depth + index)

  let environment builder = List.rev builder.captured
  let global id : built = fun _ -> Def id
  let ( <@> ) fn argument : built = fun depth -> App (fn depth, argument depth)
  let applied fn arguments = List.fold_left ( <@> ) fn arguments

  let lambda ?(irrelevant = false) name body : built =
   fun depth ->
    let variable : built = fun inner -> Var (inner - depth - 1) in
    Lam ({ (Term.explicit name) with irrelevant }, body variable (depth + 1))
end

(* Only a saturated primitive on a PathP carrier can be observed
   at a point this way. Never reinterpret a projection spine. *)
let path_composition st head spine =
  match (st.globals.(head).definition, spine) with
  | ( Primitive (Kan (Homogeneous_composition, _)),
      [ EApp _; EApp _; EApp _; EApp (VDef (p, [ _; _; _; _ ])); EApp _ ] ) ->
      p = st.faces.path && st.faces.path_elim >= 0 && st.faces.union >= 0
  | _ -> false

type interval_view =
  | Interval_endpoint of primitive
  | Interval_meet of value * value
  | Interval_join of value * value
  | Interval_complement of value
  | Interval_atom

(* Retain the interval arguments in the same order as ordinary fields,
   newest first. At a face, path application has already selected the
   specified endpoint instead of leaving this constructor in the interior. *)
type constructor_faces =
  | Line_faces of value * value * value
  | Square_faces of value * value
  | Higher_faces of value list

let direct_path_constructor st = function
  | VDef (head, [ EApp j; EApp path; EApp y; EApp x; _; _ ])
    when st.globals.(head).definition = Primitive Path_apply -> (
      match path with
      | VCon (id, fields) -> Some (id, j :: fields, Line_faces (j, x, y))
      | VDef (inner, [ EApp i; EApp (VCon (id, fields)); _; _; _; _ ])
        when inner = head ->
          Some (id, j :: i :: fields, Square_faces (i, j))
      | VDef (inner, [ EApp k; EApp path; _; _; _; _ ]) when inner = head ->
          (* Walk towards the constructor, collecting coordinates in source
             order. Only the branch environment stores them newest first. *)
          let rec collect coordinates = function
            | VDef (id, [ EApp i; EApp path; _; _; _; _ ]) when id = head ->
                tick st;
                collect (i :: coordinates) path
            | VCon (id, fields) ->
                Some
                  ( id,
                    List.rev_append coordinates fields,
                    Higher_faces coordinates )
            | _ -> None
          in
          collect [ k; j ] path
      | _ -> None)
  | _ -> None

(* Reinstalling the same immutable tree may produce a fresh call plan.
   Keep promotion local to this evaluator and keyed by the original tree. *)
let family_plan cache id tree =
  let slot = id land 15 in
  match cache.slots.(slot) with
  | Some plan as saved when plan.tree == tree -> saved
  | Some _ -> None
  | None ->
      let saved = Some { tree; calls = 0; native = None } in
      cache.slots.(slot) <- saved;
      saved

(* The installed leaf witnesses one reduction. Always check native results
   before looking up the chosen global in the current kernel state. *)
let select_family cache plan no yes high =
  let target = if high then yes else no in
  cache.hits <- cache.hits + 1;
  if cache.mode = Native && plan.calls < 8 then (
    plan.calls <- plan.calls + 1;
    if plan.calls = 8 then
      plan.native <- Word_select.compile ~if_false:no ~if_true:yes);
  match plan.native with
  | None -> target
  | Some code ->
      let proposed = Word_select.call code high in
      if proposed = target then (
        cache.native_hits <- cache.native_hits + 1;
        proposed)
      else -1

let family_target st cache id tree = function
  | VCon (constructor, [])
    when (not st.rewriting.constructor_heads)
         && (constructor = st.bool_false || constructor = st.bool_true) -> (
      let global = st.globals.(id) in
      match (global.call_plan, global.type_) with
      | ( Family_call { source; data; no; yes },
          Pi (_, Def domain, Sort (Universe _)) )
        when source == tree && data = domain -> (
          let info = constructor_info st constructor in
          if info.datatype <> data || (info.ordinal <> 0 && info.ordinal <> 1)
          then -1
          else
            match family_plan cache id tree with
            | Some plan -> select_family cache plan no yes (info.ordinal = 1)
            | None -> -1)
      | _ -> -1)
  | _ -> -1

(* Resolve de Bruijn variables to positions in the original argument list or
   the constructor's stored fields. Only Bind and variable aliases are free
   steps of [run]. Each projected arm ends at exactly one Body. *)
module Case_projection = struct
  let limit = 32

  (* Most evaluated definitions have no such leaf. Classify them without
     allocating a symbolic environment on cache collisions. *)
  let rec terminal budget = function
    | (Bind next | Bound (Var _, next)) when budget > 0 ->
        terminal (budget - 1) next
    | tree -> tree

  let returns_variable = function
    | Some (fields, branch) when fields >= 0 && fields <= limit -> (
        match terminal limit branch with Body (Var _) -> true | _ -> false)
    | _ -> false

  let compile tree =
    let rec bindings env size arity tree finish =
      match tree with
      | Bind next when size < limit ->
          bindings (Argument arity :: env) (size + 1) (arity + 1) next finish
      | Bound (Var i, next) when size < limit && i >= 0 && i < size ->
          bindings (List.nth env i :: env) (size + 1) arity next finish
      | _ -> finish env size arity tree
    in
    bindings [] 0 0 tree (fun env size arity -> function
      | Split { slot; data; branches; _ }
        when slot >= 0 && slot < size && Iarray.length branches <= limit -> (
          let arm = function
            | Some (fields, branch) when fields >= 0 && fields <= limit - size
              ->
                let env =
                  List.init fields (fun i -> Constructor_field i) @ env
                in
                bindings env (size + fields) arity branch (fun env size arity ->
                  function
                  | Body (Var i) when i >= 0 && i < size ->
                      Some { arity; fields; result = List.nth env i }
                  | _ -> None)
            | _ -> None
          in
          match List.nth env (size - 1 - slot) with
          | Argument argument ->
              let arms = Iarray.map arm branches in
              if Iarray.exists Option.is_some arms then
                Some { argument; datatype = data; arms }
              else None
          | Constructor_field _ -> None)
      | _ -> None)

  let plan cache id tree =
    let slot = id land (Array.length cache.trees - 1) in
    if cache.trees.(slot) == tree then cache.plans.(slot)
    else
      let plan =
        match terminal limit tree with
        | Split { branches; _ }
          when Iarray.length branches <= limit
               && Iarray.exists returns_variable branches ->
            compile tree
        | _ -> None
      in
      cache.trees.(slot) <- tree;
      cache.plans.(slot) <- plan;
      plan

  let rec get xs i =
    match xs with
    | [] -> Null
    | x :: rest -> if i = 0 then This x else get rest (i - 1)

  let arm st plan arguments constructor =
    let info = constructor_info st constructor in
    if
      info.datatype <> plan.datatype
      || info.ordinal < 0
      || info.ordinal >= Iarray.length plan.arms
    then Null
    else
      match Iarray.get plan.arms info.ordinal with
      | Some arm
        when arm.fields = info.fields
             && List.compare_length_with arguments arm.arity = 0 ->
          This arm
      | _ -> Null

  let reduce st cache id tree arguments =
    if st.rewriting.constructor_heads || List.is_empty arguments then Null
    else
      match plan cache id tree with
      | None -> Null
      | Some plan -> (
          match get arguments plan.argument with
          | This (VCon (constructor, fields)) -> (
              match arm st plan arguments constructor with
              | This arm when List.compare_length_with fields arm.fields = 0
                -> (
                  match arm.result with
                  | Argument i -> This (List.nth arguments i)
                  | Constructor_field i -> This (List.nth fields i))
              | _ -> Null)
          | This (VLit ((Nat _ | Wide_nat _) as n))
            when st.nat_zero >= 0 && st.nat_suc >= 0 -> (
              let zero = natural_zero n in
              match
                arm st plan arguments (if zero then st.nat_zero else st.nat_suc)
              with
              | This arm when arm.fields = if zero then 0 else 1 -> (
                  match arm.result with
                  | Argument i -> This (List.nth arguments i)
                  | Constructor_field _ -> This (VLit (natural_pred n)))
              | _ -> Null)
          | _ -> Null)
end

(* Integer conversion first computes the exact magnitude. In particular,
   adding one after converting a negsuc payload can double-round. *)
let natural_float = function
  | Nat n -> float_of_int n
  | Wide_nat n -> float_of_string (Wide.to_string n)
  | _ -> raise (Internal "expected a natural number")

let integer_float negative magnitude =
  if not negative then natural_float magnitude
  else
    match magnitude with
    | Wide_nat n -> (
        match Wide.add n one with
        | None -> -0x1p128
        | Some n -> -.float_of_string (Wide.to_string n))
    | _ -> -.natural_float (natural_add magnitude (Nat 1))

let integer_value ids n =
  if n < 0 then VCon (ids.negsuc, [ VLit (Nat (-1 - n)) ])
  else VCon (ids.pos, [ VLit (Nat n) ])

let integral_float ids x =
  if abs_float x < 0x1p62 then integer_value ids (int_of_float x)
  else if x = -0x1p128 then
    VCon
      ( ids.negsuc,
        [
          VLit (natural_result (Wide.of_digits ~radix:16 (String.make 32 'f')));
        ] )
  else if abs_float x >= 0x1p128 then raise (Resource_exhausted Literal)
  else
    let n =
      natural_result
        (Wide.of_digits ~radix:10 (Printf.sprintf "%.0f" (abs_float x)))
    in
    if x < 0. then VCon (ids.negsuc, [ VLit (natural_pred n) ])
    else VCon (ids.pos, [ VLit n ])

let rounded_float mode x =
  match mode with
  | Floor -> floor x
  | Ceiling -> ceil x
  | Nearest_even ->
      let lower = floor x in
      let fraction = x -. lower in
      if fraction < 0.5 || (fraction = 0.5 && mod_float lower 2. = 0.) then
        lower
      else lower +. 1.

(* For finite nonzero inputs, frexp exposes at most 53 significant bits.
   Remove powers of two so the signed mantissa is odd. *)
let decode_float x =
  let fraction, exponent = frexp x in
  let rec normalize n e =
    if n land 1 = 1 then (n, e) else normalize (n asr 1) (e + 1)
  in
  normalize (int_of_float (ldexp fraction 53)) (exponent - 53)

let float_ratio ids pair x =
  let ratio numerator denominator = VCon (pair, [ denominator; numerator ]) in
  let small = integer_value ids in
  if Float.is_nan x then ratio (small 0) (small 0)
  else if Float.is_infinite x then
    ratio (small (if x < 0. then -1 else 1)) (small 0)
  else if x = 0. then ratio (small 0) (small 1)
  else
    let n, e = decode_float x in
    if e >= 0 then ratio (integral_float ids x) (small 1)
    else ratio (small n) (integral_float ids (ldexp 1. (-e)))

(* Count only binders with a supplied argument. [last] is the innermost
   argument and [rest] starts at the first surplus argument. *)
let rec curried_leaf body last rest distance =
  match (body, rest) with
  | Lam (_, inner), next :: more -> curried_leaf inner next more (distance + 1)
  | _ -> #(body, last, rest, distance)

(* [tail] is the original list suffix returned by [curried_leaf]. *)
let rec bind_prefix env arguments tail =
  if arguments == tail then env
  else
    match arguments with
    | next :: more -> bind_prefix (next :: env) more tail
    | [] -> assert false

(* Only a unary call to a candidate family needs the family dispatch.
   The general case tree is always valid for an unclassified definition. *)
let[@inline] direct_case_entry mode plan rest =
  match mode with
  | Uncached -> true
  | Families _ -> (
      match plan with Family_call _ -> not (List.is_empty rest) | _ -> true)
  | Projections _ -> false

(* Only Bind consumes an argument without observing it. Stop at the first
   other node, or at the first binder that still needs an argument. *)
let rec bind_call tree env size arguments =
  match (tree, arguments) with
  | Bind (Bind tree), a :: b :: rest ->
      bind_call tree (b :: a :: env) (size + 2) rest
  | Bind tree, a :: rest -> bind_call tree (a :: env) (size + 1) rest
  | _ -> #(tree, env, size, arguments)

(* [remaining] counts available arguments after the outer lambda. A partial
   application can therefore leave another lambda as its residual body. *)
let rec applied_leaf body remaining =
  if remaining = 0 then This body
  else
    match body with
    | Lam (_, inner) -> (
        if remaining = 1 then This inner
        else
          match inner with
          | Lam (_, leaf) -> applied_leaf leaf (remaining - 2)
          | _ -> Null)
    | _ -> Null

(* [tail] is a suffix of [values]. In this interval values already occur in
   de Bruijn order. A residual closure needs fresh binding cells above its
   own captures because the caller's cells can carry quotation provenance. *)
let[@tail_mod_cons] rec bind_slice values tail captured =
  if values == tail then captured
  else
    match values with
    | value :: more -> value :: bind_slice more tail captured
    | [] -> assert false

let[@tail_mod_cons] rec slice_spine values tail =
  if values == tail then []
  else
    match values with
    | value :: more -> EApp value :: slice_spine more tail
    | [] -> assert false

(* Reconstruct the ordinary collector state at the first gap or other head.
   [rest] grows in call order, leaving the first argument outside the list. *)
let rec collect_slice values tail rest =
  match values with
  | value :: more ->
      if more == tail then #(value, rest)
      else collect_slice more tail (value :: rest)
  | [] -> assert false

let[@inline] slice_variable supplied count captured slot =
  if slot < count then lookup supplied slot else lookup captured (slot - count)

let rec field_argument remaining argument rest =
  if remaining = 0 then #(This argument, rest)
  else
    match rest with
    | next :: more -> field_argument (remaining - 1) next more
    | [] -> #(Null, [])

(* Only consume the next variable if its slot is present. Leave the first
   gap, nonvariable or missing slot for the ordinary application collector. *)
let[@zero_alloc] rec variable_run head tail next =
  match (head, tail) with
  | App (fn, Var slot), _ :: more when slot = next -> (
      let next = next + 1 in
      match (fn, more) with
      | App (inner, Var slot), _ :: rest when slot = next ->
          variable_run inner rest (next + 1)
      | _ -> #(fn, more, next))
  | _ -> #(head, tail, next)

(* A checked NATPLUS can recurse on either argument. Only the presentation
   splitting on its first argument exposes successors of a literal prefix
   independently of the second argument. *)
let left_addition st id =
  st.nat_suc >= 0 && id >= 0 && id < st.global_count
  &&
  match st.globals.(id).definition with
  | Function
      {
        builtin = Some Nat_plus;
        tree =
          Some (Bind (Split { slot = 0; _ } | Bind (Split { slot = 0; _ })));
        _;
      } ->
      rewrite_rules_for st id = []
  | _ -> false

let offset id count tail =
  if natural_zero count then tail
  else VDef (id, [ EApp tail; EApp (VLit count) ])

(* A set bit marks an environment slot read under [depth] binders,
   including arguments of unsolved metas. Bound both the walk and the
   mask. On overflow keep the full environment. *)
let term_slots depth body =
  let rec collect depth remaining mask term =
    if remaining <= 0 then #(0, -1)
    else
      let remaining = remaining - 1 in
      match term with
      | Var index when index >= depth ->
          let slot = index - depth in
          if slot >= Sys.int_size - 1 then #(0, -1)
          else #(remaining, mask lor (1 lsl slot))
      | Var _ | Def _ | Con _ | Lit _ | Meta _
      | Sort
          ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
          | Level_universe | Size_universe ) ->
          #(remaining, mask)
      | Proj (value, _, _)
      | Sort (Universe value | Proposition value | Strict value) ->
          collect depth remaining mask value
      | App (head, argument) ->
          let #(remaining, mask) = collect depth remaining mask head in
          collect depth remaining mask argument
      | Lam ({ tactic = None; _ }, body) ->
          collect (depth + 1) remaining mask body
      | Pi ({ tactic = None; transport_levels; _ }, domain, body) ->
          let #(remaining, mask) =
            match transport_levels with
            | Open_levels (d, c) ->
                let #(remaining, mask) = collect depth remaining mask d in
                collect depth remaining mask c
            | _ -> #(remaining, mask)
          in
          let #(remaining, mask) = collect depth remaining mask domain in
          collect (depth + 1) remaining mask body
      | Lam _ | Pi _ -> #(0, -1)
  in
  let #(_, mask) = collect depth 64 0 body in
  mask

let closure_slots body = term_slots 1 body

(* Select a generated eta field only while its source and both helpers
   are visible. The helper takes the same arguments as the producer. *)
let pair_field st id spine field projection =
  let rec saturated remaining = function
    | [] -> remaining = 1
    | EApp _ :: tail when remaining > 1 -> saturated (remaining - 1) tail
    | _ -> false
  in
  let ready helper =
    let g = st.globals.(helper) in
    (not g.sealed)
    &&
    match g.definition with
    | Function { tree = Some _; builtin = None; _ } -> true
    | _ -> false
  in
  let g = st.globals.(id) in
  match (g.call_plan, g.definition) with
  | Pair_call plan, Function { tree = Some tree; builtin = None; _ }
    when tree == plan.source && (not g.sealed)
         && (field = 0 || field = 1)
         && saturated plan.arity spine -> (
      let owner = st.globals.(plan.record) in
      match owner.definition with
      | Datatype info
        when (not owner.sealed) && info.record && info.defined && info.eta
             && Array.length info.projections = 2
             && info.projections.(field) = projection
             && (not (irrelevant_field info 0 || irrelevant_field info 1))
             && ready plan.first && ready plan.second ->
          if field = 0 then plan.first else plan.second
      | _ -> -1)
  | _ -> -1

(* A projected function can be a wrapper that just forwards all its
   arguments to a pair producer. Match one complete application, with
   the newest binder last. Never follow a second wrapper or a partial
   application. The target still has to pass [pair_field]. *)
let forwarded_pair st id spine =
  let rec arguments index arity = function
    | App (fn, Var i) when i = index && index < arity ->
        arguments (index + 1) arity fn
    | Def target when index = arity && target >= 0 && target < st.global_count
      ->
        target
    | _ -> -1
  in
  let rec parameters count tree supplied =
    match (tree, supplied) with
    | Bind rest, EApp _ :: tail when count < 31 ->
        parameters (count + 1) rest tail
    | Bind (Body body), [] -> arguments 0 (count + 1) body
    | _ -> -1
  in
  let g = st.globals.(id) in
  match g.definition with
  | Function { tree = Some tree; builtin = None; _ } when not g.sealed ->
      parameters 0 tree spine
  | _ -> -1

(* Projected lines can repeatedly unfold the same closure under the same
   binder depth. Keep only completed reads within one quotation. The most
   recent entries replace older ones even when the structural hashes agree. *)
module Recent = struct
  let threshold = 4096
  let buckets = 1024
  let ways = 8

  type t = {
    (* A full-context solution additionally checks scope and occurrences.
       Ordinary readback has no forbidden meta. *)
    solution : int;
    mutable remaining : int;
    mutable cursors : int array;
    mutable levels : int array;
    mutable values : value array;
    mutable terms : term array;
  }

  let create ?(solution = -1) () =
    {
      solution;
      remaining = threshold;
      cursors = [||];
      levels = [||];
      values = [||];
      terms = [||];
    }

  let start ?(buckets = buckets) table =
    table.cursors <- Array.make buckets 0;
    table.levels <- Array.make (buckets * ways) (-1);
    table.values <- Array.make (buckets * ways) (VLit (Nat 0));
    table.terms <- Array.make (buckets * ways) (Var 0)

  let bucket level value = Hashtbl.hash value lxor level land (buckets - 1)

  (* Opening a shared term can rebuild the lambda wrapper without
     changing the binder, code or environment. No capture is forced. *)
  let same_value x y =
    x == y
    ||
    match (x, y) with
    | VLam (a, c), VLam (b, d) -> a == b && c.body == d.body && c.env == d.env
    | _ -> false

  let find table bucket level value =
    let rec search slot remaining =
      if remaining = 0 || table.levels.(slot) < 0 then Null
      else if
        table.levels.(slot) = level && same_value table.values.(slot) value
      then This table.terms.(slot)
      else search (slot + 1) (remaining - 1)
    in
    search (bucket * ways) ways

  let remember table bucket level value term =
    let cursor = table.cursors.(bucket) in
    let slot = (bucket * ways) + cursor in
    table.cursors.(bucket) <- (cursor + 1) mod ways;
    table.levels.(slot) <- level;
    table.values.(slot) <- value;
    table.terms.(slot) <- term
end

(* Only the entry solution state can publish or consume an opening.
   A nested trial can restore that state, but cannot publish a speculative
   result under the same counter. Globals are fixed during one operand
   evaluation or conversion. *)
let with_record_lines st (check @ local) =
  let cache = st.scope in
  if
    cache.opening_at < 0 && st.operand_capture = None
    && not (rewriting_active st)
  then (
    cache.opening_at <- st.solved;
    (* Only large comparisons justify inspecting captured graphs. *)
    cache.capture_after <- st.fuel - 4096;
    let clear () =
      cache.opening_at <- -1;
      cache.capture_after <- -1;
      cache.captures <- [||];
      cache.bounds <- None;
      cache.nonvariant <- [||];
      if cache.line_count > 0 then
        Array.fill cache.lines 0
          (min cache.line_count (Array.length cache.lines))
          None;
      cache.line_count <- 0
    in
    match check () with
    | result ->
        clear ();
        result
    | exception error ->
        clear ();
        raise error)
  else check ()

(* A callback inside the scope can temporarily capture syntax. *)
let[@inline] can_reuse_opening st =
  st.scope.opening_at = st.solved
  && st.operand_capture = None
  && not (rewriting_active st)

(* The caller has supplied a record immediately after the parameters
   of a projection. Validate the field plan before evaluating any part
   of the body. Stop at the same arity limit as [compile_call]. *)
let rec pending_field st count = function
  | App (fn, _) when count < 31 -> pending_field st (count + 1) fn
  | Def id when id >= 0 && id < st.global_count -> (
      let global = st.globals.(id) in
      match (global.call_plan, global.definition) with
      | ( (Field_call plan as call),
          Function { tree = Some (Bind tree); builtin = None; _ } )
        when count = plan.remaining_binders
             && tree == plan.after_first && not global.sealed ->
          call
      | _ -> Ordinary_call)
  | _ -> Ordinary_call

(* If f 0 (suc m) p returns a constructor and f (suc n) (suc m) p
   tail-calls f n m with any third argument, then f n m p returns the
   same constructor whenever n < m. The proof argument is never observed.
   Require the checked case tree, including both predecessor aliases. *)
let descending_result st id =
  let successor data slot = function
    | Bind
        (Split
          {
            slot = position;
            data = head;
            branches = [: _; Some (1, Bound (Var 0, Bind (Body body))) :];
            _;
          })
      when position = slot && head = data ->
        This body
    | _ -> Null
  in
  if id < 0 || st.nat_zero < 0 || st.nat_suc < 0 then -1
  else
    match st.globals.(id).definition with
    | Function
        {
          builtin = None;
          tree =
            Some
              (Bind
                (Split
                  {
                    slot = 0;
                    data;
                    branches =
                      [: Some (0, at_zero); Some (1, Bound (Var 0, at_suc)) :];
                    _;
                  }));
          _;
        }
      when (not st.globals.(id).sealed)
           && (constructor_info st st.nat_zero).datatype = data
           && (constructor_info st st.nat_zero).ordinal = 0
           && (constructor_info st st.nat_suc).datatype = data
           && (constructor_info st st.nat_suc).ordinal = 1 -> (
        (* Both successors bind a field and its alias. In the recursive
           branch the last binder is the unused accumulator, so the two
           predecessors are four and one slots away. *)
        match (successor data 1 at_zero, successor data 3 at_suc) with
        | This (Con result), This (App (App (App (Def fn, Var 4), Var 1), _))
          when fn = id ->
            result
        | _ -> -1)
    | _ -> -1

(* The checked function first binds both arguments and splits on the
   second, then the first. Both successors contribute one field and its
   alias. In the recursive leaf the two predecessors therefore occupy
   slots zero and two. Check the original tree as well as the current
   leaf before reducing the entire common successor prefix. *)
let diagonal_leaf st id body =
  let successor data slot = function
    | Split
        {
          slot = selected;
          data = owner;
          branches = [: _; Some (1, Bound (Var 0, next)) :];
          _;
        }
      when selected = slot && owner = data ->
        This next
    | _ -> Null
  in
  if
    st.nat_zero < 0 || st.nat_suc < 0
    || st.call_inference <> Unique
    || st.operand_capture <> None || rewriting_active st
    || st.globals.(id).sealed
  then false
  else
    match st.globals.(id).definition with
    | Function { tree = Some (Bind (Bind next)); builtin = None; _ } -> (
        let zero = constructor_info st st.nat_zero in
        let suc = constructor_info st st.nat_suc in
        zero.ordinal = 0 && suc.ordinal = 1
        && zero.datatype = suc.datatype
        &&
        match successor zero.datatype 1 next with
        | This inner -> (
            match successor zero.datatype 0 inner with
            | This (Body leaf) -> leaf == body
            | _ -> false)
        | Null -> false)
    | _ -> false

(* Recognize just the checked trees whose output constructor is known
   without reading a branch payload. Bound each telescope and clause. *)
module Constructor_tag = struct
  exception Unknown

  let require cond = if not cond then raise Unknown

  let ordinary st d =
    let g = global st d in
    match g.definition with
    | Datatype info when info.defined && not (g.sealed || info.record) -> info
    | _ -> raise Unknown

  let rec target st count = function
    | Pi (_, _, body) when count > 0 ->
        tick st;
        target st (count - 1) body
    | ty when count = 0 -> ty
    | _ -> raise Unknown

  (* Every point must return the declared datatype. The indexed
     case uses the first two fields in order, without any patterns.
     Inspect the result of each telescope to exclude path constructors. *)
  let points st d info =
    let rec applied n = function
      | Def h -> h = d && n = 0
      | App (t, _) when n > 0 ->
          tick st;
          applied (n - 1) t
      | _ -> false
    in
    require (Array.length info.constructors <= 32 && info.parameters <= 62);
    (match target st (info.parameters + info.indices) (global st d).type_ with
    | Sort (Universe _) -> ()
    | _ -> raise Unknown);
    Array.iter
      (fun c ->
        let meta = constructor_info st c in
        let arity = meta.parameters + meta.fields in
        require (arity <= 64 && not (global st c).sealed);
        let result = target st arity (global st c).type_ in
        match (info.indices, result) with
        | 0, t -> require (applied meta.parameters t)
        | 2, App (App (head, Var x), Var y)
          when meta.fields >= 2 && x = meta.fields - 1 && y = meta.fields - 2 ->
            require (applied meta.parameters head)
        | _ -> raise Unknown)
      info.constructors

  let indexed st d =
    let info = ordinary st d in
    require (info.indices = 2);
    points st d info

  let root st f =
    let g = global st f in
    match g.definition with
    | Function { tree = Some t; builtin = None; _ } when not g.sealed -> t
    | _ -> raise Unknown

  let rec split st k = function
    | Bind t when k < 64 ->
        tick st;
        split st (k + 1) t
    | Split { slot; data; branches; _ } when k > 0 && slot = k - 1 ->
        (k, data, branches)
    | _ -> raise Unknown

  (* An overloaded constructor can be a solved meta applied to its
     context. Only accept a constant solution or its exact eta expansion. *)
  let constructor st fn =
    let rec constant count = function
      | Lam (_, body) when count > 0 ->
          tick st;
          constant (count - 1) body
      | Con c when count = 0 -> c
      | Lam (_, App (Con c, Var 0)) when count = 0 -> c
      | _ -> raise Unknown
    in
    let rec parameters n = function
      | App (head, Var _) when n < 32 ->
          tick st;
          parameters (n + 1) head
      | Con c when n = 0 -> c
      | Meta m when n > 0 -> (
          match st.metas.(m).solution with
          | Some (VLam (_, { body; _ })) -> constant (n - 1) body
          | _ -> raise Unknown)
      | _ -> raise Unknown
    in
    parameters 0 fn

  (* A checked application combinator can wrap a constructor. Only
     accept an exact, saturated call with the function and argument
     in the last two slots and no intervening case split. *)
  let applies st prefix =
    let rec exact n = function
      | Bind t when n > 0 -> exact (n - 1) t
      | Body (App (Var 1, Var 0)) -> n = 0
      | _ -> false
    in
    let rec call n = function
      | App (fn, _) when n < 16 ->
          tick st;
          call (n + 1) fn
      | Def id -> exact (n + 2) (root st id)
      | _ -> false
    in
    call 0 prefix

  let select ?(through_apply = false) st d branches c extra result =
    let ci = constructor_info st c in
    require (ci.datatype = d && not (global st c).sealed);
    let rec leaf n extra t =
      if n = 0 then raise Unknown;
      tick st;
      match t with
      | Bound (Var _, t) -> leaf (n - 1) extra t
      | Bind t when extra > 0 -> leaf (n - 1) (extra - 1) t
      | Body body when extra = 0 ->
          let rec head n = function
            | App (App (prefix, fn), _)
              when through_apply && n = 0 && applies st prefix ->
                head 1 (Con (constructor st fn))
            | App (t, _) when n < 64 ->
                tick st;
                head (n + 1) t
            | Con c
              when (constructor_info st c).datatype = result
                   && (constructor_info st c).fields = n
                   && not (global st c).sealed ->
                c
            | _ -> raise Unknown
          in
          head 0 body
      | _ -> raise Unknown
    in
    match Iarray.get branches ci.ordinal with
    | Some (n, t) when n = ci.fields -> leaf 64 extra t
    | _ -> raise Unknown

  let candidate st data = function
    | VBlocked (f, _, blocker) when blocker = rigid && f >= 0 -> (
        let n = (datatype_info st data).indices in
        (n = 0 || n = 2)
        &&
        match (global st f).definition with
        | Function { tree = Some _; _ } -> true
        | _ -> false)
    | VDef (f, _) ->
        f = st.faces.transport && (datatype_info st data).indices = 2
    | _ -> false
end

type readback_query =
  | Parent of int
  | Pending of (int -> bool)
  | Calls of (int -> bool)

let rec eval st env term =
  match term with
  | Var index -> lookup env index
  | Def id -> global_value st id
  | Con id -> if id = st.nat_zero then VLit (Nat 0) else VCon (id, [])
  | Meta id -> (
      match st.metas.(id).solution with
      | Some value -> value
      | None -> VFlex (id, []))
  | Lam (binder, body) -> VLam (binder, { env; body })
  | Pi (binder, domain, body) -> VPi (binder, eval st env domain, { env; body })
  (* A dependent path family [fun i -> B (p i)] can become constant
     after solving B. Only skip the checked argument if a bounded walk
     proves that the lambda never reads its binding. *)
  | App
      ( Var index,
        (App (App (App (App (App (App (Def id, _), _), _), _), _), _) as operand)
      )
    when id >= 0 && id = st.faces.path_elim && st.operand_capture = None
         && not (rewriting_active st) ->
      let fn =
        match lookup env index with VFlex _ as v -> force st v | v -> v
      in
      let argument =
        match fn with
        | VLam (_, c) when term_slots 0 c.body land 1 = 0 -> VDef (erased, [])
        | _ -> eval st env operand
      in
      apply st fn argument
  (* Readback can share both occurrences of a large argument. In this
     binary call they are evaluated consecutively in the same environment.
     Preserve both argument positions, even when the function is stuck. *)
  | App (App ((Def _ as fn), (App _ as x)), y)
    when x == y && st.operand_capture = None && not (rewriting_active st) ->
      let arg = eval st env x in
      eval_application_from st env env 0 fn arg [ arg ]
  | App (App (head, Var previous), Var index)
    when previous = index + 1
         && st.operand_capture = None && st.call_inference = Unique -> (
      let supplied = drop_variables env index in
      match supplied with
      | _ :: _ :: tail -> eval_variable_call st env supplied tail index head
      | _ -> raise (Internal "unbound variable"))
  | App ((App (App (Def id, a), b) as fn), (App _ as arg))
    when st.call_inference = Unique && st.operand_capture = None
         && not (rewriting_active st) -> (
      let result = descending_result st id in
      if result < 0 then eval_application st env fn (eval st env arg) []
      else
        let y = eval st env b in
        let x = eval st env a in
        match (x, y) with
        | VLit ((Nat _ | Wide_nat _) as n), VLit ((Nat _ | Wide_nat _) as m)
          when compare_literals n m < 0 ->
            tick st;
            eval st [] (Con result)
        | _ -> apply_global st id [ x; y; eval st env arg ])
  | App (fn, operand) -> (
      (* Most operands are variables: read them without the stack check,
         poll, and dispatch that a call to [eval] pays on entry. *)
      let argument =
        match operand with
        | Var index -> lookup env index
        | _ -> eval st env operand
      in
      match st.operand_capture with
      | Some capture when captures_operand st capture fn ->
          let computation = eval_application st env fn argument [] in
          remember_operand st capture (Application_operand computation)
            { env; body = operand };
          computation
      | _ -> (
          match fn with
          | App _ | Def _ -> eval_application st env fn argument []
          | _ -> apply st (eval st env fn) argument))
  | Proj (Var slot, field, projection) ->
      project st (lookup env slot) field projection
  | Proj (Proj (App ((Proj _ as fn), arg), i, p), j, q)
    when st.operand_capture = None && not (rewriting_active st) ->
      project_application st env fn arg i p j q
  | Proj (App ((Proj _ as fn), arg), i, p)
    when st.operand_capture = None && not (rewriting_active st) ->
      project_application st env fn arg i p (-1) (-1)
  | Proj (record, field, projection) ->
      project st (eval st env record) field projection
  | Sort sort -> VSort (eval_sort st env sort)
  | Lit literal -> VLit literal

(* Observe one or two fields immediately after applying a projected
   function. Each fused body consumes its ordinary depth and step. A
   miss on the second field still projects the first helper's result. *)
and project_application st env fn arg i p j q =
  let arg = eval st env arg in
  let fn = eval st env fn in
  let finish value = if j < 0 then value else project st value j q in
  let ordinary () = finish (project st (apply st fn arg) i p) in
  (* Applying a retained call wraps the result again, and the immediate
     projection removes that wrapper. Select a visible helper on the image
     while preserving the original function on every fallback. *)
  match fn with
  | VDef (id, spine) | VCall (_, _, VDef (id, spine)) ->
      let select first =
        let args = arguments_of (EApp arg :: spine) in
        let second = if j < 0 then -1 else pair_field st first spine j q in
        enter st;
        tick st;
        if second < 0 then (
          let value = apply_global st first args in
          st.depth <- st.depth - 1;
          finish value)
        else (
          enter st;
          tick st;
          let value = apply_global st second args in
          st.depth <- st.depth - 2;
          value)
      in
      let first = pair_field st id spine i p in
      if first >= 0 then select first
      else
        let target = forwarded_pair st id spine in
        let first = if target < 0 then -1 else pair_field st target spine i p in
        if first < 0 then ordinary ()
        else (
          enter st;
          tick st;
          let value = select first in
          st.depth <- st.depth - 1;
          value)
  | _ -> ordinary ()

(* Every consumed operand is an in-scope variable. [supplied] starts with
   the rightmost argument, and [tail] starts at the next unconsumed slot. *)
and eval_variable_call st env supplied tail index head =
  let #(head, tail, next) = variable_run head tail (index + 2) in
  let count = next - index in
  let result =
    match head with
    | Meta id -> eval_meta_slice st id supplied tail count
    | Def id -> (
        (* A saturated field call needs only the record at the head of [supplied]. *)
        let global = st.globals.(id) in
        match global.call_plan with
        | Field_call plan when plan.remaining_binders = count - 1 -> (
            match global.definition with
            | Function { tree = Some (Bind tree); builtin = None; _ }
              when tree == plan.after_first ->
                enter st;
                tick st;
                let value =
                  project st (List.hd supplied) plan.field plan.projection
                in
                st.depth <- st.depth - 1;
                This value
            | _ -> Null)
        | _ -> Null)
    | _ -> Null
  in
  match result with
  | This value -> value
  | Null ->
      let #(first, rest) = collect_slice supplied tail [] in
      eval_application_from st env tail next head first rest

and eval_meta_slice st id supplied tail count =
  match st.metas.(id).solution with
  | None -> This (VFlex (id, slice_spine supplied tail))
  | Some (VLam (_, closure)) -> (
      match applied_leaf closure.body (count - 1) with
      | Null -> Null
      | This body ->
          enter st;
          let value =
            match body with
            | Var slot -> slice_variable supplied count closure.env slot
            | Proj (Var slot, field, projection) ->
                project st
                  (slice_variable supplied count closure.env slot)
                  field projection
            (* These operands read a single slot and never capture its binding cell. *)
            | App ((Def _ as head), Var slot) ->
                eval_application st [] head
                  (slice_variable supplied count closure.env slot)
                  []
            | Sort (Universe (Var slot)) ->
                VSort
                  (VUniverse (slice_variable supplied count closure.env slot))
            | Def _ | Con _ | Lit _ | Meta _ -> eval st [] body
            | _ -> eval st (bind_slice supplied tail closure.env) body
          in
          st.depth <- st.depth - 1;
          This value)
  | Some _ -> Null

and eval_sort st env = function
  | Universe level -> VUniverse (eval st env level)
  | Proposition level -> VProposition (eval st env level)
  | Omega level -> VOmega level
  | Strict level -> VStrict (eval st env level)
  | Strict_omega level -> VStrict_omega level
  | Proposition_omega level -> VProposition_omega level
  | Interval_universe -> VInterval_universe
  | Level_universe ->
      if st.level_universe then VLevel_universe else VUniverse zero_level
  | Size_universe -> VSize_universe

(* Hold the first argument separately. Neutral globals can build their
   retained spine directly, without boxing that argument in a temporary list. *)
and eval_application st env head first rest =
  if st.faces.path < 0 then eval_application_from st env env 0 head first rest
  else
    match head with
    | App (App (App (App (App (Def id, level), family), left), right), path)
      when st.operand_capture = None
           && (not (rewriting_active st))
           && (not st.globals.(id).sealed)
           && st.globals.(id).definition = Primitive Path_apply ->
        eval_path st env id level family left right path first rest
    | _ -> eval_application_from st env env 0 head first rest

(* The point is evaluated first. Once it selects an endpoint the other
   inputs are unnecessary. In the interior try the path before building
   its type and endpoints. Keep the original arguments except when
   forcing the path exposes a constructor needed by a later split. *)
and eval_path st env id level family left right path first rest =
  tick st;
  let point = force st first in
  match interval_endpoint st point with
  | Some Interval_zero -> apply_all st (eval st env left) rest
  | Some _ -> apply_all st (eval st env right) rest
  | None -> (
      let original = eval st env path in
      let path = force st original in
      match path_body st path point with
      | This value -> apply_all st value rest
      | Null ->
          let right = eval st env right in
          let left = eval st env left in
          let family = eval st env family in
          let level = eval st env level in
          let stored = match path with VCon _ -> path | _ -> original in
          interval_stuck id
            (level :: family :: left :: right :: stored :: first :: rest)
            [ point; path ])

(* Reading a spine from right to left often visits the enclosing
   variables in order. [tail] is [env] without its first [next] cells.
   Read each ascending run in one pass, restarting for earlier slots. *)
and eval_application_from st env tail next head first rest =
  match head with
  | App (fn, Var index) -> (
      let cursor =
        if index = next then tail
        else if index > next then drop_variables tail (index - next)
        else drop_variables env index
      in
      match cursor with
      | value :: tail ->
          eval_application_from st env tail (index + 1) fn value (first :: rest)
      | [] -> raise (Internal "unbound variable"))
  | App (fn, argument) ->
      let argument = eval st env argument in
      eval_application_from st env tail next fn argument (first :: rest)
  | Def id -> (
      let global = st.globals.(id) in
      match global.definition with
      | Function _ when st.call_inference <> Unique ->
          apply_global st id (first :: rest)
      | Function { tree = Some (Bind tree); builtin = None; _ }
        when direct_case_entry st.evaluation global.call_plan rest ->
          (* The collector already holds [first] outside [rest]. A body can
             use its bindings immediately. Other nodes can get stuck or
             rewrite and need the original call, including surplus arguments. *)
          enter st;
          let value =
            match global.call_plan with
            | Field_call plan when plan.after_first == tree -> (
                let #(record, surplus) =
                  field_argument plan.remaining_binders first rest
                in
                match record with
                | This record ->
                    tick st;
                    apply_all st
                      (project st record plan.field plan.projection)
                      surplus
                | Null ->
                    let all = first :: rest in
                    stuck_run st id all (VDef (id, spine_of all)))
            | _ -> (
                match rest with
                | [] ->
                    let only = [ first ] in
                    run st id tree only 1 [] only
                | _ -> (
                    let #(leaf, env, size, surplus) =
                      bind_call tree [ first ] 1 rest
                    in
                    match leaf with
                    | Body body -> case_body st body env surplus
                    | _ -> run st id leaf env size surplus (first :: rest)))
          in
          st.depth <- st.depth - 1;
          value
      | Primitive Level_suc when rest = [] -> level_successor st first
      | Primitive Level_max as definition -> (
          match rest with
          | [ right ] -> level_maximum st first right
          | _ -> apply_definition st id definition (first :: rest))
      | (Axiom | Datatype _) as definition when rewriting_active st ->
          apply_definition st id definition (first :: rest)
      | Axiom | Datatype _ ->
          (* Without rewrite rules, nothing is live across the spine. *)
          VDef
            ( id,
              List.fold_left
                (fun spine value -> EApp value :: spine)
                [ EApp first ] rest )
      | definition -> apply_definition st id definition (first :: rest))
  (* A plain constructor conses each operand onto its fields. Build
     the final field list directly, leaving numeral forcing to [apply]. *)
  | Con id when id <> st.nat_zero && id <> st.nat_suc ->
      VCon (id, List.rev_append rest [ first ])
  | _ -> apply_from st (eval st env head) first rest

(* A restart at slot zero needs no traversal. For a gap, skip four cells
   per iteration as in [Term.lookup], retaining the original suffix. *)
and[@zero_alloc] drop_variables env n =
  if n = 0 then env
  else
    match env with
    | _ :: _ :: _ :: _ :: tail when n >= 4 -> drop_variables tail (n - 4)
    | _ :: tail when n = 1 -> tail
    | _ :: _ :: tail when n = 2 -> tail
    | _ :: _ :: _ :: tail when n = 3 -> tail
    | _ -> raise (Internal "unbound variable")

and global_value st id =
  match st.globals.(id).definition with
  | Function { constant = Some value; _ } -> value
  | Function _ -> apply_global st id []
  | Primitive Level_zero -> zero_level
  | Axiom when rewriting_active st -> rewrite st id [] (VDef (id, []))
  | _ -> VDef (id, [])

and remember_call st id spine result =
  if st.call_inference <> Unique then (
    tick st;
    let result = match result with VCall (_, _, v) -> v | _ -> result in
    VCall (id, spine, result))
  else result

and apply_global st id arguments =
  let definition = st.globals.(id).definition in
  let value = apply_definition st id definition arguments in
  match definition with
  | Function _
    when st.call_inference <> Unique
         && arguments <> [] && st.operand_capture = None ->
      charge st (List.length arguments);
      remember_call st id (spine_of arguments) value
  | _ -> value

and apply_definition st id definition arguments =
  match definition with
  | Function fn -> (
      match fn.tree with
      | None ->
          stuck_run st id arguments
            (VBlocked (id, spine_of arguments, undefined id))
      | Some tree -> (
          let fast =
            match fn.builtin with
            | Some builtin -> builtin_nat st id builtin arguments
            | None -> Null
          in
          match fast with
          | This value -> value
          | Null ->
              enter st;
              let value =
                match (st.evaluation, arguments) with
                | Projections cache, _ -> (
                    match Case_projection.reduce st cache id tree arguments with
                    | Null -> run st id tree [] 0 arguments arguments
                    | This value ->
                        tick st;
                        cache.reductions <- cache.reductions + 1;
                        value)
                | Families cache, [ first ] ->
                    let target = family_target st cache id tree first in
                    if target < 0 then run st id tree [] 0 arguments arguments
                    else (
                      tick st;
                      global_value st target)
                | _ -> run st id tree [] 0 arguments arguments
              in
              st.depth <- st.depth - 1;
              value))
  | Primitive primitive -> (
      match (primitive, arguments) with
      | Level_suc, [ level ] -> level_successor st level
      | Level_max, [ left; right ] -> level_maximum st left right
      | Level_zero, [] -> zero_level
      | Strict strict, _ -> apply_strict st id strict arguments
      | Text_operation operation, _ -> apply_text st id operation arguments
      | Word_operation operation, _ -> apply_word st id operation arguments
      | Float_operation operation, _ -> apply_float st id operation arguments
      | Name_operation operation, _ -> apply_name st id operation arguments
      | Conversion_injective (_, refl), _ ->
          apply_injective st id refl arguments
      | Erase_equality refl, [ _; _; left; right; _ ] -> (
          match erase_endpoints st left right with
          | Matched -> VCon (refl, [])
          | Waiting blocker -> VBlocked (id, spine_of arguments, blocker)
          | Unmatched | Undecided -> VBlocked (id, spine_of arguments, rigid))
      | (Interval_min | Interval_max), [ left; right ] ->
          interval_connection st id primitive left right arguments
      | Interval_negation names, [ operand ] ->
          interval_negation st id names operand arguments
      | Sub_out inclusion, _ :: _ :: face :: partial :: element :: rest ->
          sub_out st id inclusion face partial element rest arguments
      | Path_apply, _ :: _ :: left :: right :: path :: point :: rest ->
          path_apply st id left right path point rest arguments
      | ( Partial_union _,
          level :: left_face :: right_face :: family :: left :: right :: rest )
        ->
          (* The proof of [IsOne] that a partial element is applied to is
             irrelevant, so a stuck union keeps the canonical one. *)
          let rest, arguments =
            match rest with
            | _ :: later ->
                let rest = VDef (erased, []) :: later in
                ( rest,
                  level :: left_face :: right_face :: family :: left :: right
                  :: rest )
            | [] -> (rest, arguments)
          in
          partial_union st id left_face right_face left right rest arguments
      | Kan (Face_forall, names), [ line ] ->
          face_forall st id names line arguments
      | Kan (Glue_type _, _), _ :: _ :: _ :: face :: side :: _ :: rest
      | Kan (Glue _, _), _ :: _ :: _ :: face :: _ :: _ :: side :: _ :: rest
      | Kan (Glue_universe _, _), _ :: face :: _ :: _ :: side :: _ :: rest -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Interval_one ->
              apply_all st (apply st side (VDef (erased, []))) rest
          | _ -> interval_stuck id arguments [ face ])
      | ( Kan (Unglue { equiv_fun; glue }, _),
          la :: lt :: base :: face :: family :: equiv :: element :: rest ) -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Interval_one ->
              apply_all st
                (glue_image st equiv_fun la lt base family equiv element)
                rest
          | _ -> (
              match force st element with
              | VDef (head, [ EApp base; _; _; _; _; _; _; _ ]) when head = glue
                ->
                  apply_all st base rest
              | element -> interval_stuck id arguments [ face; element ]))
      | ( Kan (Unglue_universe { transport; glue }, names),
          level :: face :: family :: _ :: element :: rest ) -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Interval_one ->
              apply_all st
                (transport_back st names transport level family element)
                rest
          | _ -> (
              match force st element with
              | VDef (head, [ EApp base; _; _; _; _; _ ]) when head = glue ->
                  apply_all st base rest
              | element -> interval_stuck id arguments [ face; element ]))
      | Kan (Transport, names), level :: family :: face :: base :: rest ->
          transport st id names level family face base rest arguments
      | ( Kan (Homogeneous_composition, names),
          level :: type_ :: face :: sides :: base :: rest ) ->
          composition st id names level type_ face sides base rest arguments
      | ( Kan (Composition { transport; composition }, names),
          level :: family :: face :: sides :: base :: rest ) ->
          heterogeneous_composition st ~transport ~composition names level
            family face sides base rest
      | _ -> VDef (id, spine_of arguments))
  | Axiom | Datatype _ ->
      stuck_run st id arguments (VDef (id, spine_of arguments))
  | Constructor _ -> raise (Internal "constructor used as a definition")

(* An application that its definition leaves stuck, which rewrite rules for
   its head may still reduce, as in Agda's [rewrite]: when a rule matches,
   its right-hand side replaces the arguments it consumes. *)
and[@inline] stuck_run st id arguments stuck =
  if rewriting_active st then rewrite st id arguments stuck else stuck

and rewrite st id arguments stuck =
  match rewrite_rules_for st id with
  | [] -> stuck
  | rules -> try_rewrite st arguments (List.length arguments) stuck rigid rules

and try_rewrite st arguments count stuck blocker = function
  | [] -> (
      if
        (* No rule applies. One that may apply once a metavariable is solved
         makes the application wait for it. *)
        blocker = rigid
      then stuck
      else
        match stuck with
        | VDef (id, spine) -> VBlocked (id, spine, blocker)
        | VBlocked (id, spine, existing) when existing = rigid ->
            VBlocked (id, spine, blocker)
        | _ -> stuck)
  | rule :: rest -> (
      if count < rule.arity then
        try_rewrite st arguments count stuck blocker rest
      else
        let bound = Array.make rule.variables (VDef (erased, [])) in
        let rec consume patterns arguments =
          match (patterns, arguments) with
          | pattern :: patterns, argument :: arguments -> (
              match match_rewrite st bound pattern argument with
              | Matched -> consume patterns arguments
              | outcome -> (outcome, arguments))
          | _, arguments -> (Matched, arguments)
        in
        match consume rule.patterns arguments with
        | Matched, remaining ->
            tick st;
            (* Arguments are evaluated eagerly, so a rule whose right-hand
               side applies its own head can recurse without bound where
               Agda's lazy reduction stops; the depth bound catches it. *)
            enter st;
            let env =
              Array.fold_left (fun env value -> value :: env) [] bound
            in
            let value = apply_all st (eval st env rule.rhs) remaining in
            let value =
              if st.rewriting.constructor_heads then force st value else value
            in
            st.depth <- st.depth - 1;
            value
        | Unmatched, _ -> try_rewrite st arguments count stuck blocker rest
        | Undecided, _ -> try_rewrite st arguments count stuck blocker []
        | Waiting waiting, _ ->
            try_rewrite st arguments count stuck
              (if blocker = rigid then waiting else blocker)
              rest)

(* Agda's [match] of a non-linear pattern against a term: the term is
   reduced as far as the pattern needs. A value of a record type with eta
   is compared by its fields. *)
and match_rewrite st bound pattern value =
  match pattern with
  | Rewrite_variable level ->
      bound.(level) <- value;
      Matched
  | Rewrite_repeat (level, first_order) ->
      same_value st first_order bound.(level) value
  | Rewrite_literal literal -> match_literal st literal value
  | Rewrite_application (head, patterns) ->
      tick st;
      enter st;
      let outcome =
        match force st value with
        | (VDef (other, spine) | VBlocked (other, spine, _)) when other = head
          ->
            let rec applied arguments = function
              | [] -> Some arguments
              | EApp argument :: rest -> applied (argument :: arguments) rest
              | EProj _ :: _ -> None
            in
            match_all st bound patterns (applied [] spine)
        | VCon (constructor, fields) when constructor = head ->
            match_all st bound patterns (Some (List.rev fields))
        | VLit ((Nat _ | Wide_nat _) as number)
          when head = st.nat_zero && st.nat_zero >= 0 ->
            if natural_zero number then match_all st bound patterns (Some [])
            else Unmatched
        | VLit ((Nat _ | Wide_nat _) as number)
          when head = st.nat_suc && st.nat_suc >= 0 ->
            if not (natural_zero number) then
              match_all st bound patterns (Some [ VLit (natural_pred number) ])
            else Unmatched
        | forced -> (
            match st.globals.(head).definition with
            | Constructor { datatype; _ } when eta_record st datatype ->
                let info = datatype_info st datatype in
                let fields =
                  Array.to_list
                    (Array.mapi
                       (fun field projection ->
                         if irrelevant_field info field then VDef (erased, [])
                         else project st forced field projection)
                       info.projections)
                in
                match_all st bound patterns (Some fields)
            | _ -> (
                match forced with
                | VFlex (meta, _) -> Waiting meta
                | VBlocked (_, _, blocker) when blocker <> rigid ->
                    Waiting blocker
                | _ -> Unmatched))
      in
      st.depth <- st.depth - 1;
      outcome

and match_all st bound patterns = function
  | None -> Unmatched
  | Some arguments ->
      let rec go patterns arguments =
        match (patterns, arguments) with
        | [], [] -> Matched
        | pattern :: patterns, argument :: arguments -> (
            match match_rewrite st bound pattern argument with
            | Matched -> go patterns arguments
            | outcome -> outcome)
        | _ -> Unmatched
      in
      go patterns arguments

(* Agda compares a repeated pattern variable with its first binding by
   typed conversion. Without types, agx decides the cases that do not
   depend on them: identical values are convertible, and distinct
   constructors or literals are not. At a datatype without eta
   ([first_order]), distinct variables, constructors, and postulates
   without rules are not convertible either, nor are their applications
   to arguments that are not. A lambda or a stuck function could be
   convertible with something else, so those stay undecided. A mismatch
   is reported only when it is certain. *)
and same_value st first_order left right =
  if left == right then Matched
  else (
    tick st;
    enter st;
    let datatype_constructor constructor =
      not (eta_record st (constructor_info st constructor).datatype)
    in
    (* A head that no rule or clause can change. *)
    let settled = function
      | VRigid (variable, _) -> Some (-variable - 1)
      | VDef (id, _)
        when st.globals.(id).definition = Axiom && rewrite_rules_for st id = []
        ->
          Some id
      | VCon (constructor, _) when datatype_constructor constructor ->
          Some constructor
      | _ -> None
    in
    (* Two applications of one head differ when their arguments do, if the
       head cannot compute and their type has no eta. *)
    let rec spines certain left right =
      match (left, right) with
      | [], [] -> Matched
      | EApp left :: lefts, EApp right :: rights -> (
          match same_value st false left right with
          | Matched -> spines certain lefts rights
          | Unmatched when not certain -> Undecided
          | outcome -> outcome)
      | EProj (field, left) :: lefts, EProj (other, right) :: rights
        when field = other && left = right ->
          spines certain lefts rights
      | _ -> if certain then Unmatched else Undecided
    in
    let rec fields first_order left right =
      match (left, right) with
      | left :: lefts, right :: rights -> (
          match same_value st first_order left right with
          | Matched -> fields first_order lefts rights
          | outcome -> outcome)
      | _ -> Matched
    in
    let outcome =
      match (force st left, force st right) with
      | VFlex (meta, _), _ | _, VFlex (meta, _) -> Waiting meta
      | VBlocked (_, _, blocker), _
        when blocker <> rigid && not (is_undefined blocker) ->
          Waiting blocker
      | _, VBlocked (_, _, blocker)
        when blocker <> rigid && not (is_undefined blocker) ->
          Waiting blocker
      | VLit left, VLit right ->
          if equal_literals left right then Matched else Unmatched
      | ( VLit ((Nat _ | Wide_nat _) as number),
          VCon (constructor, [ predecessor ]) )
      | ( VCon (constructor, [ predecessor ]),
          VLit ((Nat _ | Wide_nat _) as number) )
        when constructor = st.nat_suc ->
          if natural_zero number then Unmatched
          else same_value st true (VLit (natural_pred number)) predecessor
      (* Distinct constructors at one type belong to a datatype, since a
         record has one. *)
      | VCon (left, lefts), VCon (right, rights) ->
          if left <> right then Unmatched
          else fields (left = st.nat_suc) lefts rights
      (* A record with eta: compare the fields with the other side's
         projections, as conversion does. *)
      | (VCon (constructor, values), other | other, VCon (constructor, values))
        when not (datatype_constructor constructor) ->
          let info =
            datatype_info st (constructor_info st constructor).datatype
          in
          (* Irrelevant fields are convertible. *)
          let rec go field = function
            | [] -> Matched
            | _ :: values when irrelevant_field info field ->
                go (field + 1) values
            | value :: values -> (
                match
                  same_value st false value
                    (project st other field info.projections.(field))
                with
                | Matched -> go (field + 1) values
                | outcome -> outcome)
          in
          go 0 (List.rev values)
      | (VRigid (left, lefts) as head), VRigid (right, rights) when left = right
        ->
          spines (first_order && settled head <> None) lefts rights
      | ( ((VDef (left, lefts) | VBlocked (left, lefts, _)) as head),
          (VDef (right, rights) | VBlocked (right, rights, _)) )
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | VLit _, other | other, VLit _ -> (
          match settled other with
          | Some _ when first_order -> Unmatched
          | _ -> Undecided)
      | left, right -> (
          match (settled left, settled right) with
          | Some left, Some right when first_order && left <> right -> Unmatched
          | _ -> Undecided)
    in
    st.depth <- st.depth - 1;
    outcome)

and match_literal st literal value =
  tick st;
  match (literal, force st value) with
  | _, VLit other -> if equal_literals literal other then Matched else Unmatched
  | ((Nat _ | Wide_nat _) as number), VCon (constructor, [ predecessor ])
    when constructor = st.nat_suc && st.nat_suc >= 0 ->
      if natural_zero number then Unmatched
      else match_literal st (natural_pred number) predecessor
  | _, VFlex (meta, _) -> Waiting meta
  | _, VBlocked (_, _, blocker) when blocker <> rigid -> Waiting blocker
  | _ -> Unmatched

and apply_strict st id strict arguments =
  match arguments with
  | _ :: _ :: _ :: _ :: input :: continuation :: rest ->
      tick st;
      enter st;
      let input = force st input in
      let blocker =
        match input with
        | VCall _ | VField_transport _ -> assert false
        | VFlex (meta, _) -> Some meta
        | VBlocked (_, _, blocker) -> Some blocker
        | VDef (head, _) -> (
            match (global st head).definition with
            | Datatype _ -> None
            | _ when head = erased -> None
            | _ -> Some rigid)
        | VRigid _ -> Some rigid
        | VCon _ | VLam _ | VPi _ | VSort _ | VLit _ | VLevel _ -> None
      in
      let result =
        match blocker with
        | Some blocker -> VBlocked (id, spine_of arguments, blocker)
        | None ->
            let result =
              match strict with
              | Force -> apply st continuation input
              | Force_lemma refl -> VCon (refl, [])
            in
            apply_all st result rest
      in
      st.depth <- st.depth - 1;
      result
  | _ -> VDef (id, spine_of arguments)

and apply_text st id operation arguments =
  let blocked first second =
    let blocker = function
      | VFlex (meta, _) | VBlocked (_, _, meta) -> meta
      | _ -> rigid
    in
    let first = blocker first in
    VBlocked
      (id, spine_of arguments, if first = rigid then blocker second else first)
  in
  let boolean value =
    VCon ((if value then st.bool_true else st.bool_false), [])
  in
  tick st;
  match (operation, arguments) with
  | ( ( Char_to_nat | Nat_to_char | Char_property _ | Char_upper | Char_lower
      | Show_char | Show_string | String_to_list _ | String_from_list _
      | String_uncons _ | Show_nat | Show_int _ ),
      [ input ] ) -> (
      let input = force st input in
      match (operation, input) with
      | Char_to_nat, VLit (Character scalar) -> VLit (Nat scalar)
      | Nat_to_char, VLit ((Nat _ | Wide_nat _) as number) ->
          let scalar =
            match number with
            | Nat n -> n mod 0x110000
            | _ -> (
                match natural_div_mod number (Nat 0x10ffff) with
                | _, Nat n -> n
                | _ -> raise (Internal "character remainder"))
          in
          VLit
            (Character
               (if scalar >= 0xd800 && scalar <= 0xdfff then 0xfffd else scalar))
      | Show_nat, VLit (Nat number) -> VLit (text (string_of_int number))
      | Show_nat, VLit (Wide_nat number) -> VLit (text (Wide.to_string number))
      | Char_property property, VLit (Character scalar) ->
          boolean (character_property property scalar)
      | Char_upper, VLit (Character scalar) ->
          VLit (Character (Unicode.to_upper scalar))
      | Char_lower, VLit (Character scalar) ->
          VLit (Character (Unicode.to_lower scalar))
      | Show_char, VLit (Character scalar) ->
          VLit (text (display_character scalar))
      | Show_string, VLit (Text (bytes, start)) ->
          VLit (text (display_string st bytes ~start))
      | String_to_list constructors, VLit (Text (bytes, start)) ->
          string_to_list st constructors bytes ~start
      | String_from_list constructors, value -> (
          match string_from_list st constructors value with
          | Ok bytes -> VLit (text bytes)
          | Error stuck -> blocked stuck stuck)
      | String_uncons { nothing; _ }, VLit (Text ("", _)) -> VCon (nothing, [])
      | String_uncons { just; pair; _ }, VLit (Text (bytes, start)) ->
          let head = Utf8.decode bytes ~offset:start in
          if head.#scalar < 0 then
            raise (Internal "invalid UTF-8 in a checked string");
          let start = start + head.#width in
          let suffix = String.length bytes - start in
          let tail =
            if start >= suffix then (
              charge st suffix;
              text (String.sub bytes start suffix))
            else Text (bytes, start)
          in
          let tail = VLit tail in
          VCon (just, [ VCon (pair, [ tail; VLit (Character head.#scalar) ]) ])
      | Show_int { positive; negative }, VCon (constructor, [ magnitude ])
        when constructor = positive || constructor = negative -> (
          match force st magnitude with
          | VLit (Nat number) ->
              let value =
                if constructor = positive then number else -1 - number
              in
              VLit (text (string_of_int value))
          | VLit (Wide_nat number) ->
              let value =
                if constructor = positive then Wide.to_string number
                else
                  "-"
                  ^ Wide.to_string
                      (widen (natural_result (Wide.add number one)))
              in
              VLit (text value)
          | magnitude -> blocked magnitude magnitude)
      | _ -> blocked input input)
  | (Char_equal | String_append | String_equal), [ left; right ] -> (
      let left = force st left and right = force st right in
      match (operation, left, right) with
      | Char_equal, VLit (Character left), VLit (Character right) ->
          boolean (left = right)
      | String_append, VLit (Text ("", _)), (VLit (Text _) as right) -> right
      | String_append, (VLit (Text _) as left), VLit (Text ("", _)) -> left
      | ( String_append,
          VLit (Text (left, left_start)),
          VLit (Text (right, right_start)) ) ->
          let size = String.length left - left_start in
          let added = String.length right - right_start in
          if added > Sys.max_string_length - size then
            raise (Resource_exhausted Literal);
          charge st (size + added);
          let joined =
            if left_start = 0 && right_start = 0 then left ^ right
            else
              let output = Bytes.create (size + added) in
              Bytes.blit_string left left_start output 0 size;
              Bytes.blit_string right right_start output size added;
              Bytes.unsafe_to_string output
          in
          VLit (text joined)
      | ( String_equal,
          VLit (Text (left, left_start)),
          VLit (Text (right, right_start)) ) ->
          let size = String.length left - left_start in
          if left == right && left_start = right_start then boolean true
          else if size <> String.length right - right_start then boolean false
          else (
            charge st size;
            boolean (equal_text left left_start right right_start))
      | _ -> blocked left right)
  | _ -> VDef (id, spine_of arguments)

(* Agda qualifies the constructor of a datatype by the datatype, whose module
   holds it. A record's constructor belongs to the enclosing module. *)
and qualified_name st id =
  let name = (global st id).name in
  match (global st id).definition with
  | Constructor { datatype; _ }
    when match (global st datatype).definition with
         | Datatype { record; _ } -> not record
         | _ -> false ->
      let parts = String.split_on_char '.' name in
      (global st datatype).name ^ "." ^ List.nth parts (List.length parts - 1)
  | _ -> name

(* Name comparison uses definition and copy identities. Showing a name
   uses the spelling of the declaration or its copy. *)
and apply_name st id operation arguments =
  let blocked value =
    let blocker =
      match value with
      | VFlex (meta, _) | VBlocked (_, _, meta) -> meta
      | _ -> rigid
    in
    VBlocked (id, spine_of arguments, blocker)
  in
  match (operation, arguments) with
  | Show_name, [ name ] -> (
      tick st;
      match force st name with
      | VLit (Name (Defined_name name | Refixed_name (name, _))) ->
          VLit (text (qualified_name st name))
      | VLit (Name (Copied_name { spelling; _ })) -> VLit (text spelling)
      | name -> blocked name)
  | Name_fixity kit, [ name ] -> (
      tick st;
      match force st name with
      | VLit (Name name) ->
          let fixity =
            match name with
            | Refixed_name (_, fixity)
            | Copied_name { refixed = Some fixity; _ } ->
                Some fixity
            | Defined_name id | Copied_name { target = id; _ } ->
                st.globals.(id).declared_fixity
          in
          let associativity, precedence =
            match fixity with
            | None -> (kit.non_assoc, VCon (kit.unrelated, []))
            | Some (assoc, level) ->
                let constructor =
                  match assoc with
                  | Left_assoc -> kit.left_assoc
                  | Right_assoc -> kit.right_assoc
                  | Non_assoc -> kit.non_assoc
                in
                (constructor, VCon (kit.related, [ VLit (Float level) ]))
          in
          VCon (kit.make, [ precedence; VCon (associativity, []) ])
      | value -> blocked value)
  | (Name_equal | Name_less), [ left; right ] -> (
      tick st;
      match (force st left, force st right) with
      | VLit (Name left), VLit (Name right) ->
          let order = compare_names left right in
          let value = if operation = Name_equal then order = 0 else order < 0 in
          VCon ((if value then st.bool_true else st.bool_false), [])
      | VLit (Name _), other | other, _ -> blocked other)
  | _ -> VDef (id, spine_of arguments)

and apply_float st id operation arguments =
  let result x = VLit (Float x) in
  let boolean b = VCon ((if b then st.bool_true else st.bool_false), []) in
  let nothing ids = VCon (ids.none, []) in
  let just ids value = VCon (ids.some, [ value ]) in
  let blocked value = blocked_primitive id arguments value in
  let integer ids value consume =
    match force st value with
    | VCon (con, [ payload ]) when con = ids.pos || con = ids.negsuc -> (
        match force st payload with
        | VLit ((Nat _ | Wide_nat _) as n) -> consume (con = ids.negsuc) n
        | value -> blocked value)
    | value -> blocked value
  in
  tick st;
  match (operation, arguments) with
  | Float_from_nat, [ input ] -> (
      match force st input with
      | VLit ((Nat _ | Wide_nat _) as n) -> result (natural_float n)
      | other -> blocked other)
  | Float_from_int ids, [ input ] ->
      integer ids input (fun negative n -> result (integer_float negative n))
  | Float_encode (ids, optional), [ mantissa; exponent ] ->
      integer ids mantissa (fun neg_m m ->
          integer ids exponent (fun neg_e e ->
              match (m, e) with
              | Nat m, Nat e ->
                  let m = if neg_m then -1 - m else m in
                  let e = if neg_e then -1 - e else e in
                  if
                    m < -9007199254740991 || m > 9007199254740991 || e < -1075
                    || e > 971
                  then nothing optional
                  else just optional (result (ldexp (float_of_int m) e))
              | _ -> nothing optional))
  | ( ( Float_equal | Float_less | Float_le | Float_add | Float_sub | Float_mul
      | Float_div ),
      [ a; b ] ) -> (
      match force st a with
      | VLit (Float x) -> (
          match force st b with
          | VLit (Float y) -> (
              match operation with
              | Float_equal -> boolean (x = y)
              | Float_less -> boolean (x < y)
              | Float_le -> boolean (x <= y)
              | Float_add -> result (x +. y)
              | Float_sub -> result (x -. y)
              | Float_mul -> result (x *. y)
              | Float_div -> result (x /. y)
              | _ -> raise (Internal "binary float primitive"))
          | other -> blocked other)
      | other -> blocked other)
  | ( ( Float_infinite | Float_nan | Float_negative_zero | Float_safe_integer
      | Float_negate | Float_sqrt | Float_to_word _ | Float_round _
      | Float_decode _ | Float_to_ratio _ ),
      [ input ] ) -> (
      match force st input with
      | VLit (Float x) -> (
          match operation with
          | Float_infinite -> boolean (Float.is_infinite x)
          | Float_nan -> boolean (Float.is_nan x)
          | Float_negative_zero -> boolean (x = 0. && Float.sign_bit x)
          | Float_safe_integer ->
              boolean (abs_float x < 0x1p53 && Float.is_integer x)
          | Float_negate -> result (-.x)
          | Float_sqrt -> result (sqrt x)
          | Float_to_word optional ->
              if Float.is_nan x then nothing optional
              else
                let bits = Int64.bits_of_float x in
                let high = Int64.to_int (Int64.shift_right_logical bits 32) in
                let low = Int64.to_int bits land 0xffff_ffff in
                just optional (VLit (Word { high; low }))
          | Float_round (mode, ids, optional) ->
              if Float.is_finite x then
                just optional (integral_float ids (rounded_float mode x))
              else nothing optional
          | Float_to_ratio (ids, pair) -> float_ratio ids pair x
          | Float_decode (ids, optional, pair) ->
              if not (Float.is_finite x) then nothing optional
                (* The pinned normalizer divides out factors of two until
                  odd. Neither signed zero reaches that stopping point. *)
              else if x = 0. then raise (Resource_exhausted Steps)
              else
                let n, e = decode_float x in
                just optional
                  (VCon (pair, [ integer_value ids e; integer_value ids n ]))
          | _ -> raise (Internal "unary float primitive"))
      | other -> blocked other)
  | _ -> VDef (id, spine_of arguments)

and apply_word st id operation arguments =
  match arguments with
  | [ input ] -> (
      tick st;
      match (operation, force st input) with
      | Word_from_nat, VLit (Nat number) ->
          if number < 0 then raise (Resource_exhausted Literal);
          VLit (Word { high = number lsr 32; low = number land 0xffff_ffff })
      | Word_from_nat, VLit (Wide_nat number) ->
          let high, low = Wide.low_word number in
          VLit (Word { high; low })
      | Word_to_nat, VLit (Word { high; low }) ->
          if high > max_int lsr 32 then
            VLit (natural_of_wide (Wide.of_word ~high ~low))
          else VLit (Nat ((high lsl 32) lor low))
      | _, input -> blocked_primitive id arguments input)
  | _ -> VDef (id, spine_of arguments)

(* The primitive compares untyped normal forms. Restrict comparison to
   data and bare variables, even under constructors. In particular neither
   normalizing a lambda body nor typed eta conversion is sound here (0664). *)
and erase_endpoints st left right =
  tick st;
  enter st;
  let rec fields left right =
    match (left, right) with
    | [], [] -> Matched
    | x :: xs, y :: ys -> (
        match erase_endpoints st x y with
        | Matched -> fields xs ys
        | outcome -> outcome)
    | _ -> Unmatched
  in
  let result =
    match (force st left, force st right) with
    | VFlex (meta, _), _ | _, VFlex (meta, _) -> Waiting meta
    | VBlocked (_, _, blocker), _ when blocker <> rigid -> Waiting blocker
    | _, VBlocked (_, _, blocker) when blocker <> rigid -> Waiting blocker
    | VLit x, VLit y ->
        (match x with
        | Text (bytes, start) -> charge st (String.length bytes - start)
        | _ -> ());
        if equal_literals x y then Matched else Unmatched
    | VRigid (x, []), VRigid (y, []) when x = y -> Matched
    | VCon (x, xs), VCon (y, ys) when x = y -> fields xs ys
    | _ -> Undecided
  in
  st.depth <- st.depth - 1;
  result

and apply_injective st id refl arguments =
  match arguments with
  | [ _; _; proof ] -> (
      tick st;
      match force st proof with
      | VCon (constructor, []) when constructor = refl -> VCon (refl, [])
      | proof -> blocked_primitive id arguments proof)
  | _ -> VDef (id, spine_of arguments)

(* Agda's reduction of the De Morgan operations on the interval. A
   connection returns its absorbing element, or its other argument, when one
   argument is an endpoint. Negation swaps the endpoints, cancels a negation,
   and moves inwards through the connections by De Morgan's laws. Anything
   else stays an application, and conversion compares those by their
   disjunctive normal forms. *)
and interval_connection st id primitive left right arguments =
  tick st;
  (* The unit of the connection and its absorbing element. *)
  let unit = if primitive = Interval_min then Interval_one else Interval_zero in
  let left = force st left in
  match interval_endpoint st left with
  | Some endpoint -> if endpoint = unit then right else left
  | None -> (
      let right = force st right in
      match interval_endpoint st right with
      | Some endpoint -> if endpoint = unit then left else right
      | None -> interval_stuck id arguments [ left; right ])

and interval_negation st id names operand arguments =
  tick st;
  let negate operand = apply_global st id [ operand ] in
  let operand = force st operand in
  match interval_view st operand with
  | Interval_endpoint Interval_zero -> VDef (names.one, [])
  | Interval_endpoint _ -> VDef (names.zero, [])
  | Interval_meet (left, right) ->
      apply_global st names.max [ negate left; negate right ]
  | Interval_join (left, right) ->
      apply_global st names.min [ negate left; negate right ]
  | Interval_complement inner -> inner
  | Interval_atom -> interval_stuck id arguments [ operand ]

(* Universal face quantification drops each disjunct that mentions the
   fresh variable, in either polarity. Distribute through connections to
   avoid constructing the disjunctive normal form. A neutral depending
   on the binder keeps the quantification stuck. *)
and face_forall st id names line arguments =
  match force st line with
  | VLam (_, closure) -> (
      let size = rigid_bound st line in
      let body = instantiate st closure (VRigid (size, [])) in
      match uniform_face st names size body with
      | Some result -> result
      | None -> interval_stuck id arguments [ force st body ])
  | line -> interval_stuck id arguments [ line ]

and uniform_face st names size body =
  let zero = VDef (names.endpoints.zero, []) in
  let rec visit value =
    tick st;
    enter st;
    let value = force st value in
    let result =
      match interval_view st value with
      | Interval_meet (x, y) -> combine names.endpoints.min x y
      | Interval_join (x, y) -> combine names.endpoints.max x y
      | Interval_complement (VRigid (slot, [])) when slot = size -> Some zero
      | _ -> (
          match value with
          | VRigid (slot, []) when slot = size -> Some zero
          | _ -> if rigid_bound st value <= size then Some value else None)
    in
    st.depth <- st.depth - 1;
    result
  and combine op x y =
    match visit x with
    | None -> None
    | Some x -> Option.map (fun y -> apply_global st op [ x; y ]) (visit y)
  in
  visit body

(* On the glue face the equivalence maps the partial type to the base. *)
and glue_image st equiv_fun la lt base family equiv element =
  let at side = apply st side (VDef (erased, [])) in
  apply_global st equiv_fun [ lt; la; at family; base; at equiv; element ]

(* On the total face a universe composition reduces to its final type.
   Both unglueU and the glueU boundary check transport back to the base. *)
and transport_back st names transport level family element =
  transport_side st names transport ~reverse:true level family element

and transport_side st names transport ~reverse level family element =
  let level_line = VLam (explicit "i", { env = [ level ]; body = Var 1 }) in
  let point = if reverse then App (Def names.negation, Var 0) else Var 0 in
  let family_line =
    VLam
      ( explicit "i",
        { env = [ family ]; body = App (App (Var 1, point), Def erased) } )
  in
  apply_global st transport
    [ level_line; family_line; VDef (names.endpoints.zero, []); element ]

(* [primSubOut] of an element of [Sub A φ u] is [u] applied to a proof where
   [φ] is [i1], and [x] for [inS x], as upstream [primSubOut'] reduces. *)
and sub_out st id inclusion face partial element rest arguments =
  tick st;
  let face = force st face in
  match interval_endpoint st face with
  | Some Interval_one ->
      apply_all st (apply st partial (VDef (erased, []))) rest
  | _ -> (
      match force st element with
      | VDef (head, [ EApp inner; _; _; _ ]) when head = inclusion ->
          apply_all st inner rest
      | element -> interval_stuck id arguments [ face; element ])

(* A path applied at an endpoint is that endpoint of its type. A path
   lambda, or a function defined by interval clauses, is applied. Any other
   path is neutral, and the application keeps the endpoints for later. *)
and path_apply st id left right path point rest arguments =
  tick st;
  let point = force st point in
  match interval_endpoint st point with
  | Some Interval_zero -> apply_all st left rest
  | Some _ -> apply_all st right rest
  | None -> (
      let original = path in
      let path = force st path in
      match path_body st path point with
      | This value -> apply_all st value rest
      | Null when path != original -> (
          (* A solved constructor must remain visible to the path split.
             Retaining the old meta here would make the wrapper rigid. *)
          match (path, arguments) with
          | VCon _, level :: family :: _ ->
              interval_stuck id
                (level :: family :: left :: right :: path :: point :: rest)
                [ point; path ]
          | _ -> interval_stuck id arguments [ point; path ])
      | Null -> interval_stuck id arguments [ point; path ])

and path_transport_ready st names =
  st.faces.path_elim >= 0 && st.faces.union >= 0 && st.faces.hcomp >= 0
  &&
  match st.globals.(st.faces.hcomp).definition with
  | Primitive (Kan (Homogeneous_composition, other)) -> names = other
  | _ -> false

and path_transport st head spine =
  match (st.globals.(head).definition, spine) with
  | Primitive (Kan (Transport, names)), [ EApp _; EApp _; EApp family; EApp _ ]
    when path_transport_ready st names -> (
      match force st family with
      | VLam _ as family -> (
          let #(_, line) = open_record_line st family in
          match line with VDef (p, _) -> p = st.faces.path | _ -> false)
      | _ -> false)
  | _ -> false

and path_body st path point =
  match path with
  | VLam (_, closure) -> This (instantiate st closure point)
  | VDef (head, _) when awaits_arguments st head -> This (apply st path point)
  (* Keep Kan operations under the path eliminator until conversion needs
     its value. The eliminator stores both endpoints and the interior
     coordinate. [Unify.path_unfold] applies the operation at that point. *)
  | _ -> Null

and awaits_arguments st id =
  match st.globals.(id).definition with
  | Function { tree = Some _; _ } -> true
  | _ -> false

(* [primPOr i j u v] is [u] where [i] is [i1] or [j] is [i0], and [v] where
   [i] is [i0] or [j] is [i1], as upstream [primPOr] reduces. *)
and partial_union st id left_face right_face left right rest arguments =
  tick st;
  let left_face = force st left_face in
  match interval_endpoint st left_face with
  | Some Interval_one -> apply_all st left rest
  | Some _ -> apply_all st right rest
  | None -> (
      let right_face = force st right_face in
      match interval_endpoint st right_face with
      | Some Interval_one -> apply_all st right rest
      | Some _ -> apply_all st left rest
      | None -> interval_stuck id arguments [ left_face; right_face ])

(* [primTransp {ℓ} A φ a] reduces as upstream [primTransHComp] does, one
   type former at a time; decision 0607 records the rules. It is [a] where
   [φ] is [i1]. Otherwise the line [A] is opened at a fresh interval
   variable, and its type former decides:
   - a universe, a datatype without parameters or indices, a record without
     parameters or fields, and the builtin types with constant transport
     ([Level], [Char], [String], [Word64]) transport to [a];
   - a point constructor of a parameterized datatype transports to itself
     when transport is the identity at every field. A single direct
     parameter field can also move along its own line;
   - a function type, whose domain is the interval or a type known to be
     in a universe, transports an argument [u] backwards along the domain
     and the result forwards along the codomain.
   - Glue on the endpoint faces at extent zero transports through
     the source equivalence, the base line and the inverse target.
   - A composition in Set on the same faces traverses its three edges.
   Every other line keeps the application stuck. *)
and transport st id names level family face base rest arguments =
  tick st;
  let face = force st face in
  let stuck line = interval_stuck id arguments [ face; line ] in
  match interval_endpoint st face with
  | Some Interval_one -> apply_all st base rest
  | _ -> (
      match force st family with
      | family
        when match family with
             | VLam _ -> true
             | VDef (head, _) -> awaits_arguments st head
             | _ -> false -> (
          (* No live rigid variable of [family] is at [size] or above, so a
             variable there is fresh, and quotation at [size + 1] abstracts
             it. *)
          let #(size, line) = open_record_line st family in
          (* A path projection can expose a composition of universes. Demand
             the transported point only when it supplies the type line.
             Ordinary projections keep the path's endpoints for conversion. *)
          let line =
            match line with
            | VDef
                ( elim,
                  [
                    EProj (field, projection);
                    EApp point;
                    EApp (VDef (head, spine) as path);
                    EApp _;
                    EApp _;
                    EApp _;
                    EApp _;
                  ] )
              when elim >= 0 && elim = st.faces.path_elim && head >= 0
                   && st.operand_capture = None
                   && (not (rewriting_active st))
                   && interval_endpoint st face = Some Interval_zero
                   && path_transport st head spine ->
                enter st;
                let projected =
                  project st (apply st path point) field projection
                in
                st.depth <- st.depth - 1;
                projected
            | _ -> line
          in
          match transport_line st names size line with
          | `Base -> apply_all st base rest
          | `Glue (kit, la, lt, a, side, equiv)
            when interval_endpoint st face = Some Interval_zero ->
              enter st;
              let result =
                transport_glue st id names size kit la lt a side equiv base
              in
              st.depth <- st.depth - 1;
              apply_all st result rest
          | `Universe (la, sides, a)
            when interval_endpoint st face = Some Interval_zero ->
              enter st;
              let result =
                transport_universe st id names size la sides a base
              in
              st.depth <- st.depth - 1;
              apply_all st result rest
          | `Glue _ | `Universe _ -> stuck line
          | `Function (binder, domain, codomain) -> (
              match rest with
              | argument :: rest ->
                  apply_all st
                    (transport_function st id names size level
                       binder.transport_levels face base domain codomain
                       argument)
                    rest
              | [] ->
                  (* Upstream keeps the transport of a function unreduced
                     until it is applied, and its type-directed conversion
                     applies it to a fresh variable. agx's conversion is
                     untyped, so the transport is a lambda that applies it. *)
                  VLam
                    ( binder,
                      {
                        env = [ VDef (id, spine_of arguments) ];
                        body = App (Var 1, Var 0);
                      } ))
          | `Data (head, parameters) -> (
              match force st base with
              | VCon (constructor, fields) as base -> (
                  match
                    transport_constructor st id names size face head parameters
                      constructor fields
                  with
                  | `Base -> apply_all st base rest
                  | `Moved value -> apply_all st value rest
                  | `Stuck reason -> stuck reason)
              | other -> stuck other)
          | `Stuck when rest <> [] && path_transport_ready st names -> (
              match (line, rest) with
              | VDef (p, [ EApp y; EApp x; EApp family; EApp _ ]), j :: rest
                when p = st.faces.path ->
                  transport_path st id names size level family x y face base j
                    rest
              | _ -> stuck line)
          | `Stuck -> stuck line)
      | family -> stuck family)

(* Agda's [doPathPKanOp] transports a dependent path by composing
   at the observed point j. Keep the original base on the transport
   face and follow the two endpoint lines on ~ j and j. *)
and transport_path st id names size level family x y face base j rest =
  charge st size;
  let close = abstract_line st size in
  let open Build in
  let b = create () in
  let cap = capture b in
  let x = cap (close x) and y = cap (close y) and family = cap (close family) in
  let j = cap j and phi = cap face and l = cap level and base = cap base in
  let zero = global names.endpoints.zero in
  let neg = global names.negation <@> j in
  let join a c = global names.endpoints.max <@> a <@> c in
  let ty i = family <@> i <@> j in
  let start =
    applied
      (global st.faces.path_elim)
      [ l <@> zero; family <@> zero; x <@> zero; y <@> zero; base; j ]
  in
  let side v = lambda ~irrelevant:true "o" (fun _ -> v) in
  let walls =
    lambda "i" (fun i ->
        let combine a c u v =
          applied (global st.faces.union) [ l <@> i; a; c; side (ty i); u; v ]
        in
        combine phi (join neg j) (side start)
          (combine j neg (side (y <@> i)) (side (x <@> i))))
  in
  let env = environment b in
  let run v = eval st env (v 0) in
  heterogeneous_composition st ~transport:id ~composition:st.faces.hcomp names
    level
    (run (lambda "i" ty))
    (run (join phi (join neg j)))
    (run walls) (run start) rest

(* Upstream's [compData] transports a point constructor field by field.
   Instantiate only its parameters at the fresh point. Each field whose
   transport is the identity stays arbitrary when checking later domains. *)
and transport_constructor st id names size face head parameters constructor
    fields =
  let info = constructor_info st constructor in
  let entry = global st constructor in
  let move domain field =
    (* Read the parameter index before substitution, then recover its
       universe from the telescope. The result may live in a larger one. *)
    let rec parameter n = function
      | Pi (_, _, body) when n > 0 ->
          tick st;
          parameter (n - 1) body
      | Pi (_, Var index, _) when n = 0 && index < info.parameters ->
          follow
            (info.parameters - index - 1)
            entry.type_value (arguments_of parameters)
      | _ -> `Stuck domain
    and follow n type_ args =
      tick st;
      match (force st type_, args) with
      | VPi (_, sort, _), arg :: _ when n = 0 -> (
          match force st sort with
          | VSort (VUniverse level) ->
              enter st;
              let moved = transport_field st id size face level arg field in
              st.depth <- st.depth - 1;
              `Moved (VCon (constructor, [ moved ]))
          | _ -> `Stuck domain)
      | VPi (_, _, body), arg :: rest ->
          follow (n - 1) (instantiate st body arg) rest
      | _ -> `Stuck domain
    in
    parameter info.parameters entry.type_
  in
  let rec check level type_ remaining =
    tick st;
    match force st type_ with
    | VPi (binder, domain, codomain) when remaining > 0 -> (
        let domain = force st domain in
        match transport_line st names level domain with
        | `Base ->
            check (level + 1)
              (instantiate st codomain (VRigid (level, [])))
              (remaining - 1)
        | _ -> (
            match (domain, fields) with
            | (VFlex _ | VBlocked _), _ -> `Stuck domain
            | _, [ field ] when not (binder.erased || binder.irrelevant) -> (
                match
                  force st (instantiate st codomain (VRigid (level, [])))
                with
                | VDef (target, _) when target = head -> move domain field
                | _ -> `Stuck domain)
            | _ -> `Stuck domain))
    | VDef (target, _) when target = head && remaining = 0 -> `Base
    | other -> `Stuck other
  in
  (* At a fixed family parameter, a natural first field transports
     constantly. Open the next domain at the actual number and move
     the payload at the universe recorded on that arrow. Its context
     may be larger than the line's, so close over the values directly. *)
  let indexed_payload type_ =
    let rec fixed = function
      | [] -> true
      | EApp (VRigid (i, [])) :: rest when i >= 0 && i < size ->
          tick st;
          fixed rest
      | EApp (VLevel (_, [])) :: rest ->
          tick st;
          fixed rest
      | _ -> false
    in
    match (fields, force st type_) with
    | [ payload; index ], VPi (first, input, body)
      when st.nat_suc >= 0
           && (not (first.irrelevant || first.erased))
           && st.operand_capture = None
           && (not (rewriting_active st))
           && fixed parameters -> (
        match force st input with
        | VDef (nat, []) when nat = (constructor_info st st.nat_suc).datatype
          -> (
            match force st (instantiate st body index) with
            | VPi (binder, (VRigid (_, [ EApp _; EProj _ ]) as domain), result)
              when not (binder.erased || binder.irrelevant) -> (
                let move level =
                  let constant v =
                    VLam (explicit "i", { env = [ v ]; body = Var 1 })
                  in
                  enter st;
                  let value =
                    apply_global st id
                      [ constant level; constant domain; face; payload ]
                  in
                  st.depth <- st.depth - 1;
                  Some (VCon (constructor, [ value; index ]))
                in
                match binder.transport_levels with
                | Closed_levels (d, _) -> move (VLevel (d, []))
                | Open_levels (d, _) -> move (eval st result.env d)
                | Unknown_levels -> None)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec open_parameters type_ = function
    | [] -> (
        match indexed_payload type_ with
        | Some value -> `Moved value
        | None -> check (size + 1) type_ info.fields)
    | argument :: rest -> (
        tick st;
        match force st type_ with
        | VPi (_, _, body) ->
            open_parameters (instantiate st body argument) rest
        | other -> `Stuck other)
  in
  if
    info.datatype = head
    && info.parameters = List.length parameters
    && info.fields = List.length fields
    && not (global st constructor).sealed
  then open_parameters entry.type_value (arguments_of parameters)
  else `Stuck (VDef (head, parameters))

and transport_field st id size face level arg field =
  charge st size;
  let outer = List.init size (fun i -> VRigid (size - 1 - i, [])) in
  let line value =
    VLam
      (Term.explicit "i", { env = outer; body = quote_line st (size + 1) value })
  in
  apply_global st id [ line level; line arg; face; field ]

(* Abstract the fresh point of a line once for all its components. *)
and abstract_line st size =
  let env = List.init size (fun index -> VRigid (size - 1 - index, [])) in
  fun value -> VLam (explicit "i", { env; body = quote st (size + 1) value })

(* In Agda's [doHCompUKanOp], the endpoint-only system has empty
   uniform extent. At zero transport extent, unglueU transports back
   down the left edge, gcomp follows the base and transpProof at zero
   transports forward up the right edge. *)
and transport_universe st id names size la sides a base =
  let line = abstract_line st size in
  let zero = VDef (names.endpoints.zero, []) in
  let one = VDef (names.endpoints.one, []) in
  let levels = line la and system = line sides in
  let source =
    transport_back st names id (apply st levels zero) (apply st system zero)
      base
  in
  let target = apply_global st id [ levels; line a; zero; source ] in
  transport_side st names id ~reverse:false (apply st levels one)
    (apply st system one) target

(* On the two endpoint faces the uniform part of the system is empty.
   At extent zero, Agda's gcomp is ordinary transport and equivProof
   selects the centre of the fibre of the final equivalence. *)
and transport_glue st id names size kit la lt a side equiv base =
  let line = abstract_line st size in
  let zero = VDef (names.endpoints.zero, []) in
  let one = VDef (names.endpoints.one, []) in
  let levels = line la and types = line a and equivalences = line equiv in
  let image =
    glue_image st kit.equiv_fun (apply st levels zero)
      (apply st (line lt) zero)
      (apply st types zero)
      (apply st (line side) zero)
      (apply st equivalences zero)
      base
  in
  let transported = apply_global st id [ levels; types; zero; image ] in
  let final = apply st (apply st equivalences one) (VDef (erased, [])) in
  let proof = project st (project st final 1 kit.snd) 0 kit.proof in
  let centre = project st (apply st proof transported) 0 kit.fst in
  project st centre 0 kit.fst

(* [primHComp {ℓ} {A} {φ} u a] reduces as upstream [primTransHComp] does.
   It is [u i1 1=1] where [φ] is [i1]. At a function type whose domain is
   the interval or a type known to be in a universe, applied to [x], it is
   [hcomp {B x} {φ} (λ i o → u i o x) (a x)]. Path and natural number
   compositions have separate rules below. *)
and composition st id names level type_ face sides base rest arguments =
  tick st;
  let face = force st face in
  match interval_endpoint st face with
  | Some Interval_one ->
      apply_all st
        (apply st
           (apply st sides (VDef (names.endpoints.one, [])))
           (VDef (erased, [])))
        rest
  | _ -> (
      let type_ = force st type_ in
      let stuck () = interval_stuck id arguments [ face; type_ ] in
      match type_ with
      | VPi (binder, domain, codomain) -> (
          let fibrant =
            match force st domain with
            | VDef (head, []) when head = names.interval -> true
            | domain ->
                binder.transport_levels <> Unknown_levels
                || type_in_universe st (rigid_bound st type_) domain
          in
          if not fibrant then stuck ()
          else
            match rest with
            | argument :: rest ->
                let level =
                  match binder.transport_levels with
                  | Unknown_levels -> level
                  | Closed_levels (_, c) -> VLevel (c, [])
                  | Open_levels (_, c) -> eval st codomain.env c
                in
                (* [λ i o → u i o x], with [u] and [x] in its environment. *)
                let sides =
                  VLam
                    ( Term.explicit "i",
                      {
                        env = [ argument; sides ];
                        body =
                          Lam
                            ( { (Term.explicit "o") with irrelevant = true },
                              App (App (App (Var 3, Var 1), Var 0), Var 2) );
                      } )
                in
                apply_all st
                  (apply_global st id
                     [
                       level;
                       instantiate st codomain argument;
                       face;
                       sides;
                       apply st base argument;
                     ])
                  rest
            | [] ->
                (* As for [transp], the composition of functions is the lambda
                   that applies it. *)
                VLam
                  ( binder,
                    {
                      env = [ VDef (id, spine_of arguments) ];
                      body = App (Var 1, Var 0);
                    } ))
      | VDef (p, [ EApp y; EApp x; EApp family; EApp l ])
        when p = st.faces.path && st.faces.path_elim >= 0 && st.faces.union >= 0
        -> (
          match rest with
          | [] -> stuck ()
          | point :: rest ->
              (* Agda's doPathPKanOp fixes the two endpoints in the
                 new direction. At an interior point the original wall
                 and base must both use path application. *)
              let open Build in
              let b = create () in
              let cap = capture b in
              let l = cap l
              and family = cap family
              and x = cap x
              and y = cap y
              and j = cap point
              and phi = cap face in
              let at path =
                applied (global st.faces.path_elim) [ l; family; x; y; path; j ]
              in
              let side t = lambda ~irrelevant:true "o" (fun _ -> t) in
              let neg = global names.negation <@> j in
              let join a c = global names.endpoints.max <@> a <@> c in
              let dimension = join neg j in
              let combine a c u v =
                applied (global st.faces.union)
                  [ l; a; c; side (family <@> j); u; v ]
              in
              let walls = cap sides in
              let system =
                lambda "i" (fun i ->
                    combine phi dimension
                      (side (at (walls <@> i <@> global erased)))
                      (combine j neg (side y) (side x)))
              in
              let body =
                applied (global id)
                  [ l; family <@> j; join phi dimension; system; at (cap base) ]
                  0
              in
              apply_all st (eval st (environment b) body) rest)
      | VDef (head, [])
        when st.nat_suc >= 0 && st.faces.union >= 0 && rest = []
             && head = (constructor_info st st.nat_suc).datatype
             && (not (global st head).sealed)
             && st.operand_capture = None
             && not (rewriting_active st) ->
          enter st;
          let value =
            compose_successors st id level type_ face sides (force st base)
              arguments
          in
          st.depth <- st.depth - 1;
          value
      | _ -> stuck ())

(* A two-sided composition of successors at Nat has a common constructor
   only when the base and both walls expose suc at a generic coordinate.
   Keep both branches of the partial union and the original extent. *)
and compose_successors st id level type_ face sides base arguments =
  let stuck () = interval_stuck id arguments [ face; type_; base ] in
  let positive v = match force st v with VRigid (i, []) -> i | _ -> -1 in
  let negative v =
    match interval_view st (force st v) with
    | Interval_complement i -> positive i
    | _ -> -1
  in
  let endpoints x y =
    let i = positive x in
    if i >= 0 && negative y = i then i
    else
      let j = positive y in
      if j >= 0 && negative x = j then j else -1
  in
  match (interval_view st face, base) with
  | Interval_join (x, y), VCon (c, [ pred ]) when c = st.nat_suc -> (
      let index = endpoints x y in
      if index < 0 then stuck ()
      else
        (* Open the wall above every live capture and the extent. The
           proof binder sits one level above the wall's coordinate. *)
        let size = max (index + 1) (transport_bound st sides) in
        let wall = force st (apply st sides (VRigid (size, []))) in
        match wall with
        | VDef
            ( u,
              EApp rhs
              :: EApp lhs
              :: ([ EApp _; EApp b; EApp a; EApp _ ] as prefix) )
          when u = st.faces.union && endpoints a b = index -> (
            let decrease v =
              match force st (apply st v (VRigid (size + 1, []))) with
              | VCon (s, [ n ]) when s = st.nat_suc ->
                  Some
                    (Lam
                       ( { (explicit "o") with irrelevant = true },
                         quote_line st (size + 2) n ))
              | _ -> None
            in
            match (decrease lhs, decrease rhs) with
            | Some l, Some r ->
                let head = quote_line st (size + 1) (VDef (u, prefix)) in
                let body = App (App (head, l), r) in
                charge st size;
                let env = List.init size (fun i -> VRigid (size - i - 1, [])) in
                let walls = VLam (explicit "j", { env; body }) in
                VCon
                  (c, [ apply_global st id [ level; type_; face; walls; pred ] ])
            | _ -> stuck ())
        | _ -> stuck ())
  | _ -> stuck ()

(* [primComp {ℓ} A {φ} u a] is [u i1 1=1] where [φ] is [i1]. Otherwise it is
   upstream's [mkComp]:
     hcomp {ℓ i1} {A i1} {φ} (λ i o → forward i (u i o)) (forward i0 a)
     where forward r x = transp {λ i → ℓ (i ∨ r)} (λ i → A (i ∨ r)) r x.
   Decision 0621 records the rule. *)
and heterogeneous_composition st ~transport ~composition names level family face
    sides base rest =
  tick st;
  let face = force st face in
  let one = names.endpoints.one in
  match interval_endpoint st face with
  | Some Interval_one ->
      apply_all st
        (apply st (apply st sides (VDef (one, []))) (VDef (erased, [])))
        rest
  | _ ->
      let open Build in
      let builder = create () in
      let level = capture builder level
      and family = capture builder family
      and face = capture builder face
      and sides = capture builder sides
      and base = capture builder base in
      let max left right =
        applied (global names.endpoints.max) [ left; right ]
      in
      let forward r x =
        applied (global transport)
          [
            lambda "i" (fun i -> level <@> max i r);
            lambda "i" (fun i -> family <@> max i r);
            r;
            x;
          ]
      in
      let term =
        applied (global composition)
          [
            level <@> global one;
            family <@> global one;
            face;
            lambda "i" (fun i ->
                lambda ~irrelevant:true "o" (fun o ->
                    forward i (sides <@> i <@> o)));
            forward (global names.endpoints.zero) base;
          ]
      in
      apply_all st (eval st (environment builder) (term 0)) rest

and endpoint_faces st size face =
  let positive v =
    match force st v with VRigid (i, []) -> i = size | _ -> false
  in
  let negative v =
    match interval_view st (force st v) with
    | Interval_complement i -> positive i
    | _ -> false
  in
  match interval_view st (force st face) with
  | Interval_join (x, y) ->
      (positive x && negative y) || (negative x && positive y)
  | _ -> false

(* What [transp] does on a line whose value at the fresh variable [size] is
   [line]. *)
and transport_line st names size line =
  match line with
  | VSort (VUniverse _) -> `Base
  | VDef (head, (EApp _ :: _ as parameters))
    when match (global st head).definition with
         | Datatype data ->
             data.defined && (not data.record) && data.indices = 0
             && List.compare_length_with parameters data.parameters = 0
             && List.for_all (function EApp _ -> true | _ -> false) parameters
             && type_in_universe st (size + 1) line
         | _ -> false ->
      `Data (head, parameters)
  | VDef (head, [ EApp a; EApp sides; EApp face; EApp type_; _ ])
    when st.transp_proof
         && (match (global st head).definition with
            | Primitive (Kan (Homogeneous_composition, system)) ->
                system = names
            | _ -> false)
         && endpoint_faces st size face -> (
      match force st type_ with
      | VSort (VUniverse la) -> (
          (* Opening a dependent function on all three edges substitutes a
             fresh transport filler into the codomain each time. Nested
             compositions can expand that work exponentially. Keep the
             original neutral transport until we can share those fillers. *)
          match force st a with
          | VPi (_, _, codomain) when free_in 0 codomain.body -> `Stuck
          | _ -> `Universe (la, sides, a))
      | _ -> `Stuck)
  | VDef (head, [ EApp equiv; EApp side; EApp face; EApp a; EApp lt; EApp la ])
    -> (
      match st.globals.(head).definition with
      | Primitive (Kan (Glue_type kit, _)) when endpoint_faces st size face ->
          `Glue (kit, la, lt, a, side, equiv)
      | _ -> `Stuck)
  | VDef (head, []) when not st.globals.(head).sealed -> (
      match st.globals.(head).definition with
      | Datatype { parameters = 0; indices = 0; record = false; _ } -> `Base
      | Datatype { parameters = 0; record = true; projections = [||]; _ } ->
          `Base
      | Primitive (Text_type _ | Word_type) -> `Base
      | Primitive Level_type when not st.level_universe -> `Base
      | _ -> `Stuck)
  | VPi (binder, domain, codomain) -> (
      let domain = force st domain in
      match domain with
      | VDef (head, []) when head = names.interval ->
          `Function (binder, `Interval, codomain)
      | _
        when binder.transport_levels <> Unknown_levels
             || type_in_universe st (size + 1) domain ->
          `Function (binder, `Fibrant domain, codomain)
      | _ -> `Stuck)
  | _ -> `Stuck

(* Whether the type [value] is known to live in [Set ℓ] for some [ℓ].
   Upstream transports a function's argument only along such a domain or
   along the interval. Without checked levels a variable or a stuck
   application counts as unknown. [level] is a fresh level for the codomain of a
   function type. *)
and type_in_universe st level value =
  tick st;
  match force st value with
  | VSort (VUniverse _) -> true
  | VDef (head, spine) when not st.globals.(head).sealed -> (
      match st.globals.(head).definition with
      | Primitive (Kan (Glue_type _, _)) -> (
          (* A saturated Glue type lives in the universe of its side. *)
          match spine with
          | [ EApp _; EApp _; EApp _; EApp _; EApp _; EApp _ ] -> true
          | _ -> false)
      | Datatype _ | Axiom | Primitive (Text_type _ | Word_type | Level_type) ->
          let rec target type_ = function
            | [] -> (
                match force st type_ with
                | VSort (VUniverse _) ->
                    not
                      (st.level_universe
                      && st.globals.(head).definition = Primitive Level_type)
                | _ -> false)
            | argument :: rest -> (
                match force st type_ with
                | VPi (_, _, closure) ->
                    target (instantiate st closure argument) rest
                | _ -> false)
          in
          target st.globals.(head).type_value (arguments_of spine)
      | Primitive Path_apply -> (
          (* [p r] for [p : PathP A x y] is in [A r]. *)
          match spine with
          | [ EApp point; EApp _; EApp _; EApp _; EApp line; EApp _ ] -> (
              match force st (apply st line point) with
              | VSort (VUniverse _) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | VPi (_, domain, closure) -> (
      let codomain = instantiate st closure (VRigid (level, [])) in
      type_in_universe st (level + 1) codomain
      &&
      match force st domain with
      | VDef (head, []) -> (
          match st.globals.(head).definition with
          | Primitive Interval_type -> true
          | _ -> type_in_universe st (level + 1) domain)
      | domain -> type_in_universe st (level + 1) domain)
  | _ -> false

(* Upstream's [doPiKanOp] for [transp], with [i] the fresh variable [size]
   and [A] and [B] the domain and codomain of the line there:
     transp (λ i → (x : A i) → B i x) φ f u
       = transp (λ i → B i (v i)) φ (f (v i0))
     where v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u.
   Along the interval, [v i] is [u]. Abstract the two checked Set levels
   over the same fresh point. Keep the whole level for structural fallback. *)
and transport_function st id names size level levels face base domain codomain
    argument =
  let outer = List.init size (fun index -> VRigid (size - 1 - index, [])) in
  let { zero; max; _ } = names.endpoints in
  let binder = Term.explicit in
  let domain_level, codomain_level =
    match levels with
    | Unknown_levels -> (level, level)
    | Open_levels (d, c) ->
        let line term =
          let value = eval st codomain.env term in
          VLam (binder "i", { env = outer; body = quote st (size + 1) value })
        in
        (line d, line c)
    | Closed_levels (d, c) ->
        let constant n =
          VLam (binder "i", { env = [ VLevel (n, []) ]; body = Var 1 })
        in
        (constant d, constant c)
  in
  let applied fn arguments =
    List.fold_left (fun fn argument -> App (fn, argument)) fn arguments
  in
  (* Closures below see the [size] outer variables and then the extra
     values listed after them, so under [depth] binders extra [k] is
     [Var (depth + size + k)]. *)
  let extra depth k = Var (depth + size + k) in
  let filler =
    match domain with
    | `Interval -> None
    | `Fibrant domain ->
        let line =
          VLam
            (binder "i", { env = outer; body = quote_line st (size + 1) domain })
        in
        (* [i ∨ ~ j] under [λ i] and [λ j]. *)
        let point =
          App (App (Def max, Var 1), App (Def names.negation, Var 0))
        in
        let along k = Lam (binder "j", App (extra 2 k, point)) in
        Some
          (VLam
             ( binder "i",
               {
                 env = outer @ [ line; face; argument; domain_level ];
                 body =
                   applied (Def id)
                     [
                       along 3;
                       along 0;
                       App (App (Def max, extra 1 1), Var 0);
                       extra 1 2;
                     ];
               } ))
  in
  (* Domain and codomain can contain many copies of the same graph.
     Share completed reads as for field lines. The codomain is under
     the interval point and the function argument. *)
  let codomain =
    Lam
      ( binder "x",
        quote_line st (size + 2)
          (instantiate st codomain (VRigid (size + 1, []))) )
  in
  let line, start =
    match filler with
    | None ->
        ( VLam
            ( binder "i",
              { env = outer @ [ argument ]; body = App (codomain, extra 1 0) }
            ),
          argument )
    | Some filler ->
        ( VLam
            ( binder "i",
              {
                env = outer @ [ filler ];
                body = App (codomain, App (extra 1 0, Var 0));
              } ),
          apply st filler (VDef (zero, [])) )
  in
  apply_global st id [ codomain_level; line; face; apply st base start ]

(* One more than the largest level of a rigid variable in [value], or 0. *)
and rigid_bound st value = variable_bound st false value

(* Only the line being opened can refer to the fresh point. Keep the
   full traversal for uniform face tests, which inspect existing levels. *)
and transport_bound st family =
  let live = st.operand_capture = None && not (rewriting_active st) in
  variable_bound st live family

and variable_bound st live value =
  (* A traversal can skip a subtree once it has contributed to the
     running maximum. To share across traversals, store its own bound
     computed from zero, never the maximum of preceding siblings. *)
  let remaining = ref 256 and seen = ref [||] and levels = ref [||] in
  let cache = st.scope in
  (if live && cache.opening_at = st.solved then
     match cache.bounds with
     | Some (keys, bounds) ->
         remaining := 0;
         seen := keys;
         levels := bounds
     | None -> ());
  let start () =
    if live && cache.opening_at = st.solved then (
      let keys, bounds =
        match cache.bounds with
        | Some pair -> pair
        | None ->
            let pair = (Array.make 256 (VLit (Nat 0)), Array.make 256 0) in
            cache.bounds <- Some pair;
            pair
      in
      seen := keys;
      levels := bounds)
    else seen := Array.make 256 (VLit (Nat 0))
  in
  let rec go bound value =
    tick st;
    enter st;
    let bound =
      if !remaining > 0 then (
        decr remaining;
        visit bound value)
      else (
        if Array.length !seen = 0 then start ();
        let index = Hashtbl.hash value land 255 in
        if Array.length !levels <> 0 then (
          if !seen.(index) == value then Int.max bound !levels.(index)
          else
            let result = visit 0 value in
            !seen.(index) <- value;
            !levels.(index) <- result;
            Int.max bound result)
        else if !seen.(index) == value then bound
        else
          let result = visit bound value in
          !seen.(index) <- value;
          result)
    in
    st.depth <- st.depth - 1;
    bound
  and visit bound value =
    (* The original transport and its eliminations bound every free
       variable in the projected function. Keep the body suspended. *)
    let value =
      match value with VField_transport _ -> value | _ -> force st value
    in
    match value with
    | VCall _ -> assert false
    | VField_transport (_, spine) -> spine_bound bound spine
    | VRigid (level, spine) -> spine_bound (Int.max bound (level + 1)) spine
    | VFlex (_, spine) | VDef (_, spine) | VBlocked (_, spine, _) ->
        spine_bound bound spine
    | VCon (_, fields) -> List.fold_left go bound fields
    | VLam (binder, closure) -> captured bound binder closure
    | VPi (binder, domain, closure) -> captured (go bound domain) binder closure
    | VSort (VUniverse level | VProposition level | VStrict level) ->
        go bound level
    | VSort
        ( VOmega _ | VStrict_omega _ | VProposition_omega _ | VInterval_universe
        | VLevel_universe | VSize_universe )
    | VLit _ ->
        bound
    | VLevel (_, atoms) ->
        List.fold_left (fun bound (atom, _) -> go bound atom) bound atoms
  and captured bound binder closure =
    if
      live && binder.tactic = None
      && match binder.transport_levels with Open_levels _ -> false | _ -> true
    then slots bound (closure_slots closure.body) closure.env
    else List.fold_left go bound closure.env
  and slots bound mask env =
    match (mask, env) with
    | 0, _ | _, [] -> bound
    | -1, _ -> List.fold_left go bound env
    | _, head :: tail ->
        let bound = if mask land 1 = 0 then bound else go bound head in
        slots bound (mask lsr 1) tail
  and spine_bound bound spine =
    List.fold_left
      (fun bound -> function EApp value -> go bound value | EProj _ -> bound)
      bound spine
  in
  go 0 value

(* A stuck interval operation waits for the first operand that waits for a
   metavariable, so it runs again once that is solved. *)
and interval_stuck id arguments operands =
  let rec waiting = function
    | [] -> VDef (id, spine_of arguments)
    | (VFlex (meta, _) | VBlocked (_, _, meta)) :: _ when meta <> rigid ->
        VBlocked (id, spine_of arguments, meta)
    | _ :: rest -> waiting rest
  in
  waiting operands

and interval_endpoint st value =
  match value with
  | VDef (id, []) -> (
      match st.globals.(id).definition with
      | Primitive ((Interval_zero | Interval_one) as endpoint) -> Some endpoint
      | _ -> None)
  | _ -> None

(* The outermost operation of an interval value that is already forced. *)
and interval_view st value =
  match value with
  | VDef (id, spine) | VBlocked (id, spine, _) -> (
      match (st.globals.(id).definition, spine) with
      | Primitive ((Interval_zero | Interval_one) as endpoint), [] ->
          Interval_endpoint endpoint
      | Primitive Interval_min, [ EApp right; EApp left ] ->
          Interval_meet (left, right)
      | Primitive Interval_max, [ EApp right; EApp left ] ->
          Interval_join (left, right)
      | Primitive (Interval_negation _), [ EApp operand ] ->
          Interval_complement operand
      | _ -> Interval_atom)
  | _ -> Interval_atom

and blocked_primitive id arguments = function
  | VFlex (meta, _) | VBlocked (_, _, meta) ->
      VBlocked (id, spine_of arguments, meta)
  | _ -> VBlocked (id, spine_of arguments, rigid)

and string_from_list st { nil; cons } value =
  (* A known neutral tail prevents conversion even if every unknown
     character is solved. Expose that rigidity to comparison, retaining
     the first character blocker when this list could still reduce.
     Only inspect the available spine, without forcing more elements. *)
  let rec blocker head = function
    | VRigid _ as tail -> tail
    | VBlocked (_, _, reason) as tail when reason = rigid -> tail
    | VCon (constructor, [ tail; _ ]) when constructor = cons ->
        tick st;
        blocker head tail
    | _ -> head
  in
  let rec write output value =
    tick st;
    match force st value with
    | VCon (constructor, []) when constructor = nil ->
        Ok (Buffer.contents output)
    | VCon (constructor, [ tail; head ]) when constructor = cons -> (
        match force st head with
        | VLit (Character scalar) ->
            charge st 4;
            if Buffer.length output > Sys.max_string_length - 4 then
              raise (Resource_exhausted Literal);
            Buffer.add_utf_8_uchar output (Uchar.of_int scalar);
            write output tail
        | (VFlex (meta, _) | VBlocked (_, _, meta)) as head when meta >= 0 ->
            Error (blocker head tail)
        | stuck -> Error stuck)
    | stuck -> Error stuck
  in
  match value with
  | VCon (constructor, []) when constructor = nil -> Ok ""
  | VCon (constructor, [ _; _ ]) when constructor = cons ->
      write (Buffer.create 64) value
  | stuck -> Error stuck

and builtin_nat st id builtin arguments =
  let boolean value =
    if st.bool_true < 0 || st.bool_false < 0 then Null
    else This (VCon ((if value then st.bool_true else st.bool_false), []))
  in
  match (builtin, arguments) with
  | (Nat_plus | Nat_minus | Nat_times | Nat_equal | Nat_less), [ left; right ]
    -> (
      match (force st left, force st right) with
      | ( VLit ((Nat _ | Wide_nat _) as left),
          VLit ((Nat _ | Wide_nat _) as right) ) -> (
          match builtin with
          | Nat_plus -> This (VLit (natural_add left right))
          | Nat_minus -> This (VLit (natural_sub left right))
          | Nat_times -> This (VLit (natural_mul left right))
          | Nat_equal -> boolean (equal_literals left right)
          | Nat_less -> boolean (compare_literals left right < 0)
          | Nat_div_helper | Nat_mod_helper -> Null)
      (* Keep small numerals in their usual constructor form. Beyond the
         eager prefix, retain a saturated call until a consumer needs the
         next constructor. Rigid tails cannot later become literals. *)
      | VLit ((Nat _ | Wide_nat _) as count), (VRigid _ as tail)
        when builtin = Nat_plus
             && compare_literals count (Nat 64) > 0
             && left_addition st id ->
          This (offset id count tail)
      | _ -> Null)
  | (Nat_div_helper | Nat_mod_helper), [ k; m; n; j ] -> (
      match (force st k, force st m, force st n, force st j) with
      | ( VLit ((Nat _ | Wide_nat _) as k),
          VLit ((Nat _ | Wide_nat _) as m),
          VLit ((Nat _ | Wide_nat _) as n),
          VLit ((Nat _ | Wide_nat _) as j) ) ->
          let result =
            if compare_literals n j > 0 then
              let remaining = natural_pred (natural_sub n j) in
              let quotient, remainder = natural_div_mod remaining m in
              if builtin = Nat_div_helper then
                natural_add k (natural_add quotient (Nat 1))
              else remainder
            else if builtin = Nat_div_helper then k
            else natural_add k n
          in
          This (VLit result)
      | _ -> Null)
  | _ -> Null

(* When a with-function only observes a constructor, computing each
   discarded field can normalize a proof proportional to a large literal.
   Trace checked binary calls to a point, then read the selected branch.
   No partial constructor or placeholder field escapes this traversal. *)
and observe_binary_call st observer producer x y =
  let open Constructor_tag in
  (* The third argument is the result of the with-expression. Prefix
     bindings can reconstruct patterns but cannot select a branch. *)
  let observe fn =
    let rec skip n = function
      | Bound ((Var _ | App (Con _, Var _)), t) when n > 0 ->
          tick st;
          skip (n - 1) t
      | Split { slot = 2; data; branches; _ } ->
          ignore (ordinary st data);
          (data, branches)
      | _ -> raise Unknown
    in
    match root st fn with
    | Bind (Bind (Bind t)) -> skip 16 t
    | _ -> raise Unknown
  in
  let rec walk depth result env size args t =
    if depth = 0 then raise Unknown;
    tick st;
    let next = walk (depth - 1) result in
    match (t, args) with
    | Bind t, a :: rest -> next (a :: env) (size + 1) rest t
    | Bound (Var i, t), _ -> next (lookup env i :: env) (size + 1) args t
    | Split { slot; data; branches; _ }, _ -> (
        match force st (lookup env (size - 1 - slot)) with
        | VCon (c, fields)
          when (constructor_info st c).datatype = data
               && (not (global st data).sealed)
               && not (global st c).sealed -> (
            match Iarray.get branches (constructor_info st c).ordinal with
            | Some (n, t)
              when n = (constructor_info st c).fields
                   && n <= 8
                   && List.compare_length_with fields n = 0 ->
                next (fields @ env) (size + n) args t
            | _ -> raise Unknown)
        | _ -> raise Unknown)
    | Body (App (Con c, _)), []
      when (constructor_info st c).datatype = result
           && (constructor_info st c).fields = 1
           && not (global st c).sealed ->
        c
    (* A nested observer can change the tag while wrapping the proof. *)
    | ( Body
          (App
            (App (App (Def map, Var _), Var _), App (App (Def fn, Var a), Var b))),
        [] ) ->
        let data, branches = observe map in
        let c =
          walk (depth - 1) data [] 0 [ lookup env a; lookup env b ] (root st fn)
        in
        select ~through_apply:true st data branches c 0 result
    (* Preserve the evaluation order of two explicit decisions. Both
       are real values. A blocked decision leaves normal reduction in charge. *)
    | ( Body
          (App
            ( App
                ( App (App (Def fn, Var a), Var b),
                  (App (App (Def _, Var _), Var _) as l) ),
              (App (App (Def _, Var _), Var _) as r) )),
        [] ) ->
        let right = eval st env r in
        let left = eval st env l in
        next [] 0 [ lookup env a; lookup env b; left; right ] (root st fn)
    | _ -> raise Unknown
  in
  try
    let data, branches = observe observer in
    match target st 3 (global st observer).type_ with
    | Def d ->
        let output = ordinary st d in
        require (output.parameters = 0 && output.indices = 0);
        let c = walk 48 data [] 0 [ x; y ] (root st producer) in
        let result = select st data branches c 0 d in
        require ((constructor_info st result).fields = 0);
        This (eval st [] (Con result))
    | _ -> Null
  with Unknown -> Null

and case_body st body env arguments =
  tick st;
  match (body, arguments) with
  | ( App
        ( App (App (Def observer, Var 1), Var 0),
          App (App (Def producer, Var 1), Var 0) ),
      [] )
    when st.operand_capture = None && st.call_inference = Unique
         && not (rewriting_active st) -> (
      match
        observe_binary_call st observer producer (lookup env 1) (lookup env 0)
      with
      | This v -> v
      | Null -> eval st env body)
  | App (prefix, _), record :: rest
    when st.operand_capture = None && not (rewriting_active st) -> (
      match pending_field st 1 prefix with
      | Field_call plan ->
          (* The partial call and its immediate resumption enter at the same
             depth. Only the resumed body ticks. Release its depth before
             applying any arguments of the projected function. *)
          field_parameters st env body;
          enter st;
          tick st;
          let value = project st record plan.field plan.projection in
          st.depth <- st.depth - 1;
          apply_all st value rest
      | _ -> apply_all st (eval st env body) arguments)
  | _ -> apply_all st (eval st env body) arguments

(* Preserve the right-to-left order, failures and cost of the parameter
   terms. The verified field body reads only the missing record. *)
and field_parameters st env = function
  | App (fn, arg) ->
      ignore (eval st env arg);
      field_parameters st env fn
  | _ -> ()

and has_path_branch st constructors branches i =
  if i = Array.length constructors then false
  else (
    tick st;
    match Iarray.get branches i with
    | Some (count, _) when count > (constructor_info st constructors.(i)).fields
      ->
        true
    | _ -> has_path_branch st constructors branches (i + 1))

(* Agda generates a composition clause when splitting on a higher
   inductive datatype. A path branch binds interval coordinates in
   addition to the constructor fields. For a constant motive, map the
   function over the sides and base, keeping any trailing argument fixed. *)
and split_composition st fn data comp face sides base rest slot env projection =
  let root = global st fn in
  match
    ((global st comp).definition, (global st data).definition, root.definition)
  with
  | ( Primitive (Kan (Homogeneous_composition, _)),
      Datatype { indices = 0; record = false; defined = true; constructors; _ },
      Function { tree = Some tree; _ } )
    when (not root.sealed)
         && (not (global st data).sealed)
         && (not (rewriting_active st))
         && (slot = 0 || rest = []) -> (
      (* A recursor can take its result type and its point and line
         cases before it splits. Only follow ordinary binders to the
         first split. Their values stay fixed over the composition. *)
      let prefix = if slot = 0 then [] else List.rev (List.tl env) in
      let rec locate tree type_ args =
        tick st;
        match (tree, force st type_, args) with
        | Bind next, VPi (_, _, codomain), arg :: more ->
            locate next (instantiate st codomain arg) more
        | ( Bind
              (Split
                {
                  slot = split;
                  data = owner;
                  branches;
                  index_refinements = None;
                }),
            VPi (_, VDef (input, _), codomain),
            [] )
          when split = slot && owner = data && input = data
               && (not (free_in 0 codomain.body))
               && has_path_branch st constructors branches 0 ->
            This codomain
        | _ -> Null
      in
      match locate tree root.type_value prefix with
      | Null -> Null
      | This codomain -> (
          let map level target =
            let open Build in
            let builder = create () in
            let call =
              applied (global fn) (List.map (capture builder) prefix)
            in
            let u = capture builder sides in
            let args = List.map (capture builder) rest in
            let term =
              lambda "i"
                (fun i ->
                  lambda ~irrelevant:true "o" (fun o ->
                      let image = applied call ((u <@> i <@> o) :: args) in
                      match projection with
                      | None -> image
                      | Some (field, id) ->
                          fun depth -> Proj (image depth, field, id)))
                0
            in
            let mapped = eval st (environment builder) term in
            let start = apply_global st fn (prefix @ (base :: rest)) in
            let start =
              match projection with
              | None -> start
              | Some (field, id) -> project st start field id
            in
            This
              (VDef
                 ( comp,
                   [
                     EApp start; EApp mapped; EApp face; EApp target; EApp level;
                   ] ))
          in
          let result = force st (instantiate st codomain base) in
          let closed = function
            | VDef (id, []) as target -> (
                match
                  ((global st id).definition, (global st id).type_value)
                with
                | ( Datatype
                      {
                        record = false;
                        indices = 0;
                        parameters = 0;
                        defined = true;
                        _;
                      },
                    VSort (VUniverse level) )
                  when not (global st id).sealed ->
                    map level target
                | _ -> Null)
            | _ -> Null
          in
          match (projection, result, rest) with
          | Some (field, proj), VDef (head, params), []
            when head >= 0 && not (global st head).sealed -> (
              (* Project only independent fields of an eta record. A
                 dependent second field needs the first field's filler. *)
              match (global st head).definition with
              | Datatype info
                when info.record && info.defined && info.eta && field >= 0
                     && field < Array.length info.transport_parameters
                     && field < Array.length info.projections
                     && info.projections.(field) = proj
                     && List.compare_length_with params info.parameters = 0
                     && List.for_all
                          (function EApp _ -> true | _ -> false)
                          params -> (
                  let parameter pos =
                    force st (List.nth (arguments_of params) pos)
                  in
                  match info.transport_parameters.(field) with
                  | Type_parameter pos -> closed (parameter pos)
                  | Family_parameter { position; _ } -> (
                      match parameter position with
                      | VLam (_, body) when not (free_in 0 body.body) ->
                          closed
                            (force st (instantiate st body (VDef (erased, []))))
                      | _ -> Null)
                  | _ -> Null)
              | _ -> Null)
          | Some _, _, _ -> Null
          | None, VSort (VUniverse level), [] ->
              map (level_successor st level) result
          | _ when slot <> 0 -> Null
          | None, VPi (_, VDef (id, []), body), [ arg ]
            when id = data && not (free_in 0 body.body) ->
              closed (force st (instantiate st body arg))
          | None, result, [] -> closed result
          | _ -> Null))
  | _ -> Null

(* A homogeneous identity family has exactly one nullary constructor.
   Check the universe telescope too. The level will be passed to Kan
   operations, so the shape of the indices alone is insufficient. *)
and identity_family st data con =
  let relevant (b : binder) = not (b.erased || b.irrelevant) in
  match ((global st data).type_, (global st con).type_) with
  | ( Pi
        ( a,
          Def l,
          Pi
            ( b,
              Sort (Universe (Var 0)),
              Pi (c, Var 0, Pi (d, Var 1, Sort (Universe (Var 3)))) ) ),
      Pi
        ( e,
          Def l',
          Pi
            ( f,
              Sort (Universe (Var 0)),
              Pi
                ( g,
                  Var 0,
                  App (App (App (App (Def id, Var 2), Var 1), Var 0), Var 0) )
            ) ) ) ->
      id = data && l = level_type && l' = l
      && List.for_all relevant [ a; b; c; d; e; f; g ]
  | _ -> false

(* Open the actual signature at fresh variables. Only the first split,
   with plain binders through the proof argument, is eligible. *)
and identity_split st data fn =
  let rec walk i tree ty =
    tick st;
    match (tree, force st ty) with
    | Bind next, VPi (b, domain, c) when not (b.irrelevant || b.erased) -> (
        let result = instantiate st c (VRigid (i, [])) in
        match (next, force st domain) with
        | ( Split { slot; data = d; branches; _ },
            VDef
              ( id,
                [
                  EApp (VRigid (y, []));
                  EApp (VRigid (x, []));
                  EApp (VRigid (a, []));
                  EApp l;
                ] ) )
          when i = slot && slot >= 3 && d = data && id = d
               && x + 1 = y
               && a < x
               &&
               match force st l with
               | VRigid (v, []) -> v < a
               | VLevel (_, []) -> true
               | _ -> false -> (
            match Iarray.get branches 0 with
            | Some (0, body) -> Some (slot, x, a, c.body, force st result, body)
            | _ -> None)
        | _ -> walk (i + 1) next result)
    | _ -> None
  in
  let root = global st fn in
  match root.definition with
  | Function { tree = Some tree; _ } when not root.sealed ->
      walk 0 tree root.type_value
  | _ -> None

(* At extent zero the constructor clause of trD corrects the varying
   index with two walls. Transport of an existing trX first slides its
   index along the incoming line. Keep each resulting empty composition
   in the count until the target of elimination is known. *)
and identity_line st names level carrier base kind =
  let open Build in
  let b = create () in
  let cap = capture b in
  let l = cap level and a = cap carrier and x = cap base in
  let side v = lambda ~irrelevant:true "o" (fun _ -> v) in
  let neg v = global names.negation <@> v in
  let bottom, walls =
    match kind with
    | `Correct y ->
        let y = cap y in
        ((fun _ -> x), fun j -> (x, y <@> j))
    | `Reverse p ->
        let p = cap p in
        ((fun i -> p <@> neg i), fun _ -> (x, x))
    | `Slide p ->
        let p = cap p in
        ((fun _ -> x), fun j -> (p <@> neg j, x))
    | `Combine (p, y) ->
        let p = cap p and y = cap y in
        ((fun i -> p <@> i), fun j -> (x, y <@> j))
  in
  let body =
    lambda "i"
      (fun i ->
        let face = applied (global names.endpoints.max) [ neg i; i ] in
        let wall =
          lambda "j" (fun j ->
              let u, v = walls j in
              applied (global st.faces.union)
                [ l; neg i; i; side a; side u; side v ])
        in
        applied (global st.faces.hcomp) [ l; a; face; wall; bottom i ])
      0
  in
  eval st (environment b) body

(* Only admit closed point or type constants as endpoints. In particular,
   avoid comparing unrelated arguments of an arbitrary stuck application
   by record eta before inspecting its signature. *)
and same_endpoint st u v =
  match (force st u, force st v) with
  | VCon (a, []), VCon (b, []) | VDef (a, []), VDef (b, []) -> a = b
  | _ -> false

and identity_index st names data con endpoint proof =
  let same = same_endpoint st in
  let eq a x y = function
    | VDef
        ( d,
          [
            EApp (VRigid (r, []));
            EApp (VRigid (l, []));
            EApp (VRigid (t, []));
            _;
          ] ) ->
        d = data && a = t && l = x && r = y
    | _ -> false
  in
  let rec view fuel v =
    tick st;
    if fuel = 0 then None
    else
      match force st v with
      | VDef (head, [ EApp base; EApp face; EApp family; EApp _ ])
        when head = st.faces.transport
             && interval_endpoint st (force st face) = Some Interval_zero -> (
          let #(size, line) = open_record_line st family in
          match (line, force st base) with
          | VDef (id, [ EApp y; EApp x; EApp carrier; EApp level ]), VCon (c, [])
            when id = data && c = con
                 && rigid_bound st level = 0
                 && rigid_bound st x = 0
                 && rigid_bound st carrier = 0
                 && same x endpoint
                 &&
                 match transport_line st names size (force st carrier) with
                 | `Base -> true
                 | _ -> false ->
              charge st size;
              let make = identity_line st names level carrier x in
              Some (make, make (`Correct (abstract_line st size y)), 0)
          | _ -> None)
      | VBlocked (fn, spine, blocker) when blocker = rigid && fn >= 0 -> (
          match (identity_split st data fn, spine) with
          | ( Some (n, x, a, _, result, Body (Con constructor)),
              EApp p :: EApp r :: EApp l :: rest )
            when n = x + 2
                 && constructor = con
                 && eq a (x + 1) x result
                 && List.compare_length_with rest x = 0
                 && same r endpoint && same l endpoint -> (
              match view (fuel - 1) p with
              | Some (make, k, 0) -> Some (make, make (`Reverse k), 0)
              | _ -> None)
          | ( Some (n, x, a, _, VPi (b, dom, c), Bind (Body (Var 0))),
              EApp q :: EApp p :: EApp z :: EApp r :: EApp l :: rest )
            when n = x + 3
                 && (not (b.erased || b.irrelevant))
                 && eq a (x + 1) (x + 2) (force st dom)
                 && eq a x (x + 2)
                      (force st (instantiate st c (VRigid (n + 1, []))))
                 && List.compare_length_with rest x = 0
                 && same z endpoint && same l endpoint && same r endpoint -> (
              match (view (fuel - 1) p, view (fuel - 1) q) with
              | Some (make, k, m), Some (_, h, n) when (3 * m) + n + 2 <= 16 ->
                  let slide p = make (`Slide p) in
                  let shift p = make (`Correct (slide p)) in
                  let rec repeat n p =
                    if n = 0 then p
                    else (
                      tick st;
                      repeat (n - 1) (shift p))
                  in
                  (* Each outer composition transports the right proof in,
                      transports the result out and composes once. The
                      constructor clause itself adds two transports. *)
                  let combined = make (`Combine (k, slide (repeat m h))) in
                  Some (make, repeat (m + 1) combined, (3 * m) + n + 2)
              | _ -> None)
          | _ -> None)
      | _ -> None
  in
  view 8 proof

(* Indexed transport does not expose its payload. A final case split
   returning a closed point can still observe the constructor selected
   by Agda's index transport clauses. Follow just that ordinal through
   constructor-producing splits. Never construct intermediate values. *)
and observed_tag st id data slot scrutinee =
  let open Constructor_tag in
  (* Check the head on neutral inputs. A result family computing
     by case analysis on the transported value is not sufficient. *)
  let rec codomain i n result value =
    tick st;
    match force st value with
    | VPi (_, _, c) when n > 0 ->
        codomain (i + 1) (n - 1) result (instantiate st c (VRigid (i, [])))
    | VDef (d, _) when n = 0 && d = result -> ()
    | _ -> raise Unknown
  in
  let rec tag depth moved d v =
    if depth = 0 then raise Unknown;
    tick st;
    match force st v with
    | VCon (c, xs)
      when moved
           && (constructor_info st c).datatype = d
           && List.compare_length_with xs (constructor_info st c).fields = 0 ->
        c
    | VDef (f, [ EApp base; EApp face; EApp line; EApp _ ])
      when f = st.faces.transport -> (
        require (interval_endpoint st (force st face) = Some Interval_zero);
        (* A neutral base has no observable tag. Look for the point
           before opening any families or codomains along the way. *)
        let c = tag (depth - 1) true d base in
        indexed st d;
        let size = transport_bound st line in
        match force st (apply st line (VRigid (size, []))) with
        | VDef (head, EApp _ :: EApp _ :: params) when head = d ->
            require
              (List.for_all
                 (function
                   | EApp v -> not (mentions_parent st size v) | _ -> false)
                 params);
            c
        | _ -> raise Unknown)
    | VBlocked (f, sp, k) when k = rigid && f >= 0 ->
        let count, src, branches = split st 0 (root st f) in
        require
          ((ordinary st src).indices = 2
          && List.compare_length_with sp 65 <= 0
          && List.for_all (function EApp _ -> true | _ -> false) sp);
        let n = List.length sp in
        require (n = count || n = count + 1);
        (* Spines store the latest argument first. *)
        let arg =
          match List.nth sp (n - count) with EApp v -> v | _ -> raise Unknown
        in
        let c = tag (depth - 1) moved src arg in
        indexed st src;
        codomain 0 n d (global st f).type_value;
        select st src branches c (n - count) d
    | _ -> raise Unknown
  in
  try
    let n, src, branches = split st 0 (root st id) in
    require (n = slot + 1 && src = data);
    match target st n (global st id).type_ with
    | Def d ->
        let info = ordinary st d in
        require
          (info.parameters = 0 && info.indices = 0
          && Array.length info.constructors <= 32
          && Array.for_all
               (fun c -> (constructor_info st c).fields = 0)
               info.constructors
          &&
          match (global st d).type_value with
          | VSort (VUniverse _) -> true
          | _ -> false);
        let c = tag 32 false data scrutinee in
        points st d info;
        let source = ordinary st data in
        if source.indices = 0 then points st data source;
        let out = select st data branches c 0 d in
        This (eval st [] (Con out))
    | _ -> Null
  with Unknown -> Null

and split_index_transport st fn data slot env args =
  let root = global st fn in
  let info = datatype_info st data in
  match ((global st st.faces.transport).definition, env, info.constructors) with
  | Primitive (Kan (Transport, names)), proof :: y :: x :: _, [| con |]
    when (not ((global st data).sealed || (global st con).sealed))
         && (not (rewriting_active st))
         && info.defined && (not info.record) && info.indices = 1
         && info.parameters = 3
         && identity_family st data con
         && path_transport_ready st names -> (
      match identity_split st data fn with
      | Some (n, i, a, result, codomain, branch)
        when n = slot && i = slot - 2 && same_endpoint st x y -> (
          match identity_index st names data con x proof with
          | Some (make, index, depth) ->
              eliminate_index st root fn slot a env args branch result codomain
                names make x index
                (VCon (con, []))
                depth
          | None -> Null)
      | _ -> Null)
  | _ -> Null

(* Empty compositions disappear on concrete point constructors whose
   only fields are natural literals. Retain a neutral application for
   other targets until full composition on datatypes is available. *)
and closed_point st v =
  match force st v with
  | VCon (id, fields) ->
      let info = constructor_info st id in
      let ty = datatype_info st info.datatype in
      (not ((global st id).sealed || (global st info.datatype).sealed))
      && ty.defined && (not ty.record) && ty.indices = 0 && ty.parameters = 0
      && List.compare_length_with fields info.fields = 0
      && List.for_all
           (fun f ->
             match force st f with
             | VLit (Nat _ | Wide_nat _) -> true
             | _ -> false)
           fields
  | _ -> false

and eliminate_index st root fn slot a env args branch result codomain names make
    x index base depth =
  match (result, branch, env, args) with
  | ( Pi (_, App (Var 3, Var 2), App (Var 4, Var 2)),
      Bind (Body (Var 0)),
      _ :: _ :: _ :: motive :: prefix,
      arg :: rest ) -> (
      let rec target type_ = function
        | [] -> (
            match force st type_ with
            | VPi (_, VPi (_, _, c), _) when not (free_in 0 c.body) -> (
                match force st (instantiate st c x) with
                | VSort (VUniverse l) -> This l
                | _ -> Null)
            | _ -> Null)
        | a :: more -> (
            tick st;
            match force st type_ with
            | VPi (_, _, c) -> target (instantiate st c a) more
            | _ -> Null)
      in
      match target root.type_value (List.rev prefix) with
      | Null -> Null
      | This l ->
          let zero = VDef (names.endpoints.zero, []) in
          let const v = VLam (explicit "i", { env = [ v ]; body = Var 1 }) in
          let line =
            VLam
              ( explicit "i",
                {
                  env = [ motive; index ];
                  body = App (Var 1, App (Var 2, Var 0));
                } )
          in
          let tr line v =
            apply_global st st.faces.transport [ const l; line; zero; v ]
          in
          let value = tr line (tr (const (apply st motive x)) arg) in
          (* Here P x and P y coincide. On a concrete ordinary
              datatype transport in the fixed type is the identity, and
              its empty composites compute field by field. *)
          if depth = 0 || closed_point st value then
            This (apply_all st value rest)
          else Null)
  | App (App (_, Var 2), Var 1), _, _ :: _ :: _ :: prefix, _
    when depth = 0 && a = slot - 3 ->
      let path =
        match codomain with
        | VDef (p, [ EApp (VRigid (r, [])); EApp (VRigid (l, [])); EApp fam; _ ])
          when p = st.faces.path && l = slot - 2 && r = slot - 1 -> (
            match force st (apply st fam (VRigid (slot + 1, []))) with
            | VRigid (v, []) -> v = a
            | _ -> false)
        | _ -> false
      in
      if not path then Null
      else
        let start =
          apply_global st fn (List.rev_append prefix [ x; x; base ])
        in
        let i = VRigid (max (rigid_bound st start) (rigid_bound st x), []) in
        if same_endpoint st (apply st start i) x then
          This (apply_all st (make (`Correct index)) args)
        else Null
  | _ -> Null

and run st id tree env size arguments all =
  match tree with
  | Body body -> case_body st body env arguments
  | Bind rest -> (
      match arguments with
      | argument :: remaining ->
          let #(tree, env, size, surplus) =
            bind_call rest (argument :: env) (size + 1) remaining
          in
          run st id tree env size surplus all
      | [] -> stuck_run st id all (VDef (id, spine_of all)))
  | Bound (term, rest) ->
      run st id rest (eval st env term :: env) (size + 1) arguments all
  | Unreachable | Copattern _ ->
      stuck_run st id all (VBlocked (id, spine_of all, rigid))
  | Split_literal { slot; cases; fallback } ->
      run_literal st id slot cases fallback env size arguments all
  | Split { slot; data; branches; _ } -> (
      let scrutinee = force st (lookup env (size - 1 - slot)) in
      (* A higher inductive split observes the point of a transported
         path. Open it here so a resulting composition reaches the same
         branches as an explicit one. Keep ordinary path application lazy. *)
      let scrutinee =
        match scrutinee with
        | VDef
            (elim, [ EApp point; EApp (VDef (head, spine) as path); _; _; _; _ ])
          when elim >= 0 && elim = st.faces.path_elim && head >= 0
               && head = st.faces.transport
               && size = slot + 1
               && (not (global st data).sealed)
               && st.operand_capture = None
               && (not (rewriting_active st))
               && has_path_branch st (datatype_info st data).constructors
                    branches 0
               && path_transport st head spine ->
            enter st;
            let result = force st (apply st path point) in
            st.depth <- st.depth - 1;
            result
        | _ -> scrutinee
      in
      let branch ordinal fields =
        match Iarray.get branches ordinal with
        | Some (_, Bound (Var 0, Body body)) ->
            (* Bind the newest value before charging the body. A nullary
               branch takes it from the environment surrounding the split. *)
            let value =
              match fields with field :: _ -> field | [] -> lookup env 0
            in
            tick st;
            let result =
              match body with
              | Var 0 | Var 1 -> value
              | Con _ | Def _ | Lit _ | Meta _ -> eval st [] body
              | App (App (Def target, Var 0), Var 2) when target = id -> (
                  match all with
                  | VLit (Nat m) :: VLit (Nat n) :: _
                    when m > 0 && n > 0 && diagonal_leaf st id body ->
                      let pairs = min m n in
                      apply_global st id
                        [ VLit (Nat (m - pairs)); VLit (Nat (n - pairs)) ]
                  | _ -> eval st (value :: (fields @ env)) body)
              | _ -> eval st (value :: (fields @ env)) body
            in
            apply_all st result arguments
        | Some (count, subtree) ->
            run st id subtree (fields @ env) (size + count) arguments all
        | None -> stuck_run st id all (VBlocked (id, spine_of all, rigid))
      in
      match scrutinee with
      | VCon (constructor, fields) ->
          branch (constructor_info st constructor).ordinal fields
      | VLit ((Nat _ | Wide_nat _) as number) when st.nat_zero >= 0 ->
          if natural_zero number then
            branch (constructor_info st st.nat_zero).ordinal []
          else
            branch (constructor_info st st.nat_suc).ordinal
              [ VLit (natural_pred number) ]
      | _ when eta_record st data ->
          let info = datatype_info st data in
          let fields = ref [] in
          Array.iteri
            (fun field projection ->
              fields :=
                (if irrelevant_field info field then VDef (erased, [])
                 else project st scrutinee field projection)
                :: !fields)
            info.projections;
          branch 0 !fields
      | VFlex (meta, _) ->
          stuck_run st id all (VBlocked (id, spine_of all, meta))
      | (VDef (head, _) | VBlocked (head, _, _))
        when st.faces.transport >= 0
             && size = slot + 1
             && slot >= 3
             && (head = st.faces.transport
                ||
                match scrutinee with
                | VBlocked (_, _, k) -> k = rigid
                | _ -> false)
             && (datatype_info st data).indices = 1 -> (
          match split_index_transport st id data slot env arguments with
          | This result -> result
          | Null -> stuck_run st id all (VBlocked (id, spine_of all, rigid)))
      | (VBlocked _ | VDef _) as v
        when st.faces.transport >= 0 && id >= 0 && slot < 64
             && size = slot + 1
             && arguments = [] && st.operand_capture = None
             && (not (rewriting_active st))
             && Constructor_tag.candidate st data v -> (
          match observed_tag st id data slot v with
          | This result -> result
          | Null -> stuck_run st id all (VBlocked (id, spine_of all, rigid)))
      | VBlocked (_, _, blocker) ->
          stuck_run st id all (VBlocked (id, spine_of all, blocker))
      | VDef
          ( comp,
            [ EApp base; EApp sides; EApp face; EApp (VDef (carrier, _)); _ ] )
        when size = slot + 1 && data = carrier -> (
          match
            split_composition st id data comp face sides base arguments slot env
              None
          with
          | This value -> value
          | Null -> stuck_run st id all (VBlocked (id, spine_of all, rigid)))
      | VDef _ -> (
          match path_constructor st scrutinee with
          | Some (constructor, fields, _)
            when (constructor_info st constructor).datatype = data ->
              branch (constructor_info st constructor).ordinal fields
          | _ -> stuck_run st id all (VBlocked (id, spine_of all, rigid)))
      | VRigid _ -> stuck_run st id all (VBlocked (id, spine_of all, rigid))
      | _ -> raise (Internal "split on a non-data value"))

and[@inline never] run_literal st id slot cases fallback env size arguments all
    =
  match force st (lookup env (size - 1 - slot)) with
  | VLit literal ->
      let branch =
        literal_branch st cases fallback literal 0 (Iarray.length cases)
      in
      run st id branch env size arguments all
  | VFlex (meta, _) -> stuck_run st id all (VBlocked (id, spine_of all, meta))
  | VBlocked (_, _, blocker) ->
      stuck_run st id all (VBlocked (id, spine_of all, blocker))
  | VRigid _ | VDef _ ->
      stuck_run st id all (VBlocked (id, spine_of all, rigid))
  | _ -> raise (Internal "split on a non-literal value")

and instantiate st closure argument =
  instantiate_body st closure.env closure.body argument

and instantiate_body st env body argument = apply_body st env body argument []

and apply_all st fn = function
  | [] -> fn
  | argument :: rest -> apply_from st fn argument rest

and apply_from st fn argument rest =
  match fn with
  | VLam (_, { env; body }) -> apply_body st env body argument rest
  | _ -> apply_all st (apply st fn argument) rest

(* Consecutive lambdas share one depth slot until the final body returns.
   A variable body selects an existing value. Other bodies need the environment
   extended with exactly the consumed prefix, including for partial application. *)
and apply_body st env body argument rest =
  enter st;
  let #(value, surplus) =
    match (body, rest) with
    | Lam (_, inner), next :: more ->
        let #(leaf, last, tail, distance) = curried_leaf inner next more 1 in
        (* [distance] is the index of the outermost supplied binder. The
           intervening arguments occur in reverse de Bruijn order in [rest]. *)
        let value =
          match leaf with
          | Var 0 -> last
          | Var i when i = distance -> argument
          | Var i when i > distance -> lookup env (i - distance - 1)
          | Var i when i > 0 -> lookup rest (distance - i - 1)
          | leaf -> eval st (bind_prefix (argument :: env) rest tail) leaf
        in
        #(value, tail)
    | _ ->
        let value =
          match body with
          | Var 0 -> argument
          | Var index -> lookup env (index - 1)
          | body -> eval st (argument :: env) body
        in
        #(value, rest)
  in
  st.depth <- st.depth - 1;
  apply_all st value surplus

(* The ordinary argument after an interval belongs to the branch.
   Its two faces are the endpoint functions at that same argument. *)
and path_constructor st = function
  | VDef
      ( head,
        [ EApp arg; EApp i; EApp (VCon (id, fields)); EApp y; EApp x; _; _ ] )
    when st.globals.(head).definition = Primitive Path_apply ->
      Some
        (id, arg :: i :: fields, Line_faces (i, apply st x arg, apply st y arg))
  | value -> direct_path_constructor st value

and apply st fn argument =
  match fn with
  | VField_transport (id, spine) -> VField_transport (id, EApp argument :: spine)
  | VCall (id, spine, result) ->
      remember_call st id (EApp argument :: spine) (apply st result argument)
  | VLam (_, closure) -> instantiate st closure argument
  | VRigid (level, spine) -> VRigid (level, EApp argument :: spine)
  | VCon (constructor, fields) ->
      if constructor = st.nat_suc then
        match force st argument with
        | VLit ((Nat _ | Wide_nat _) as n) -> VLit (natural_add n (Nat 1))
        | _ -> VCon (constructor, [ argument ])
      else VCon (constructor, argument :: fields)
  | VDef (id, spine) -> (
      match st.globals.(id).definition with
      | Primitive Path_apply when List.compare_length_with spine 6 >= 0 ->
          (* A neutral path at an interior point stays neutral under
             further eliminations, including a projected function. *)
          VDef (id, EApp argument :: spine)
      | Primitive (Kan _ | Partial_union _ | Sub_out _)
        when List.exists (function EProj _ -> true | EApp _ -> false) spine ->
          (* The argument belongs to a field of the neutral result. Replaying
             it as an argument to the primitive would lose the projection. *)
          VDef (id, EApp argument :: spine)
      | Function _ | Primitive _ ->
          apply_global st id (arguments_of (EApp argument :: spine))
      | Axiom
        when rewriting_active st
             && List.for_all
                  (function EApp _ -> true | EProj _ -> false)
                  spine ->
          apply_global st id (arguments_of (EApp argument :: spine))
      | _ -> VDef (id, EApp argument :: spine))
  | VFlex _ | VBlocked _ -> (
      match force st fn with
      | VFlex (meta, spine) -> VFlex (meta, EApp argument :: spine)
      | VBlocked (id, spine, blocker) ->
          VBlocked (id, EApp argument :: spine, blocker)
      | reduced -> apply st reduced argument)
  | VPi _ | VSort _ | VLit _ | VLevel _ ->
      raise (Internal "applied a value that is not a function")

(* A TC continuation receives a checked operand along with its ordinary
   value. Key its syntax by the fresh environment cell, so equal values
   in different bindings never share syntax. *)
and apply_with_operand st fn argument operand =
  match st.operand_capture with
  | None -> apply st fn argument
  | Some capture -> (
      match force st fn with
      | VLam (_, closure) ->
          let env = argument :: closure.env in
          remember_operand st capture (Bound_operand env) operand;
          enter st;
          let value = eval st env closure.body in
          st.depth <- st.depth - 1;
          value
      | VDef (id, spine) as fn when captures_continuation st capture id spine ->
          let computation = apply st fn argument in
          remember_operand st capture (Application_operand computation) operand;
          computation
      | fn -> apply st fn argument)

and arguments_of spine =
  List.rev_map
    (function
      | EApp value -> value
      | EProj _ -> raise (Internal "projection in an argument spine"))
    spine

(* A constructor under a few transports is worth projecting now. Keeping
   the record intact there can repeat the whole reduction at each use of
   a field. Inspect only the latest argument and never force a blocker.
   This chooses when to evaluate. Both routes use the same field rule. *)
and constructor_argument st id spine =
  let rec concrete remaining = function
    | VCon _ -> true
    | VDef (op, [ EApp base; EApp _; EApp _; EApp _ ])
    | VBlocked (op, [ EApp base; EApp _; EApp _; EApp _ ], _)
      when op = id && remaining > 0 ->
        tick st;
        concrete (remaining - 1) base
    | _ -> false
  in
  match spine with EApp argument :: _ -> concrete 8 argument | _ -> false

and project st record field projection =
  match record with
  | VField_transport (id, spine)
    when st.call_inference = Unique && st.operand_capture = None
         && (not (rewriting_active st))
         && not (constructor_argument st id spine) ->
      VField_transport (id, EProj (field, projection) :: spine)
  | VField_transport (id, spine) ->
      project st (force_field_transport st id spine) field projection
  | VCall (_, _, result) -> project st result field projection
  | VCon (_, fields) -> field_at fields (List.length fields - 1 - field)
  | VRigid (level, spine) -> VRigid (level, EProj (field, projection) :: spine)
  | VDef
      ( id,
        (( [ EProj _; EApp base; EApp face; EApp family; EApp _ ]
         | [ EApp base; EApp face; EApp family; EApp _ ] ) as spine) )
    when match st.globals.(id).definition with
         | Primitive (Kan (Transport, _)) -> true
         | _ -> false ->
      enter st;
      let result =
        project_transport st ~defer:true id spine family face base field
          projection
      in
      st.depth <- st.depth - 1;
      result
  | VDef
      ( id,
        ([
           EApp base;
           EApp sides;
           EApp face;
           EApp (VDef (head, parameters));
           EApp _;
         ] as spine) )
    when id >= 0 && id = st.faces.hcomp && head >= 0
         && (not st.globals.(head).sealed)
         && st.operand_capture = None
         && not (rewriting_active st) ->
      enter st;
      let result =
        project_composition st id spine head parameters face sides base field
          projection
      in
      st.depth <- st.depth - 1;
      result
  | VDef (id, spine) -> VDef (id, EProj (field, projection) :: spine)
  | VFlex _ | VBlocked _ -> (
      match force st record with
      | VFlex (meta, spine) -> VFlex (meta, EProj (field, projection) :: spine)
      | VBlocked (id, spine, blocker) -> (
          let mapped =
            match spine with
            | [
             EApp
               (VDef
                 ( comp,
                   [
                     EApp base;
                     EApp sides;
                     EApp face;
                     EApp (VDef (data, _));
                     EApp _;
                   ] ));
            ]
              when blocker = rigid && id >= 0 && comp >= 0 && data >= 0
                   && comp = st.faces.hcomp && st.operand_capture = None ->
                enter st;
                let result =
                  split_composition st id data comp face sides base [] 0 []
                    (Some (field, projection))
                in
                st.depth <- st.depth - 1;
                result
            | _ -> Null
          in
          match mapped with
          | This value -> value
          | Null -> (
              match
                if blocker = rigid then project_copattern st id spine field
                else None
              with
              | Some value -> value
              | None ->
                  VBlocked (id, EProj (field, projection) :: spine, blocker)))
      | reduced -> project st reduced field projection)
  | _ -> raise (Internal "projected a value that is not a record")

(* Project a homogeneous composition at a universe-valued record field.
   A direct parameter supplies its level. Project the partial element
   at its original interval and face witness as well as the base. *)
and project_composition st id spine head parameters face sides base field
    projection =
  let stuck () = VDef (id, EProj (field, projection) :: spine) in
  let rec follow remaining type_ args =
    tick st;
    match (force st type_, args) with
    | VPi (_, domain, c), arg :: rest -> (
        if remaining > 0 then follow (remaining - 1) (instantiate st c arg) rest
        else
          match (force st domain, force st arg) with
          | VSort (VUniverse level), VSort (VUniverse _) ->
              let wall =
                VLam
                  ( explicit "i",
                    {
                      env = [ sides ];
                      body =
                        Lam
                          ( { (explicit "o") with irrelevant = true },
                            Proj
                              ( App (App (Var 2, Var 1), Var 0),
                                field,
                                projection ) );
                    } )
              in
              apply_global st id
                [ level; arg; face; wall; project st base field projection ]
          | _ -> stuck ())
    | _ -> stuck ()
  in
  match st.globals.(head).definition with
  | Datatype info
    when info.record && info.defined && info.eta
         && field < Array.length info.transport_parameters
         && info.projections.(field) = projection
         && List.compare_length_with parameters info.parameters = 0
         && List.for_all (function EApp _ -> true | _ -> false) parameters -> (
      match info.transport_parameters.(field) with
      | Type_parameter pos ->
          follow pos st.globals.(head).type_value (arguments_of parameters)
      | _ -> stuck ())
  | _ -> stuck ()

(* Within one evaluation the stuck transport and its projections often
   open the same record family. Reuse only the opened type. Each field
   must still pass the record, telescope and dependency checks below. *)
and remember_line st family size line =
  let cache = st.scope in
  match line with
  | VDef (head, _) when can_reuse_opening st -> (
      match st.globals.(head).definition with
      | Datatype { record = true; _ } ->
          let index = cache.line_count mod Array.length cache.lines in
          cache.lines.(index) <- Some (family, size, line);
          cache.line_count <- cache.line_count + 1
      | _ -> ())
  | _ -> ()

and open_record_line st family =
  let open_line () =
    let size = transport_bound st family in
    let line = force st (apply st family (VRigid (size, []))) in
    remember_line st family size line;
    #(size, line)
  in
  let cache = st.scope in
  if can_reuse_opening st then
    let rec find i =
      if i < 0 then open_line ()
      else
        match cache.lines.(i) with
        | Some (original, size, line) when original == family ->
            tick st;
            #(size, line)
        | _ -> find (i - 1)
    in
    find (min (Array.length cache.lines) cache.line_count - 1)
  else open_line ()

(* Transport the second component of a dependent pair at empty extent.
   At i its type is B i (transp (λ j → A (i ∧ j)) (~ i) a).
   Close the three open lines before capturing the base. Its free
   variables need not be among those of the type family. *)
and transport_second st id (names : kan_names) size face la a lb b first second
    =
  charge st size;
  let env = List.init size (fun i -> VRigid (size - 1 - i, [])) in
  let line value =
    VLam (explicit "i", { env; body = quote_line st (size + 1) value })
  in
  let point = App (App (Def names.endpoints.min, Var 1), Var 0) in
  let along index = Lam (explicit "j", App (Var index, point)) in
  let filler =
    List.fold_left
      (fun f x -> App (f, x))
      (Def id)
      [ along 2; along 3; App (Def names.negation, Var 0); Var 4 ]
  in
  let family =
    VLam
      ( explicit "i",
        {
          env = [ line la; line a; line b; first ];
          body = App (App (Var 3, Var 0), filler);
        } )
  in
  apply_global st id [ line lb; family; face; second ]

(* A field type can be a parameter or a family applied to an earlier
   projection. When both the family and its universe ignore that
   projection, transport needs no filler for the earlier field. *)
and project_transport st ~defer id spine family face base field projection =
  let parent =
    match spine with
    | EProj (index, name) :: _ -> Some (index, name)
    | _ -> None
  in
  let stuck () = VDef (id, EProj (field, projection) :: spine) in
  let #(size, record) = open_record_line st family in
  let move type_ arg =
    match force st type_ with
    | VSort (VUniverse level) ->
        let base =
          match parent with
          | None -> base
          | Some (index, name) -> project st base index name
        in
        transport_field st id size face level arg
          (project st base field projection)
    | _ -> stuck ()
  in
  let dependent first a codomain arg =
    match (first, st.globals.(id).definition) with
    | Some (fst, level, args), Primitive (Kan (Transport, names))
      when names.negation >= 0 && names.endpoints.min >= 0
           && st.operand_capture = None
           && (not (rewriting_active st))
           && interval_endpoint st (force st face) = Some Interval_zero -> (
        match force st (instantiate st codomain (VDef (erased, []))) with
        | VSort (VUniverse lb) ->
            charge st (List.length args);
            let la = eval st (List.rev args) level in
            transport_second st id names size face la a lb arg
              (project st base 0 fst)
              (project st base field projection)
        | _ -> stuck ())
    | _ -> stuck ()
  in
  let rec follow first remaining type_ args =
    tick st;
    match (force st type_, args) with
    | VPi (_, domain, _), arg :: _ when remaining = 0 -> (
        match force st domain with
        | VPi (_, a, codomain) when not (free_in 0 codomain.body) -> (
            match force st arg with
            | VLam (_, body) when not (free_in 0 body.body) ->
                let unused = VDef (erased, []) in
                move
                  (instantiate st codomain unused)
                  (instantiate st body unused)
            | _ -> dependent first a codomain arg)
        | domain -> move domain arg)
    | VPi (_, _, closure), arg :: rest ->
        follow first (remaining - 1) (instantiate st closure arg) rest
    | _ -> stuck ()
  in
  (* The second projection may discard the dependency of its parent.
     Open the parent on a fresh record. Neither the final field domain
     nor its universe may mention this record. *)
  let target =
    match (parent, record) with
    | None, _ -> record
    | Some (index, outer), VDef (head, params) when not st.globals.(head).sealed
      -> (
        match st.globals.(head).definition with
        | Datatype info
          when info.record && info.eta && info.defined
               && index < Array.length info.transport_parameters
               && info.projections.(index) = outer
               && List.compare_length_with params info.parameters = 0
               && List.for_all (function EApp _ -> true | _ -> false) params ->
            let rec instantiate_args t = function
              | [] -> force st t
              | a :: rest -> (
                  tick st;
                  match force st t with
                  | VPi (_, _, c) -> instantiate_args (instantiate st c a) rest
                  | _ -> VDef (erased, []))
            in
            instantiate_args st.globals.(outer).type_value
              (arguments_of params @ [ VRigid (size + 1, []) ])
        | _ -> VDef (erased, []))
    | _ -> VDef (erased, [])
  in
  match target with
  | VDef (head, parameters) when not st.globals.(head).sealed -> (
      match st.globals.(head).definition with
      | Datatype info
        when info.record && info.defined
             && field < Array.length info.transport_parameters
             && (info.eta
                || parent = None
                   &&
                   match info.transport_parameters.(field) with
                   | Function_field _ -> true
                   | _ -> false)
             && info.transport_parameters.(field) <> Needs_filler
             && info.projections.(field) = projection
             && List.compare_length_with parameters info.parameters = 0
             && List.for_all (function EApp _ -> true | _ -> false) parameters
        -> (
          match info.transport_parameters.(field) with
          | Needs_filler -> stuck ()
          | (Family_parameter _ | Type_parameter _) when parent <> None ->
              stuck ()
          | Family_parameter { position; first_level } ->
              let args = arguments_of parameters in
              let first = Some (info.projections.(0), first_level, args) in
              follow first position st.globals.(head).type_value args
          | Type_parameter position ->
              follow None position st.globals.(head).type_value
                (arguments_of parameters)
          | Function_field _
            when defer && parent = None && st.call_inference = Unique
                 && st.operand_capture = None
                 && not (rewriting_active st) ->
              VField_transport (id, EProj (field, projection) :: spine)
          | Independent_field { level; domain }
          | Function_field { level; domain } ->
              charge st info.parameters;
              let env =
                VDef (erased, [])
                :: List.map
                     (function
                       | EApp arg -> arg
                       | _ -> raise (Internal "record argument"))
                     parameters
              in
              let level, domain = (eval st env level, eval st env domain) in
              if
                parent <> None
                && (mentions_parent st (size + 1) level
                   || mentions_parent st (size + 1) domain)
              then stuck ()
              else move (VSort (VUniverse level)) domain)
      | _ -> stuck ())
  | _ -> stuck ()

(* A definition by copatterns applied to all of its arguments is stuck until
   it is projected; the projection runs the function of that field. *)
and project_copattern st id spine field =
  match st.globals.(id).definition with
  | Function { tree = Some tree; _ } -> (
      let rec reach tree = function
        | [] -> (
            match tree with Copattern { fields; _ } -> Some fields | _ -> None)
        | EApp _ :: rest -> (
            match tree with Bind tree -> reach tree rest | _ -> None)
        | EProj _ :: _ -> None
      in
      match reach tree (List.rev spine) with
      | Some fields when field < Iarray.length fields ->
          tick st;
          let auxiliary = Iarray.get fields field in
          if auxiliary = erased then Some (VDef (erased, []))
          else Some (apply_global st auxiliary (arguments_of spine))
      | _ -> None)
  | _ -> None

and apply_elim st value = function
  | EApp argument -> apply st value argument
  | EProj (field, projection) -> project st value field projection

and apply_spine st value spine =
  match spine with
  | [] -> value
  | elim :: rest -> apply_elim st (apply_spine st value rest) elim

and reapply st id spine =
  (* Run a stuck function again: leading applications, then the remainder. *)
  let rec split arguments = function
    | EApp value :: rest -> split (value :: arguments) rest
    | rest -> (List.rev arguments, rest)
  in
  let arguments, rest = split [] (List.rev spine) in
  List.fold_left (apply_elim st) (apply_global st id arguments) rest

(* Only an observation needs the transported function. Keep its checked
   projection through application and readback. Replay the suffix in
   source order and disable deferral of this particular projection. *)
and force_field_transport st id spine =
  let rec replay rest = function
    | EProj (field, projection)
      :: ([ EApp base; EApp face; EApp family; EApp _ ] as prefix) ->
        enter st;
        let fn =
          project_transport st ~defer:false id prefix family face base field
            projection
        in
        let result = List.fold_left (apply_elim st) fn rest in
        st.depth <- st.depth - 1;
        result
    | elim :: tail ->
        tick st;
        replay (elim :: rest) tail
    | [] -> raise (Internal "malformed transported field")
  in
  tick st;
  replay [] spine

and force st value =
  match value with
  | VField_transport (id, spine) -> force st (force_field_transport st id spine)
  | VCall (_, _, result) -> force st result
  | VDef
      ( id,
        [ EApp (VRigid _ as tail); EApp (VLit ((Nat _ | Wide_nat _) as count)) ]
      )
    when left_addition st id ->
      tick st;
      if natural_zero count then tail
      else VCon (st.nat_suc, [ offset id (natural_pred count) tail ])
  (* Agda's fast reducer handles zero and suc before constructor rewriting. *)
  | VCon (id, fields)
    when st.rewriting.constructor_heads && id <> st.nat_suc && id <> st.nat_zero
    -> (
      match rewrite_rules_for st id with
      | [] -> value
      (* Agda 2.8.0's matcher requires a complete substitution. The
         constructor's parameters are absent from its fields. *)
      | _ when (constructor_info st id).parameters <> 0 -> value
      | rules ->
          try_rewrite st (List.rev fields) (List.length fields) value rigid
            rules)
  | VSort VLevel_universe when not st.level_universe -> set_zero
  | VFlex (meta, spine) -> (
      match st.metas.(meta).solution with
      | Some solution -> force st (apply_spine st solution spine)
      | None -> value)
  | VBlocked (id, spine, blocker) ->
      (* Run the match again only once what it waited for has arrived, so
         every repetition makes progress; each one also costs a step. *)
      if blocker >= 0 then
        if st.metas.(blocker).solution = None then value
        else (
          tick st;
          force st (reapply st id spine))
      else if is_undefined blocker then
        match st.globals.(undefined_function blocker).definition with
        | Function { tree = Some _; _ } ->
            tick st;
            force st (reapply st id spine)
        | _ -> value
      else value
  | VLevel (constant, atoms) ->
      if List.for_all (fun (atom, _) -> force st atom == atom) atoms then value
      else
        List.fold_left
          (fun level (atom, offset) ->
            level_maximum st level (level_shift st (force st atom) offset))
          (VLevel (constant, []))
          atoms
  | _ -> value

and level_view st value =
  let #(constant, atoms) = level_parts st value in
  (constant, atoms)

and level_parts st value =
  match force st value with
  | VLevel (constant, atoms) -> #(constant, atoms)
  | atom -> #(0, [ (atom, 0) ])

and level_make constant atoms =
  let constant =
    if
      constant <= 0 || List.exists (fun (_, offset) -> offset >= constant) atoms
    then 0
    else constant
  in
  match atoms with
  | [ (atom, 0) ] when constant = 0 -> atom
  | _ -> VLevel (constant, atoms)

and level_shift st value offset =
  if offset = 0 then value
  else
    match force st value with
    | VLevel (constant, atoms) ->
        level_make (constant + offset)
          (List.map (fun (atom, existing) -> (atom, existing + offset)) atoms)
    (* The shifted atom already dominates the shifted zero constant. *)
    | atom -> VLevel (0, [ (atom, offset) ])

and level_successor st value = level_shift st value 1

and level_maximum st left right =
  let #(left_constant, left_atoms) = level_parts st left in
  let #(right_constant, right_atoms) = level_parts st right in
  let rec insert atoms atom offset =
    match atoms with
    | [] -> [ (atom, offset) ]
    | (other, existing) :: rest ->
        if same_atom st atom other then (other, max existing offset) :: rest
        else (other, existing) :: insert rest atom offset
  in
  let merged () =
    List.fold_left
      (fun atoms (atom, offset) -> insert atoms atom offset)
      left_atoms right_atoms
  in
  let atoms =
    match (left_atoms, right_atoms) with
    | [], atoms | atoms, [] -> atoms
    | [ ((atom, _) as entry) ], _ ->
        (* Function sorts commonly add one domain level to the codomain's
           maximum. When it is new, keep the entire codomain tail. *)
        if List.exists (fun (other, _) -> same_atom st atom other) right_atoms
        then merged ()
        else entry :: right_atoms
    | _ -> merged ()
  in
  level_make (max left_constant right_constant) atoms

(* The views have already forced their atoms. Bare variable heads have
   the same normal form exactly when their tag and identifier agree. *)
and same_atom st left right =
  left == right
  ||
  match (left, right) with
  | VRigid (left, []), VRigid (right, []) | VFlex (left, []), VFlex (right, [])
    ->
      tick st;
      left = right
  | (VRigid (_, []) | VFlex (_, [])), (VRigid _ | VFlex _)
  | (VRigid _ | VFlex _), (VRigid (_, []) | VFlex (_, [])) ->
      tick st;
      false
  | _ ->
      equal_terms (quote st unknown_level left) (quote st unknown_level right)

(* A transported function alone can be read back from its source spine.
   A projection after its applications observes the returned record. Expose
   the field before quoting it even when more arguments follow it. *)
and field_result st = function
  | EProj _ :: [ EApp _; EApp _; EApp _; EApp _ ] -> false
  | EProj _ :: _ -> true
  | EApp _ :: rest ->
      tick st;
      field_result st rest
  | [] -> raise (Internal "malformed transported field")

(* Keep the unevaluated literal prefix for readback. Constructor
   consumers use [force] and expose one successor at a time. *)
and force_for_quote st = function
  | VField_transport (_, spine) as value when field_result st spine ->
      force st value
  | (VField_transport _ | VDef _) as value -> value
  | value -> force st value

and quote st level value = quote_part st None level value

(* Test the same occurrence as [free_in 0 (quote st (parent + 1) value)].
   Quotation shifts the index under binders, but the parent's rigid
   level stays fixed. Include the terms on Pi binders as [free_in] does. *)
and mentions_parent st parent value =
  if st.operand_capture = None && not (rewriting_active st) then
    let query = Parent parent in
    let rec visit level value = readback_occurs st query visit level value in
    visit (parent + 1) value
  else free_in 0 (quote st (parent + 1) value)

and readback_occurs st query visit level value =
  enter st;
  let occurs value = visit level value in
  let argument = function EApp arg -> occurs arg | EProj _ -> false in
  let body closure =
    visit (level + 1) (instantiate st closure (VRigid (level, [])))
  in
  let found =
    match force_for_quote st value with
    | VCall _ -> assert false
    | VRigid (i, spine) ->
        (match query with
        | Parent parent -> i = parent
        | Pending _ | Calls _ -> false)
        || List.exists argument spine
    | VFlex (id, spine) ->
        (match query with
        | Pending p -> p id
        | Parent _ -> false
        | Calls _ -> true)
        || List.exists argument spine
    | VDef (id, spine) | VField_transport (id, spine) | VBlocked (id, spine, _)
      ->
        (match query with Calls member -> member id | _ -> false)
        || List.exists argument spine
    | VCon (_, fields) -> List.exists occurs fields
    | VLam (_, closure) -> body closure
    | VPi (binder, domain, closure) ->
        (match query with
        | Parent _ ->
            binder_uses (fun term -> occurs (eval st closure.env term)) binder
        | Pending _ | Calls _ -> false)
        || occurs domain || body closure
    | VSort (VUniverse v | VProposition v | VStrict v) -> occurs v
    | VLevel (_, atoms) -> List.exists (fun (atom, _) -> occurs atom) atoms
    | VSort
        ( VOmega _ | VStrict_omega _ | VProposition_omega _ | VInterval_universe
        | VLevel_universe | VSize_universe )
    | VLit _ ->
        false
  in
  st.depth <- st.depth - 1;
  found

and quote_line st level value =
  if st.operand_capture = None && not (rewriting_active st) then
    quote_part st (Some (Recent.create ())) level value
  else quote st level value

and quote_part st recent level value =
  enter st;
  let term =
    match (recent, value) with
    | None, _ | _, (VRigid (_, []) | VLit _ | VDef (_, []) | VCon (_, [])) ->
        quote_node st recent level value
    | Some table, _ when table.remaining > 0 ->
        table.remaining <- table.remaining - 1;
        let term = quote_node st recent level value in
        if Array.length table.levels > 0 then
          Recent.remember table (Recent.bucket level value) level value term;
        term
    | Some table, _ -> (
        if Array.length table.levels = 0 then Recent.start table;
        let bucket = Recent.bucket level value in
        match Recent.find table bucket level value with
        | This term -> term
        | Null ->
            let term = quote_node st recent level value in
            Recent.remember table bucket level value term;
            term)
  in
  st.depth <- st.depth - 1;
  term

and quote_node st recent level value =
  match force_for_quote st value with
  | VCall _ -> assert false
  | VRigid (variable, _)
    when (variable < 0 || variable >= level)
         &&
         match recent with
         | Some table -> table.Recent.solution >= 0
         | None -> false ->
      raise Exit
  | VFlex (meta, _)
    when match recent with
         | Some table -> table.Recent.solution = meta
         | None -> false ->
      raise Exit
  | VRigid (variable, spine) ->
      quote_spine st recent level (var (level - variable - 1)) spine
  | VFlex (meta, spine) -> quote_spine st recent level (Meta meta) spine
  | VDef (id, spine) | VField_transport (id, spine) | VBlocked (id, spine, _) ->
      quote_spine st recent level (Def id) spine
  | VCon (constructor, fields) ->
      List.fold_right
        (fun field head -> App (head, quote_part st recent level field))
        fields (Con constructor)
  | VLam (binder, closure) ->
      Lam
        ( binder,
          quote_part st recent (level + 1)
            (instantiate st closure (VRigid (level, []))) )
  | VPi (binder, type_, closure) ->
      Pi
        ( map_binder_terms
            (fun tactic ->
              quote_part st recent level (eval st closure.env tactic))
            binder,
          quote_part st recent level type_,
          quote_part st recent (level + 1)
            (instantiate st closure (VRigid (level, []))) )
  | VSort (VUniverse sort) -> Sort (Universe (quote_part st recent level sort))
  | VSort (VProposition sort) ->
      Sort (Proposition (quote_part st recent level sort))
  | VSort (VOmega sort) -> Sort (Omega sort)
  | VSort (VStrict sort) -> Sort (Strict (quote_part st recent level sort))
  | VSort (VStrict_omega sort) -> Sort (Strict_omega sort)
  | VSort (VProposition_omega sort) -> Sort (Proposition_omega sort)
  | VSort VInterval_universe -> Sort Interval_universe
  | VSort VLevel_universe -> Sort Level_universe
  | VSort VSize_universe -> Sort Size_universe
  | VLit literal -> Lit literal
  | VLevel (constant, atoms) ->
      level_term constant
        (List.map
           (fun (atom, offset) -> (quote_part st recent level atom, offset))
           atoms)

and quote_spine st recent level head spine =
  match spine with
  | [] -> head
  | EApp argument :: rest ->
      let fn = quote_spine st recent level head rest in
      App (fn, quote_part st recent level argument)
  | EProj (field, projection) :: rest ->
      Proj (quote_spine st recent level head rest, field, projection)

(* For the identity substitution, a well-scoped readback without the
   target meta is already the solution body. On either failed check let
   ordinary renaming distinguish a rigid cycle, a flexible occurrence and
   optional transport levels. Only this read owns any completed subterms. *)
let quote_full_solution st meta level value =
  match value with
  | (VCon _ | VDef (_, _ :: _))
    when st.faces.path >= 0 && st.operand_capture = None
         && st.call_inference <> Lossy
         && not (rewriting_active st) -> (
      let depth = st.depth in
      try
        This
          (quote_part st (Some (Recent.create ~solution:meta ())) level value)
      with Exit ->
        st.depth <- depth;
        Null)
  | _ -> Null

(* Quotation reads a value graph back as a term tree. Evaluation shares a
   value wherever an environment holds it, and the normal form of a copied
   signature can repeat one value millions of times. A large quotation
   therefore remembers the term of each value it has read back at a level,
   by the value's identity, and reuses that term. The result is the same
   tree with shared subterms. Nothing changes metavariable solutions while a
   quotation runs, so a reused term is the term it would read again. Reuse
   only skips work, so a quotation never takes more steps than before.
   Decision 0466 records the measurements. *)
module Quoted = struct
  type policy = Primary | Siblings | Faces

  type overflow =
    | Discard
    | Last of {
        mutable level : int;
        mutable value : value;
        mutable term : term;
      }
    | Rotate of Recent.t

  type t = {
    overflow : overflow;
    (* -1 marks an empty slot. *)
    mutable levels : int array;
    mutable values : value array;
    mutable terms : term array;
    mutable count : int;
  }

  (* Quotations below this many nodes do not build a table. *)
  let threshold = 4096
  let initial_capacity = 1024
  let max_capacity = 1 lsl 20

  (* Keep the first reads even when complex values hash alike. In a
     shared graph, successive parents can have identical hash prefixes.
     One rejected insertion keeps the just-finished child available to
     its sibling. Face comparisons can also revisit more distant terms.
     All entries belong to this one traversal. *)
  let max_probes = 8
  let overflow_buckets = 64

  let create ?(policy = Primary) () =
    let overflow =
      match policy with
      | Primary -> Discard
      | Siblings -> Last { level = -1; value = VLit (Nat 0); term = Var 0 }
      | Faces -> Rotate (Recent.create ())
    in
    {
      overflow;
      levels = Array.make initial_capacity (-1);
      values = Array.make initial_capacity (VLit (Nat 0));
      terms = Array.make initial_capacity (Var 0);
      count = 0;
    }

  (* The structural hash reads a bounded prefix of the value. Equal hashes
     need not mean the same value: lookups compare identities. *)
  let hash_key value level = Hashtbl.hash value lxor (level * 0x9e37_79b9)

  let find table ~hash value level =
    let mask = Array.length table.levels - 1 in
    let rec probe index remaining =
      if remaining = 0 then Null
      else
        let found = Array.unsafe_get table.levels index in
        if found < 0 then Null
        else if found = level && Array.unsafe_get table.values index == value
        then This (Array.unsafe_get table.terms index)
        else probe ((index + 1) land mask) (remaining - 1)
    in
    match probe (hash land mask) max_probes with
    | This _ as found -> found
    | Null -> (
        match table.overflow with
        | Last x when x.level = level && x.value == value -> This x.term
        | Rotate recent when Array.length recent.levels > 0 ->
            Recent.find recent (hash land (overflow_buckets - 1)) level value
        | _ -> Null)

  let rec add table ~hash value level term =
    let capacity = Array.length table.levels in
    if 2 * (table.count + 1) > capacity && capacity < max_capacity then (
      let levels = table.levels
      and values = table.values
      and terms = table.terms in
      table.levels <- Array.make (2 * capacity) (-1);
      table.values <- Array.make (2 * capacity) (VLit (Nat 0));
      table.terms <- Array.make (2 * capacity) (Var 0);
      table.count <- 0;
      Array.iteri
        (fun index level ->
          if level >= 0 then
            let value = values.(index) in
            add table ~hash:(hash_key value level) value level terms.(index))
        levels);
    if 2 * (table.count + 1) <= Array.length table.levels then
      let mask = Array.length table.levels - 1 in
      let rec probe index remaining =
        if remaining = 0 then false
        else if Array.unsafe_get table.levels index < 0 then (
          Array.unsafe_set table.levels index level;
          Array.unsafe_set table.values index value;
          Array.unsafe_set table.terms index term;
          table.count <- table.count + 1;
          true)
        else probe ((index + 1) land mask) (remaining - 1)
      in
      if not (probe (hash land mask) max_probes) then
        match table.overflow with
        | Discard -> ()
        | Last x ->
            x.level <- level;
            x.value <- value;
            x.term <- term
        | Rotate recent ->
            if Array.length recent.levels = 0 then
              Recent.start ~buckets:overflow_buckets recent;
            Recent.remember recent
              (hash land (overflow_buckets - 1))
              level value term
end

type quote_table = Below_threshold of Quoted.policy | Sharing of Quoted.t

type quotation = {
  retain_calls : bool;
  mutable remaining : int;
  mutable table : quote_table;
}

(* Both full readback and a predicate can share completed visits. The
   caller owns the table and decides which results to publish. *)
let[@inline always] share_read quotation level value (read @ local)
    (publish @ local) (hit @ local) =
  match quotation.table with
  | Below_threshold policy ->
      if quotation.remaining > 0 then
        quotation.remaining <- quotation.remaining - 1
      else quotation.table <- Sharing (Quoted.create ~policy ());
      let result = read () in
      (* A child may have started the table. *)
      (match quotation.table with
      | Sharing table -> publish table (Quoted.hash_key value level) result
      | Below_threshold _ -> ());
      result
  | Sharing table -> (
      let hash = Quoted.hash_key value level in
      match Quoted.find table ~hash value level with
      | This term -> hit term
      | Null ->
          let result = read () in
          publish table hash result;
          result)

(* Pending metas and potential calls ignore binder tactics, matching
   their syntax walks. A match stops the
   traversal. Until then membership of this private table records
   absence only, so no syntax for the observed value is retained. *)
let readback_matches st level query value =
  let quotation =
    {
      retain_calls = false;
      remaining = Quoted.threshold;
      table = Below_threshold Siblings;
    }
  in
  let rec visit level value =
    match value with
    | VDef (id, []) -> (
        match query with Calls member -> member id | _ -> false)
    | VRigid (_, [])
    | VCon (_, [])
    | VLit _
    | VSort
        ( VOmega _ | VStrict_omega _ | VProposition_omega _ | VInterval_universe
        | VLevel_universe | VSize_universe ) ->
        false
    | _ ->
        share_read quotation level value
          (fun () -> readback_occurs st query visit level value)
          (fun table hash found ->
            if not found then Quoted.add table ~hash value level (Def erased))
          (fun _ -> false)
  in
  visit level value

let readback_has_meta st level pending value =
  readback_matches st level (Pending pending) value

let readback_may_call st level member value =
  readback_matches st level (Calls member) value

(* Leaves need no forcing, evaluation, or depth: read them back directly. *)
(* The binder of a [VPi] for a [Pi] over a context of [level] slots: its
   tactic and transport levels are scoped in the environment of [closure]. *)
let quote_binder st level binder closure =
  map_binder_terms
    (fun tactic -> quote st level (eval st closure.env tactic))
    binder

exception Escaping_argument

let rec quote_shared st quotation level value =
  match value with
  | VRigid (variable, _)
    when quotation.retain_calls && (variable < 0 || variable >= level) ->
      raise Escaping_argument
  | VRigid (variable, []) -> var (level - variable - 1)
  | VCon (constructor, []) when not st.rewriting.constructor_heads ->
      Con constructor
  | VDef (id, []) -> Def id
  | VSort (VOmega sort) -> Sort (Omega sort)
  | VSort (VStrict_omega sort) -> Sort (Strict_omega sort)
  | VSort (VProposition_omega sort) -> Sort (Proposition_omega sort)
  | VSort VInterval_universe -> Sort Interval_universe
  | VSort VLevel_universe -> Sort Level_universe
  | VSort VSize_universe -> Sort Size_universe
  | VLit literal -> Lit literal
  | _ ->
      share_read quotation level value
        (fun () -> read_back st quotation level value)
        (fun table hash term -> Quoted.add table ~hash value level term)
        Fun.id

and read_back st quotation level value =
  enter st;
  let term =
    match
      match value with
      | VCall _ when quotation.retain_calls -> value
      | _ -> force_for_quote st value
    with
    | VCall (id, spine, _) ->
        tick st;
        quote_elims st quotation level (Def id) spine
    | VRigid (variable, spine) ->
        if quotation.retain_calls && (variable < 0 || variable >= level) then
          raise Escaping_argument;
        quote_elims st quotation level (var (level - variable - 1)) spine
    | VFlex (meta, spine) -> quote_elims st quotation level (Meta meta) spine
    | VDef (id, spine) | VField_transport (id, spine) | VBlocked (id, spine, _)
      ->
        quote_elims st quotation level (Def id) spine
    | VCon (constructor, fields) ->
        List.fold_right
          (fun field head -> App (head, quote_shared st quotation level field))
          fields (Con constructor)
    | VLam (binder, closure) ->
        Lam
          ( binder,
            quote_shared st quotation (level + 1)
              (instantiate st closure (VRigid (level, []))) )
    | VPi (binder, type_, closure) ->
        Pi
          ( map_binder_terms
              (fun tactic ->
                quote_shared st quotation level (eval st closure.env tactic))
              binder,
            quote_shared st quotation level type_,
            quote_shared st quotation (level + 1)
              (instantiate st closure (VRigid (level, []))) )
    | VSort (VUniverse sort) ->
        Sort (Universe (quote_shared st quotation level sort))
    | VSort (VProposition sort) ->
        Sort (Proposition (quote_shared st quotation level sort))
    | VSort (VOmega sort) -> Sort (Omega sort)
    | VSort (VStrict sort) ->
        Sort (Strict (quote_shared st quotation level sort))
    | VSort (VStrict_omega sort) -> Sort (Strict_omega sort)
    | VSort (VProposition_omega sort) -> Sort (Proposition_omega sort)
    | VSort VInterval_universe -> Sort Interval_universe
    | VSort VLevel_universe -> Sort Level_universe
    | VSort VSize_universe -> Sort Size_universe
    | VLit literal -> Lit literal
    | VLevel (constant, atoms) ->
        level_term constant
          (List.map
             (fun (atom, offset) ->
               (quote_shared st quotation level atom, offset))
             atoms)
  in
  st.depth <- st.depth - 1;
  term

and quote_elims st quotation level head spine =
  match spine with
  | [] -> head
  | EApp argument :: rest ->
      let fn = quote_elims st quotation level head rest in
      App (fn, quote_shared st quotation level argument)
  | EProj (field, projection) :: rest ->
      Proj (quote_elims st quotation level head rest, field, projection)

let quote st level value =
  let table =
    if
      st.faces.path >= 0 && st.operand_capture = None
      && not (rewriting_active st)
    then Below_threshold Siblings
    else Below_threshold Primary
  in
  quote_shared st
    { retain_calls = false; remaining = Quoted.threshold; table }
    level value

(* Re-evaluate signatures after a split without losing the family
   calls used by lossy inference. A discarded argument can mention a
   level outside the telescope. In that case restart ordinary readback
   without sharing entries from the speculative traversal. *)
let quote_signature st level value =
  if
    st.call_inference = Lossy && st.operand_capture = None
    && not (rewriting_active st)
  then (
    let depth = st.depth in
    try
      quote_shared st
        {
          retain_calls = true;
          remaining = Quoted.threshold;
          table = Below_threshold Siblings;
        }
        level value
    with Escaping_argument ->
      st.depth <- depth;
      quote st level value)
  else quote st level value

let quote_faces st level value =
  quote_shared st
    {
      retain_calls = false;
      remaining = Quoted.threshold;
      table = Below_threshold Faces;
    }
    level value

(* A named tactic is evaluated before it receives the reflected hole.
   Its partial application retains values, not the checked arguments.
   Recover their syntax only for an unchanged spine of plain binders.
   The outermost App corresponds to the newest cell before the hole. *)
let apply_tactic st env source hole =
  let fn = eval st env source in
  let ordinary () = apply st fn hole in
  match (st.operand_capture, fn) with
  | Some capture, VDef (id, (_ :: _ as spine)) -> (
      let alias head =
        match st.globals.(head).definition with
        | Function { tree = Some (Body (Def target)); builtin = None; _ } ->
            target = id && rewrite_rules_for st head = []
        | _ -> false
      in
      let rec aligned source spine tree =
        match (source, spine, tree) with
        | App (head, _), EApp _ :: rest, Bind tree ->
            tick st;
            aligned head rest tree
        | Def head, [], Bind (Body body) when head = id || alias head ->
            Some body
        | _ -> None
      in
      let rec remember source cells =
        match (source, cells) with
        | App (head, body), _ :: rest ->
            remember_operand st capture (Bound_operand cells) { env; body };
            remember head rest
        | _ -> ()
      in
      match st.globals.(id).definition with
      | Function { tree = Some tree; builtin = None; _ }
        when rewrite_rules_for st id = [] -> (
          match aligned source spine tree with
          | None -> ordinary ()
          | Some body ->
              let cells =
                List.map
                  (function EApp x -> x | EProj _ -> assert false)
                  spine
              in
              remember source cells;
              enter st;
              let result = case_body st body (hole :: cells) [] in
              st.depth <- st.depth - 1;
              result)
      | _ -> ordinary ())
  | _ -> ordinary ()
