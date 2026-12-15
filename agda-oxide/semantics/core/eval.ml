(* Fields pushed onto an environment, first field outermost, as [fields @
   env] would place them. *)
let[@tail_mod_cons] rec push_fields fields env =
  match fields with [] -> env | field :: more -> field :: push_fields more env

(* [List.rev_append values operands], with each value as an operand. *)
let rec rev_operands values operands =
  match values with
  | [] -> operands
  | value :: more -> rev_operands more ({ Term.operand_raw = value } :: operands)

(* Demand a value through this function or [read_cell]. Speculative
   guards that cannot commit to evaluation use [peek_operand]. *)
let[@inline] force_operand (_ : Term.t) (operand : Term.operand) =
  operand.Term.operand_raw

(* A speculative guard must be able to decline a suspended cell without
   observing it. Today every cell already contains its value. *)
let[@inline] [@zero_alloc] peek_operand (operand : Term.operand) =
  This operand.Term.operand_raw

(* [List.rev_append operands values], forcing each operand. *)
let rec rev_values st operands values =
  match operands with
  | [] -> values
  | operand :: more -> rev_values st more (force_operand st operand :: values)

(* [List.exists], [List.for_all] and [List.iter] over the forced values of
   operands. *)
let rec exists_value st predicate = function
  | [] -> false
  | operand :: more ->
      predicate (force_operand st operand) || exists_value st predicate more

let rec for_all_values st predicate = function
  | [] -> true
  | operand :: more ->
      predicate (force_operand st operand) && for_all_values st predicate more

let rec iter_values st action = function
  | [] -> ()
  | operand :: more ->
      action (force_operand st operand);
      iter_values st action more

(* [List.combine] over the forced values of two operand lists. *)
let[@tail_mod_cons] rec combine_values st left right =
  match (left, right) with
  | [], [] -> []
  | left :: lefts, right :: rights ->
      (force_operand st left, force_operand st right)
      :: combine_values st lefts rights
  | _ -> invalid_arg "List.combine"

(* The operands directly inside a value forced: the fields of a
   constructor and the arguments of a spine. A pattern that looks through
   an operand at [operand_raw] matches a value, spine or field list
   observed this way. [observed] leaves a closure environment alone:
   observe its cells with [observed_fields] or [force_operand]. A pattern
   that reaches through two operands observes the inner value again. *)
let[@inline] observed (_ : Term.t) (value : Term.value) = value
let[@inline] observed_spine (_ : Term.t) (spine : Term.spine) = spine
let[@inline] observed_fields (_ : Term.t) (fields : Term.operand list) = fields

(* The forced arguments of an application spine, in call order. *)
let rec reverse_arguments st values = function
  | [] -> values
  | Term.EApp value :: spine ->
      reverse_arguments st (force_operand st value :: values) spine
  | Term.EProj _ :: _ -> raise (Term.Internal "projection in an argument spine")

(* The forced value in an environment cell. *)
let[@inline] [@zero_alloc] read_cell st env index =
  force_operand st (Term.lookup env index)

let ascii_digit scalar = scalar >= 0x30 && scalar <= 0x39

let character_property property scalar =
  match property with
  | Term.Lower -> Unicode.is_lower scalar
  | Term.Digit -> ascii_digit scalar
  | Term.Alpha -> Unicode.is_alpha scalar
  | Term.Space -> Unicode.is_space scalar
  | Term.Ascii -> scalar < 0x80
  | Term.Latin1 -> scalar < 0x100
  | Term.Print -> Unicode.is_print scalar
  | Term.Hex_digit ->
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
  Term.charge st 2;
  Term.charge st length;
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
          Term.charge st added;
          size next (extra + added)
  in
  let extra = size start 0 in
  if length > Sys.max_string_length - extra - 2 then
    raise (Term.Resource_exhausted Term.Literal);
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

let string_to_list st { Term.nil; Term.cons } bytes ~start =
  let length = String.length bytes in
  Term.charge st (length - start);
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
      Term.charge st 16;
      let position = first_byte (stop - 1) in
      let decoded = Utf8.decode bytes ~offset:position in
      if decoded.#scalar < 0 || position + decoded.#width <> stop then
        raise (Term.Internal "invalid UTF-8 in a checked string");
      prepend position
        (Term.VCon
           ( cons,
             [
               { Term.operand_raw = tail };
               { Term.operand_raw = Term.VLit (Term.Character decoded.#scalar) };
             ] )))
  in
  prepend length (Term.VCon (nil, []))

(* A level as a term: the maximum of its shifted atoms and its constant. *)
let level_term constant atoms =
  let rec successor term count =
    if count = 0 then term
    else successor (Term.App (Term.Def Term.level_suc, term)) (count - 1)
  in
  let append left (atom, offset) =
    Term.App (Term.App (Term.Def Term.level_max, left), successor atom offset)
  in
  match atoms with
  | (atom, offset) :: rest when constant <= 0 ->
      List.fold_left append (successor atom offset) rest
  | _ ->
      List.fold_left append
        (successor (Term.Def Term.level_zero) constant)
        atoms

let rec literal_branch st cases fallback literal lower upper =
  if lower >= upper then fallback
  else (
    Term.tick st;
    let middle = lower + ((upper - lower) / 2) in
    let key, branch = Iarray.unsafe_get cases middle in
    (match (literal, key) with
    | Term.Text (left, start), Term.Text (right, other_start) ->
        let length = String.length left - start in
        if length >= 64 && length = String.length right - other_start then
          Term.charge st (length lsr 6)
    | _ -> ());
    let order = Term.compare_literals literal key in
    if order = 0 then branch
    else if order < 0 then literal_branch st cases fallback literal lower middle
    else literal_branch st cases fallback literal (middle + 1) upper)

(* The outcome of matching a rewrite rule: it applies, it cannot apply, it
   may apply once the blocker is resolved, or agx cannot decide whether two
   occurrences of a variable are convertible, which leaves the application
   stuck without trying the remaining rules. *)
type rewrite_match = Matched | Unmatched | Waiting of int | Undecided

let[@inline] rewriting_active st = Iarray.length st.Term.rewriting.heads <> 0

let with_operand_capture ?omega_quotation st ~quotation ~return (action @ local)
    =
  let previous = st.Term.operand_capture in
  st.operand_capture <-
    Some
      {
        Term.quotation;
        Term.omega_quotation;
        Term.return;
        Term.operands = [||];
        Term.next_operand = 0;
      };
  Fun.protect ~finally:(fun () -> st.operand_capture <- previous) action

let same_operand_key left right =
  match (left, right) with
  | Term.Application_operand left, Term.Application_operand right ->
      left == right
  | Term.Bound_operand left, Term.Bound_operand right -> left == right
  | _ -> false

let find_operand st key =
  match st.Term.operand_capture with
  | None -> None
  | Some capture ->
      let capacity = Array.length capture.Term.operands in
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
  find_operand st (Term.Application_operand computation)

let captured_binding st env = find_operand st (Term.Bound_operand env)

let remember_operand st capture key operand =
  Term.tick st;
  (* TC computations are normally consumed in evaluation order. A bounded
     window keeps the source of recent calls without retaining an entire
     metaprogram's evaluation history. *)
  if Array.length capture.Term.operands = 0 then
    capture.operands <- Array.make 64 None;
  let index = capture.next_operand in
  capture.operands.(index) <- Some (key, operand);
  capture.next_operand <-
    (if index + 1 = Array.length capture.operands then 0 else index + 1)

let captures_operation st capture id =
  (id = capture.Term.quotation || Some id = capture.return)
  && Term.rewrite_rules_for st id = []

let captures_omega st capture id =
  Some id = capture.Term.omega_quotation && Term.rewrite_rules_for st id = []

let captures_operand st capture = function
  | Term.App (Term.App (Term.Def id, _), _) -> captures_operation st capture id
  | Term.App (Term.Def id, _) -> captures_omega st capture id
  | _ -> false

let captures_continuation st capture id = function
  | [ Term.EApp _; Term.EApp _ ] -> captures_operation st capture id
  | [ Term.EApp _ ] -> captures_omega st capture id
  | _ -> false

(* Terms that a Kan reduction builds, written with variables as OCaml
   functions as upstream writes them with [NamesT]. A [built] term takes the
   number of binders above it. Its other free variables are the values that
   [capture] records, which [Build.environment] lists in order. *)
module Build = struct
  type t = { mutable captured : Term.operand list; mutable count : int }
  type built = int -> Term.term

  let create () = { captured = []; count = 0 }

  let capture builder value : built =
    let index = builder.count in
    builder.captured <- { Term.operand_raw = value } :: builder.captured;

    builder.count <- index + 1;
    fun depth -> Term.Var (depth + index)

  let environment builder = List.rev builder.captured
  let global id : built = fun _ -> Term.Def id

  let ( <@> ) fn argument : built =
   fun depth -> Term.App (fn depth, argument depth)

  let applied fn arguments = List.fold_left ( <@> ) fn arguments

  let lambda ?(irrelevant = false) name body : built =
   fun depth ->
    let variable : built = fun inner -> Term.Var (inner - depth - 1) in
    Term.Lam
      ({ (Term.explicit name) with Term.irrelevant }, body variable (depth + 1))
end

let ( <@> ) = Build.( <@> )

(* Only a saturated primitive on a PathP carrier can be observed
   at a point this way. Never reinterpret a projection spine. *)
let path_composition st head spine =
  match (st.Term.globals.(head).Term.definition, observed_spine st spine) with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)),
      [
        Term.EApp _;
        Term.EApp _;
        Term.EApp _;
        Term.EApp { Term.operand_raw = Term.VDef (p, [ _; _; _; _ ]) };
        Term.EApp _;
      ] ) ->
      p = st.faces.path && st.faces.path_elim >= 0 && st.faces.union >= 0
  | _ -> false

type interval_view =
  | Interval_endpoint of Term.primitive
  | Interval_meet of Term.value * Term.value
  | Interval_join of Term.value * Term.value
  | Interval_complement of Term.value
  | Interval_atom

(* The walls of a composition at Nat: every leaf reads the base literal,
   every leaf exposes a successor, or neither. *)
type nat_walls = Same_literal | Peeled of Term.term | Mixed_walls

(* Retain the interval arguments in the same order as ordinary fields,
   newest first. At a face, path application has already selected the
   specified endpoint instead of leaving this constructor in the interior. *)
type constructor_faces =
  | Line_faces of Term.value * Term.value * Term.value
  | Square_faces of Term.value * Term.value
  | Higher_faces of Term.operand list

let direct_path_constructor st = function
  | Term.VDef
      ( head,
        [
          Term.EApp (j as j_operand);
          Term.EApp path;
          Term.EApp y;
          Term.EApp x;
          _;
          _;
        ] )
    when st.Term.globals.(head).Term.definition = Term.Primitive Term.Path_apply
    -> (
      let j = force_operand st j in
      let path = force_operand st path in
      let y = force_operand st y in
      let x = force_operand st x in
      match observed st path with
      | Term.VCon (id, fields) ->
          Some (id, j_operand :: fields, Line_faces (j, x, y))
      | Term.VDef
          ( inner,
            [
              Term.EApp (i as i_operand);
              Term.EApp { Term.operand_raw = Term.VCon (id, fields) };
              _;
              _;
              _;
              _;
            ] )
        when inner = head ->
          let i = force_operand st i in
          Some (id, j_operand :: i_operand :: fields, Square_faces (i, j))
      | Term.VDef (inner, [ Term.EApp k; Term.EApp path; _; _; _; _ ])
        when inner = head ->
          (* Walk towards the constructor, collecting coordinates in source
             order. Only the branch environment stores them newest first. *)
          let path = force_operand st path in
          let rec collect coordinates = function
            | Term.VDef (id, [ Term.EApp i; Term.EApp path; _; _; _; _ ])
              when id = head ->
                let path = force_operand st path in
                Term.tick st;
                collect (i :: coordinates) path
            | Term.VCon (id, fields) ->
                Some
                  ( id,
                    List.rev_append coordinates fields,
                    Higher_faces coordinates )
            | _ -> None
          in
          collect [ k; j_operand ] path
      | _ -> None)
  | _ -> None

(* Reinstalling the same immutable tree may produce a fresh call plan.
   Keep promotion local to this evaluator and keyed by the original tree. *)
let family_plan cache id tree =
  let slot = id land 15 in
  match cache.Term.slots.(slot) with
  | Some plan as saved when plan.Term.tree == tree -> saved
  | Some _ -> None
  | None ->
      let saved = Some { Term.tree; Term.calls = 0; Term.native = None } in
      cache.slots.(slot) <- saved;
      saved

(* The installed leaf witnesses one reduction. Always check native results
   before looking up the chosen global in the current kernel state. *)
let select_family cache plan no yes high =
  let target = if high then yes else no in
  cache.Term.hits <- cache.Term.hits + 1;
  if cache.mode = Term.Native && plan.Term.calls < 8 then (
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
  | Term.VCon (constructor, [])
    when (not st.Term.rewriting.constructor_heads)
         && (constructor = st.bool_false || constructor = st.bool_true) -> (
      let global = st.globals.(id) in
      match (global.Term.call_plan, global.type_) with
      | ( Term.Family_call { source; data; no; yes },
          Term.Pi (_, Term.Def domain, Term.Sort (Term.Universe _)) )
        when source == tree && data = domain -> (
          let info = Term.constructor_info st constructor in
          if
            info.Term.datatype <> data
            || (info.ordinal <> 0 && info.ordinal <> 1)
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
    | (Term.Bind next | Term.Bound (Term.Var _, next)) when budget > 0 ->
        terminal (budget - 1) next
    | tree -> tree

  let returns_variable = function
    | Some (fields, branch) when fields >= 0 && fields <= limit -> (
        match terminal limit branch with
        | Term.Body (Term.Var _) -> true
        | _ -> false)
    | _ -> false

  let compile tree =
    let rec bindings env size arity tree finish =
      match tree with
      | Term.Bind next when size < limit ->
          bindings
            (Term.Argument arity :: env)
            (size + 1) (arity + 1) next finish
      | Term.Bound (Term.Var i, next) when size < limit && i >= 0 && i < size ->
          bindings (List.nth env i :: env) (size + 1) arity next finish
      | _ -> finish env size arity tree
    in
    bindings [] 0 0 tree (fun env size arity -> function
      | Term.Split { slot; data; branches; _ }
        when slot >= 0 && slot < size && Iarray.length branches <= limit -> (
          let arm = function
            | Some (fields, branch) when fields >= 0 && fields <= limit - size
              ->
                let env =
                  List.init fields (fun i -> Term.Constructor_field i) @ env
                in
                bindings env (size + fields) arity branch (fun env size arity ->
                  function
                  | Term.Body (Term.Var i) when i >= 0 && i < size ->
                      Some
                        {
                          Term.arity;
                          Term.fields;
                          Term.result = List.nth env i;
                        }
                  | _ -> None)
            | _ -> None
          in
          match List.nth env (size - 1 - slot) with
          | Term.Argument argument ->
              let arms = Iarray.map arm branches in
              if Iarray.exists Option.is_some arms then
                Some { Term.argument; Term.datatype = data; Term.arms }
              else None
          | Term.Constructor_field _ -> None)
      | _ -> None)

  let plan cache id tree =
    let slot = id land (Array.length cache.Term.trees - 1) in
    if cache.trees.(slot) == tree then cache.plans.(slot)
    else
      let plan =
        match terminal limit tree with
        | Term.Split { branches; _ }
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
    let info = Term.constructor_info st constructor in
    if
      info.Term.datatype <> plan.Term.datatype
      || info.ordinal < 0
      || info.ordinal >= Iarray.length plan.arms
    then Null
    else
      match Iarray.get plan.arms info.ordinal with
      | Some arm
        when arm.Term.fields = info.fields
             && List.compare_length_with arguments arm.arity = 0 ->
          This arm
      | _ -> Null

  let reduce st cache id tree arguments =
    if st.Term.rewriting.constructor_heads || List.is_empty arguments then Null
    else
      match plan cache id tree with
      | None -> Null
      | Some plan -> (
          match get arguments plan.Term.argument with
          | This (Term.VCon (constructor, fields)) -> (
              match arm st plan arguments constructor with
              | This arm
                when List.compare_length_with fields arm.Term.fields = 0 -> (
                  match arm.result with
                  | Term.Argument i -> This (List.nth arguments i)
                  | Term.Constructor_field i ->
                      This (force_operand st (List.nth fields i)))
              | _ -> Null)
          | This (Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n))
            when st.nat_zero >= 0 && st.nat_suc >= 0 -> (
              let zero = Term.natural_zero n in
              match
                arm st plan arguments (if zero then st.nat_zero else st.nat_suc)
              with
              | This arm when arm.Term.fields = if zero then 0 else 1 -> (
                  match arm.result with
                  | Term.Argument i -> This (List.nth arguments i)
                  | Term.Constructor_field _ ->
                      This (Term.VLit (Term.natural_pred n)))
              | _ -> Null)
          | _ -> Null)
end

(* Integer conversion first computes the exact magnitude. In particular,
   adding one after converting a negsuc payload can double-round. *)
let natural_float = function
  | Term.Nat n -> float_of_int n
  | Term.Wide_nat n -> float_of_string (Term.Wide.to_string n)
  | _ -> raise (Term.Internal "expected a natural number")

let integer_float negative magnitude =
  if not negative then natural_float magnitude
  else
    match magnitude with
    | Term.Wide_nat n -> (
        match Term.Wide.add n Term.one with
        | None -> -0x1p128
        | Some n -> -.float_of_string (Term.Wide.to_string n))
    | _ -> -.natural_float (Term.natural_add magnitude (Term.Nat 1))

let integer_value ids n =
  if n < 0 then
    Term.VCon
      (ids.Term.negsuc, [ { Term.operand_raw = Term.VLit (Term.Nat (-1 - n)) } ])
  else Term.VCon (ids.pos, [ { Term.operand_raw = Term.VLit (Term.Nat n) } ])

let integral_float ids x =
  if abs_float x < 0x1p62 then integer_value ids (int_of_float x)
  else if x = -0x1p128 then
    Term.VCon
      ( ids.Term.negsuc,
        [
          {
            Term.operand_raw =
              Term.VLit
                (Term.natural_result
                   (Term.Wide.of_digits ~radix:16 (String.make 32 'f')));
          };
        ] )
  else if abs_float x >= 0x1p128 then
    raise (Term.Resource_exhausted Term.Literal)
  else
    let n =
      Term.natural_result
        (Term.Wide.of_digits ~radix:10 (Printf.sprintf "%.0f" (abs_float x)))
    in
    if x < 0. then
      Term.VCon
        (ids.negsuc, [ { Term.operand_raw = Term.VLit (Term.natural_pred n) } ])
    else Term.VCon (ids.pos, [ { Term.operand_raw = Term.VLit n } ])

(* [primFloatATan2 y x] is GHC's class default for [atan2] on Double, which
   reaches [atan] through these cases rather than libm's [atan2]. *)
let rec haskell_atan2 y x =
  let negative_zero v = v = 0. && Float.sign_bit v in
  if x > 0. then Float.atan (y /. x)
  else if x = 0. && y > 0. then Float.pi /. 2.
  else if x < 0. && y > 0. then Float.pi +. Float.atan (y /. x)
  else if
    (x <= 0. && y < 0.)
    || (x < 0. && negative_zero y)
    || (negative_zero x && negative_zero y)
  then -.(haskell_atan2 (-.y) x)
  else if y = 0. && (x < 0. || negative_zero x) then Float.pi
  else if x = 0. && y = 0. then y
  else x +. y

let rounded_float mode x =
  match mode with
  | Term.Floor -> floor x
  | Term.Ceiling -> ceil x
  | Term.Nearest_even ->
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
  let ratio numerator denominator =
    Term.VCon
      ( pair,
        [ { Term.operand_raw = denominator }; { Term.operand_raw = numerator } ]
      )
  in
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
  | Term.Lam (_, inner), next :: more ->
      curried_leaf inner next more (distance + 1)
  | _ -> #(body, last, rest, distance)

(* [tail] is the original list suffix returned by [curried_leaf]. *)
let rec bind_prefix env arguments tail =
  if arguments == tail then env
  else
    match arguments with
    | next :: more -> bind_prefix ({ Term.operand_raw = next } :: env) more tail
    | [] -> assert false

(* Only a unary call to a candidate family needs the family dispatch.
   The general case tree is always valid for an unclassified definition. *)
let[@inline] direct_case_entry mode plan rest =
  match mode with
  | Term.Uncached -> true
  | Term.Families _ -> (
      match plan with
      | Term.Family_call _ -> not (List.is_empty rest)
      | _ -> true)
  | Term.Projections _ -> false

(* Only Bind consumes an argument without observing it. Stop at the first
   other node, or at the first binder that still needs an argument. *)
let rec bind_call tree env size arguments =
  match (tree, arguments) with
  | Term.Bind (Term.Bind tree), a :: b :: rest ->
      bind_call tree
        ({ Term.operand_raw = b } :: { Term.operand_raw = a } :: env)
        (size + 2) rest
  | Term.Bind tree, a :: rest ->
      bind_call tree ({ Term.operand_raw = a } :: env) (size + 1) rest
  | _ -> #(tree, env, size, arguments)

(* [remaining] counts available arguments after the outer lambda. A partial
   application can therefore leave another lambda as its residual body. *)
let rec applied_leaf body remaining =
  if remaining = 0 then This body
  else
    match body with
    | Term.Lam (_, inner) -> (
        if remaining = 1 then This inner
        else
          match inner with
          | Term.Lam (_, leaf) -> applied_leaf leaf (remaining - 2)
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
    | value :: more -> Term.EApp value :: slice_spine more tail
    | [] -> assert false

(* Reconstruct the ordinary collector state at the first gap or other head.
   [rest] grows in call order, leaving the first argument outside the list. *)
let rec collect_slice st values tail rest =
  match values with
  | value :: more ->
      if more == tail then #(force_operand st value, rest)
      else collect_slice st more tail (force_operand st value :: rest)
  | [] -> assert false

let[@inline] slice_variable st supplied count captured slot =
  if slot < count then read_cell st supplied slot
  else read_cell st captured (slot - count)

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
  | Term.App (fn, Term.Var slot), _ :: more when slot = next -> (
      let next = next + 1 in
      match (fn, more) with
      | Term.App (inner, Term.Var slot), _ :: rest when slot = next ->
          variable_run inner rest (next + 1)
      | _ -> #(fn, more, next))
  | _ -> #(head, tail, next)

(* A checked NATPLUS can recurse on either argument. Only the presentation
   splitting on its first argument exposes successors of a literal prefix
   independently of the second argument. *)
let left_addition st id =
  st.Term.nat_suc >= 0 && id >= 0 && id < st.global_count
  &&
  match st.globals.(id).Term.definition with
  | Term.Function
      {
        Term.builtin = Some Term.Nat_plus;
        Term.tree =
          Some
            (Term.Bind
              ( Term.Split { slot = 0; _ }
              | Term.Bind (Term.Split { slot = 0; _ }) ));
        _;
      } ->
      Term.rewrite_rules_for st id = []
  | _ -> false

let offset id count tail =
  if Term.natural_zero count then tail
  else
    Term.VDef
      ( id,
        [
          Term.EApp { Term.operand_raw = tail };
          Term.EApp { Term.operand_raw = Term.VLit count };
        ] )

(* A set bit marks an environment slot read under [depth] binders,
   including arguments of unsolved metas. Bound both the walk and the
   mask. On overflow keep the full environment. *)
let term_slots depth body =
  let rec collect depth remaining mask term =
    if remaining <= 0 then #(0, -1)
    else
      let remaining = remaining - 1 in
      match term with
      | Term.Var index when index >= depth ->
          let slot = index - depth in
          if slot >= Sys.int_size - 1 then #(0, -1)
          else #(remaining, mask lor (1 lsl slot))
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          #(remaining, mask)
      | Term.Proj (value, _, _)
      | Term.Sort
          (Term.Universe value | Term.Proposition value | Term.Strict value) ->
          collect depth remaining mask value
      | Term.App (head, argument) ->
          let #(remaining, mask) = collect depth remaining mask head in
          collect depth remaining mask argument
      | Term.Lam ({ Term.tactic = None; _ }, body) ->
          collect (depth + 1) remaining mask body
      | Term.Pi ({ Term.tactic = None; Term.transport_levels; _ }, domain, body)
        ->
          let #(remaining, mask) =
            match transport_levels with
            | Term.Open_levels (d, c) ->
                let #(remaining, mask) = collect depth remaining mask d in
                collect depth remaining mask c
            | _ -> #(remaining, mask)
          in
          let #(remaining, mask) = collect depth remaining mask domain in
          collect (depth + 1) remaining mask body
      | Term.Lam _ | Term.Pi _ -> #(0, -1)
  in
  let #(_, mask) = collect depth 64 0 body in
  mask

let closure_slots body = term_slots 1 body

(* Only a fresh interior point permits ignoring the endpoint terms.
   Keep the original application in any stuck spine. *)
let captured_path st env = function
  | Term.App
      ( Term.App
          ( Term.App (Term.App (Term.App (Term.App (Term.Def id, _), _), _), _),
            Term.Var slot ),
        Term.Var 0 )
    when id >= 0 && id < st.Term.global_count && id = st.faces.path_elim
         && slot > 0 && slot <= 32 && st.operand_capture = None
         && (not (rewriting_active st))
         && (not st.globals.(id).Term.sealed)
         && st.globals.(id).Term.definition = Term.Primitive Term.Path_apply ->
      This (read_cell st env (slot - 1))
  | _ -> Null

let interior_family st family =
  match family with
  | Term.VLam (_, c) -> (
      match captured_path st c.env c.body with
      | This (Term.VLam _ as path) -> path
      | _ -> family)
  | _ -> family

let constant_line value =
  Term.VLam
    ( Term.explicit "i",
      { Term.env = [ { Term.operand_raw = value } ]; body = Term.Var 1 } )

(* An applied record has no head reduction for transport. Follow only
   plain binders up to the fresh point, without inspecting any operand.
   A later projection still opens the original family. *)
let applied_record_family st family =
  let applied st id arity =
    arity > 0 && id >= 0 && id < st.Term.global_count && id <> st.faces.path
    &&
    let global = st.globals.(id) in
    match global.Term.definition with
    | Term.Datatype data ->
        data.record && data.defined && (not global.sealed)
        && data.parameters = arity
    | _ -> false
  in
  let rec arguments st id arity = function
    | Term.EApp _ :: rest when arity < 32 -> arguments st id (arity + 1) rest
    | [] -> applied st id arity
    | _ -> false
  in
  let rec record st arity = function
    | Term.App (fn, _) when arity < 32 -> record st (arity + 1) fn
    | Term.Def id -> applied st id arity
    | _ -> false
  in
  let rec bind st remaining spine tree =
    match (spine, tree) with
    | [], Term.Bind (Term.Body body) -> record st 0 body
    | Term.EApp _ :: rest, Term.Bind subtree when remaining > 0 ->
        bind st (remaining - 1) rest subtree
    | _ -> false
  in
  match family with
  | Term.VLam (_, { Term.env = [ cell ]; body = Term.Var 1 }) -> (
      (* [record] rejects the body [Var 1]. *)
      match force_operand st cell with
      | Term.VDef (id, spine) -> arguments st id 0 spine
      | _ -> false)
  | Term.VLam (_, closure) -> record st 0 closure.body
  | Term.VDef (id, spine) when id >= 0 && id < st.global_count -> (
      let global = st.globals.(id) in
      match global.Term.definition with
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
        when not global.sealed ->
          bind st 31 spine tree
      | _ -> false)
  | _ -> false

(* A named family may be partially applied. Only cross plain binders.
   A split on the final argument needs its actual filler even if every
   leaf has a closed body. *)
let constant_family st id spine =
  let rec ignores tree spine =
    Term.tick st;
    match (spine, tree) with
    | [], Term.Bind (Term.Body body) -> not (Term.free_in 0 body)
    | Term.EApp _ :: rest, Term.Bind subtree -> ignores subtree rest
    | _ -> false
  in
  id >= 0 && id < st.Term.global_count && st.operand_capture = None
  && (not (rewriting_active st))
  &&
  let global = st.globals.(id) in
  match global.Term.definition with
  | Term.Function { tree = Some tree; builtin = None; _ } when not global.sealed
    ->
      ignores tree spine
  | _ -> false

(* Select a generated eta field only while its source and both helpers
   are visible. The helper takes the same arguments as the producer. *)
let pair_field st id spine field projection =
  let rec saturated remaining = function
    | [] -> remaining = 1
    | Term.EApp _ :: tail when remaining > 1 -> saturated (remaining - 1) tail
    | _ -> false
  in
  let ready helper =
    let g = st.Term.globals.(helper) in
    (not g.Term.sealed)
    &&
    match g.definition with
    | Term.Function { Term.tree = Some _; Term.builtin = None; _ } -> true
    | _ -> false
  in
  let g = st.globals.(id) in
  match (g.Term.call_plan, g.definition) with
  | ( Term.Pair_call plan,
      Term.Function { Term.tree = Some tree; Term.builtin = None; _ } )
    when tree == plan.source && (not g.sealed)
         && (field = 0 || field = 1)
         && saturated plan.arity spine -> (
      let owner = st.globals.(plan.record) in
      match owner.Term.definition with
      | Term.Datatype info
        when (not owner.sealed) && info.Term.record && info.defined && info.eta
             && Array.length info.projections = 2
             && info.projections.(field) = projection
             && (not
                   (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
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
    | Term.App (fn, Term.Var i) when i = index && index < arity ->
        arguments (index + 1) arity fn
    | Term.Def target
      when index = arity && target >= 0 && target < st.Term.global_count ->
        target
    | _ -> -1
  in
  let rec parameters count tree supplied =
    match (tree, supplied) with
    | Term.Bind rest, Term.EApp _ :: tail when count < 31 ->
        parameters (count + 1) rest tail
    | Term.Bind (Term.Body body), [] -> arguments 0 (count + 1) body
    | _ -> -1
  in
  let g = st.globals.(id) in
  match g.Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
    when not g.sealed ->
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
    mutable values : Term.value array;
    mutable terms : Term.term array;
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
    table.values <- Array.make (buckets * ways) (Term.VLit (Term.Nat 0));
    table.terms <- Array.make (buckets * ways) (Term.Var 0)

  let bucket level value = Hashtbl.hash value lxor level land (buckets - 1)

  type captures = Same_environment | Reopened_variables

  (* Opening the same nested lambdas twice can rebuild a prefix of
     fresh variables above a shared environment. Compare at most eight
     bare levels. A different tail or any elimination needs a fresh read.
     So does an unevaluated cell, which is not a bare level: the cells stay
     unobserved, and the fresh read computes the same result. *)
  let[@zero_alloc strict] rec same_variables remaining left right =
    left == right
    || remaining > 0
       &&
       match (left, right) with
       | ( { Term.operand_raw = Term.VRigid (i, []) } :: xs,
           { Term.operand_raw = Term.VRigid (j, []) } :: ys ) ->
           i >= 0 && i = j && same_variables (remaining - 1) xs ys
       | _ -> false

  (* Keep the same binder and code in both modes. Only a sparse
     solution read can reuse an opening across rebuilt variables.
     A variable body itself may cost less to open than a charged hit. *)
  let[@zero_alloc strict] same captures x y =
    x == y
    ||
    match (x, y) with
    | Term.VLam (a, c), Term.VLam (b, d) ->
        a == b && c.Term.body == d.Term.body
        && (c.env == d.env
           ||
           match (captures, c.body) with
           | Reopened_variables, Term.App _ -> same_variables 8 c.env d.env
           | _ -> false)
    | _ -> false

  let same_value x y = same Same_environment x y

  let[@zero_alloc] rec search captures table level value slot remaining =
    if remaining = 0 || table.levels.(slot) < 0 then Null
    else if
      table.levels.(slot) = level && same captures table.values.(slot) value
    then This table.terms.(slot)
    else search captures table level value (slot + 1) (remaining - 1)

  let[@zero_alloc] find_matching captures table bucket level value =
    search captures table level value (bucket * ways) ways

  let find table bucket level value =
    find_matching Same_environment table bucket level value

  let remember table bucket level value term =
    let cursor = table.cursors.(bucket) in
    let slot = (bucket * ways) + cursor in
    table.cursors.(bucket) <- (cursor + 1) mod ways;
    table.levels.(slot) <- level;
    table.values.(slot) <- value;
    table.terms.(slot) <- term

  (* The caller owns one read-only traversal and its budget. If the
     first long branch starts the table, publish its ancestors too,
     but only as each of them finishes. *)
  let[@inline] read table level value ~captures ~(hit @ local) (visit @ local) =
    match value with
    | Term.VRigid (_, []) | Term.VLit _ | Term.VDef (_, []) | Term.VCon (_, [])
      ->
        visit ()
    | _ when table.remaining > 0 ->
        table.remaining <- table.remaining - 1;
        let term = visit () in
        if Array.length table.levels > 0 then
          remember table (bucket level value) level value term;
        term
    | _ -> (
        if Array.length table.levels = 0 then start table;
        let slot = bucket level value in
        match find_matching captures table slot level value with
        | This term ->
            hit ();
            term
        | Null ->
            let term = visit () in
            remember table slot level value term;
            term)
end

(* Only the entry solution state can publish or consume an opening.
   A nested trial can restore that state, but cannot publish a speculative
   result under the same counter. Globals are fixed during one operand
   evaluation or conversion. *)
let with_record_lines st (check @ local) =
  let cache = st.Term.scope in
  if
    cache.Term.opening_at < 0 && st.operand_capture = None
    && not (rewriting_active st)
  then (
    cache.opening_at <- st.solved;
    cache.bounds_at <- st.solved;
    (* Only large comparisons justify inspecting captured graphs. *)
    cache.capture_after <- st.fuel - 4096;
    let clear () =
      cache.opening_at <- -1;
      cache.bounds_at <- -1;
      cache.capture_after <- -1;
      cache.flexible_scrutinee <- Null;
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
let[@inline] [@zero_alloc] can_reuse_opening st =
  st.Term.scope.opening_at = st.solved
  && (not st.scope.reading_line)
  && st.operand_capture = None
  && not (rewriting_active st)

(* Isolate the bounds of a read-only operation. Never enable line
   openings or other observations here. *)
let with_fresh_bounds st (read @ local) =
  let scope = st.Term.scope in
  let at = scope.bounds_at in
  let saved = scope.bounds in
  scope.bounds_at <- st.solved;
  scope.bounds <- None;
  let restore () =
    scope.bounds_at <- at;
    scope.bounds <- saved
  in
  match read () with
  | result ->
      restore ();
      result
  | exception error ->
      restore ();
      raise error

(* A sparse rename borrows a table if a solve disabled the enclosing one. *)
let with_transport_bounds st (read @ local) =
  let at = st.Term.scope.bounds_at in
  if at < 0 || at = st.solved then read () else with_fresh_bounds st read

(* Outside conversion, opening a family and closing its components can
   revisit the same large subtree. Keep one lazy table for the outermost
   transport. Respect an existing scope even if a solve disabled it. *)
let[@inline] with_line_bounds st (read @ local) =
  if
    st.Term.scope.bounds_at >= 0
    || st.call_inference <> Term.Unique
    || st.operand_capture <> None || rewriting_active st
  then read ()
  else with_fresh_bounds st read

(* The caller has supplied a record immediately after the parameters
   of a projection. Validate the field plan before evaluating any part
   of the body. Stop at the same arity limit as [compile_call]. *)
let rec pending_field st count = function
  | Term.App (fn, _) when count < 31 -> pending_field st (count + 1) fn
  | Term.Def id when id >= 0 && id < st.Term.global_count -> (
      let global = st.globals.(id) in
      match (global.Term.call_plan, global.definition) with
      | ( (Term.Field_call plan as call),
          Term.Function
            { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ } )
        when count = plan.remaining_binders
             && tree == plan.after_first && not global.sealed ->
          call
      | _ -> Term.Ordinary_call)
  | _ -> Term.Ordinary_call

(* When the last binder is the point and the body returns its immediate
   predecessor, the partial function is a constant path. Only accept
   plain applications and binders, including the point in the arity cap. *)
let rec constant_path remaining spine tree =
  match (spine, tree) with
  | [], Term.Bind (Term.Body (Term.Var 1)) -> true
  | Term.EApp _ :: tail, Term.Bind next when remaining > 0 ->
      constant_path (remaining - 1) tail next
  | _ -> false

(* Project the captured pair before computing a fresh bound. The field
   plan reads only its receiver. Neither the implicit parameters nor the
   other component can contribute a variable to the selected line. *)
let projected_family st family =
  match family with
  | Term.VLam (_, { Term.env; body = Term.App (parameters, receiver) })
    when st.Term.call_inference = Term.Unique -> (
      match captured_path st env receiver with
      | This (Term.VDef (id, (Term.EApp pair :: _ as spine)))
        when id >= 0 && id < st.global_count && not st.globals.(id).sealed -> (
          match force_operand st pair with
          | Term.VCon (_, [ snd; fst ]) -> (
              let snd = force_operand st snd in
              let fst = force_operand st fst in
              match st.globals.(id).definition with
              | Term.Function { tree = Some tree; builtin = None; _ }
                when constant_path 31 spine tree -> (
                  match pending_field st 0 parameters with
                  | Term.Field_call { field = 0; _ } -> constant_line fst
                  | Term.Field_call { field = 1; _ } -> constant_line snd
                  | _ -> family)
              | _ -> family)
          | _ -> family)
      | _ -> family)
  | _ -> family

(* The checked equivalence function can itself be a projection applied
   to its fifth binder. Its parameter terms may mention all five inputs,
   but a saturated field body reads only the record. *)
let glue_image_field st id =
  let global = Term.global st id in
  let rec binders n tree =
    match tree with
    | Term.Bind next when n > 0 -> binders (n - 1) next
    | Term.Body (Term.App (parameters, Term.Var 0)) when n = 0 ->
        pending_field st 0 parameters
    | _ -> Term.Ordinary_call
  in
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
    when st.call_inference = Term.Unique
         && st.operand_capture = None && (not global.sealed)
         && not (rewriting_active st) ->
      binders 5 tree
  | _ -> Term.Ordinary_call

(* [transport_bound] visits live captures, including constructor fields
   and the arguments of a neutral definition. Check only a pair's fields
   or the last argument, which is first in the reversed spine. Look
   through one forwarding lambda. Other inputs need ordinary readback. *)
let glue_inputs st family size inputs =
  let source =
    match family with
    | Term.VLam (_, { Term.env; body = Term.App (Term.Var n, Term.Var 0) })
      when n > 0 && n <= 16 ->
        read_cell st env (n - 1)
    | _ -> family
  in
  match source with
  | Term.VLam (_, closure) ->
      let live = closure_slots closure.body in
      let rec captured value mask limit = function
        | x :: xs when limit > 0 && mask <> 0 ->
            let x = force_operand st x in
            mask land 1 <> 0
            && (value == x
               ||
               match x with
               | Term.VCon (_, [ a; b ]) ->
                   let a = force_operand st a in
                   let b = force_operand st b in
                   value == a || value == b
               | Term.VDef (_, Term.EApp last :: _) ->
                   let last = force_operand st last in
                   value == last
               | _ -> false)
            || captured value (mask asr 1) (limit - 1) xs
        | _ -> false
      in
      let rec check limit = function
        | [] -> true
        | value :: rest ->
            let value = force_operand st value in
            limit > 0
            && (match value with
               | Term.VRigid (i, []) -> i >= 0 && i < size
               | Term.VDef (_, []) -> true
               | _ -> captured value live 16 closure.env)
            && check (limit - 1) rest
      in
      check 8 inputs
  | _ -> false

(* At the two endpoints [primPOr (~ i) i] selects its left and right
   branches respectively. The partial element receives the canonical
   erased proof. Only the first environment cell may depend on [i]. *)
let glue_branches st names size family snd equiv =
  let branches system =
    match observed st system with
    | Term.VDef
        ( head,
          [
            Term.EApp { Term.operand_raw = Term.VLam (_, right) };
            Term.EApp { Term.operand_raw = Term.VLam (_, left) };
            Term.EApp _;
            Term.EApp { Term.operand_raw = Term.VRigid (j, []) };
            Term.EApp { Term.operand_raw = Term.VDef (neg, negated) };
            Term.EApp _;
          ] )
      when head >= 0 && head = st.Term.faces.union && neg >= 0
           && neg = names.Term.negation && j = size && left.env == right.env
      -> (
        match observed_spine st negated with
        | [ Term.EApp { Term.operand_raw = Term.VRigid (i, []) } ] when i = size
          -> (
            let union = Term.global st head
            and complement = Term.global st neg in
            match
              ( observed_fields st left.env,
                union.definition,
                complement.definition )
            with
            | ( { Term.operand_raw = Term.VRigid (k, []) } :: inputs,
                Term.Primitive (Term.Partial_union u),
                Term.Primitive (Term.Interval_negation n) )
              when k = size && (not union.sealed) && (not complement.sealed)
                   && u = names.endpoints && n = names.endpoints
                   && glue_inputs st family size inputs ->
                #(This left.body, This right.body, inputs)
            | _ -> #(Null, Null, []))
        | _ -> #(Null, Null, []))
    | _ -> #(Null, Null, [])
  in
  match equiv with
  | Term.VLam
      ( _,
        {
          Term.env = system :: _;
          body = Term.Proj (Term.App (Term.Var 1, _), 1, projection);
        } )
    when projection = snd ->
      let system = force_operand st system in
      branches system
  | _ -> #(Null, Null, [])

(* If f 0 (suc m) p returns a constructor and f (suc n) (suc m) p
   tail-calls f n m with any third argument, then f n m p returns the
   same constructor whenever n < m. The proof argument is never observed.
   Require the checked case tree, including both predecessor aliases. *)
let descending_result st id =
  let successor data slot = function
    | Term.Bind
        (Term.Split
          {
            slot = position;
            data = head;
            branches =
              [:
                _; Some (1, Term.Bound (Term.Var 0, Term.Bind (Term.Body body)));
              :];
            _;
          })
      when position = slot && head = data ->
        This body
    | _ -> Null
  in
  if id < 0 || st.Term.nat_zero < 0 || st.nat_suc < 0 then -1
  else
    match st.globals.(id).Term.definition with
    | Term.Function
        {
          Term.builtin = None;
          Term.tree =
            Some
              (Term.Bind
                (Term.Split
                  {
                    slot = 0;
                    data;
                    branches =
                      [:
                        Some (0, at_zero);
                        Some (1, Term.Bound (Term.Var 0, at_suc));
                      :];
                    _;
                  }));
          _;
        }
      when (not st.globals.(id).Term.sealed)
           && (Term.constructor_info st st.nat_zero).Term.datatype = data
           && (Term.constructor_info st st.nat_zero).Term.ordinal = 0
           && (Term.constructor_info st st.nat_suc).Term.datatype = data
           && (Term.constructor_info st st.nat_suc).Term.ordinal = 1 -> (
        (* Both successors bind a field and its alias. In the recursive
           branch the last binder is the unused accumulator, so the two
           predecessors are four and one slots away. *)
        match (successor data 1 at_zero, successor data 3 at_suc) with
        | ( This (Term.Con result),
            This
              (Term.App
                (Term.App (Term.App (Term.Def fn, Term.Var 4), Term.Var 1), _))
          )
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
    | Term.Split
        {
          slot = selected;
          data = owner;
          branches = [: _; Some (1, Term.Bound (Term.Var 0, next)) :];
          _;
        }
      when selected = slot && owner = data ->
        This next
    | _ -> Null
  in
  if
    st.Term.nat_zero < 0 || st.nat_suc < 0
    || st.call_inference <> Term.Unique
    || st.operand_capture <> None || rewriting_active st
    || st.globals.(id).Term.sealed
  then false
  else
    match st.globals.(id).Term.definition with
    | Term.Function
        {
          Term.tree = Some (Term.Bind (Term.Bind next));
          Term.builtin = None;
          _;
        } -> (
        let zero = Term.constructor_info st st.nat_zero in
        let suc = Term.constructor_info st st.nat_suc in
        zero.Term.ordinal = 0 && suc.Term.ordinal = 1
        && zero.datatype = suc.datatype
        &&
        match successor zero.datatype 1 next with
        | This inner -> (
            match successor zero.datatype 0 inner with
            | This (Term.Body leaf) -> leaf == body
            | _ -> false)
        | Null -> false)
    | _ -> false

(* Recognize just the checked trees whose output constructor is known
   without reading a branch payload. Bound each telescope and clause. *)
module Constructor_tag = struct
  exception Unknown

  let require cond = if not cond then raise Unknown

  let ordinary st d =
    let g = Term.global st d in
    match g.Term.definition with
    | Term.Datatype info when info.Term.defined && not (g.sealed || info.record)
      ->
        info
    | _ -> raise Unknown

  let rec target st count = function
    | Term.Pi (_, _, body) when count > 0 ->
        Term.tick st;
        target st (count - 1) body
    | ty when count = 0 -> ty
    | _ -> raise Unknown

  (* Every point must return the declared datatype. The indexed
     case uses the first two fields in order, without any patterns.
     Inspect the result of each telescope to exclude path constructors. *)
  let points st d info =
    let rec applied n = function
      | Term.Def h -> h = d && n = 0
      | Term.App (t, _) when n > 0 ->
          Term.tick st;
          applied (n - 1) t
      | _ -> false
    in
    require (Array.length info.Term.constructors <= 32 && info.parameters <= 62);
    (match
       target st (info.parameters + info.indices) (Term.global st d).Term.type_
     with
    | Term.Sort (Term.Universe _) -> ()
    | _ -> raise Unknown);
    Array.iter
      (fun c ->
        let meta = Term.constructor_info st c in
        let arity = meta.Term.parameters + meta.fields in
        require (arity <= 64 && not (Term.global st c).Term.sealed);
        let result = target st arity (Term.global st c).Term.type_ in
        match (info.indices, result) with
        | 0, t -> require (applied meta.parameters t)
        | 2, Term.App (Term.App (head, Term.Var x), Term.Var y)
          when meta.fields >= 2 && x = meta.fields - 1 && y = meta.fields - 2 ->
            require (applied meta.parameters head)
        | _ -> raise Unknown)
      info.constructors

  let indexed st d =
    let info = ordinary st d in
    require (info.Term.indices = 2);
    points st d info

  let root st f =
    let g = Term.global st f in
    match g.Term.definition with
    | Term.Function { Term.tree = Some t; Term.builtin = None; _ }
      when not g.sealed ->
        t
    | _ -> raise Unknown

  let rec split st k = function
    | Term.Bind t when k < 64 ->
        Term.tick st;
        split st (k + 1) t
    | Term.Split { slot; data; branches; _ } when k > 0 && slot = k - 1 ->
        (k, data, branches)
    | _ -> raise Unknown

  (* An overloaded constructor can be a solved meta applied to its
     context. Only accept a constant solution or its exact eta expansion. *)
  let constructor st fn =
    let rec constant count = function
      | Term.Lam (_, body) when count > 0 ->
          Term.tick st;
          constant (count - 1) body
      | Term.Con c when count = 0 -> c
      | Term.Lam (_, Term.App (Term.Con c, Term.Var 0)) when count = 0 -> c
      | _ -> raise Unknown
    in
    let rec parameters n = function
      | Term.App (head, Term.Var _) when n < 32 ->
          Term.tick st;
          parameters (n + 1) head
      | Term.Con c when n = 0 -> c
      | Term.Meta m when n > 0 -> (
          match st.Term.metas.(m).Term.solution with
          | Some (Term.VLam (_, { Term.body; _ })) -> constant (n - 1) body
          | _ -> raise Unknown)
      | _ -> raise Unknown
    in
    parameters 0 fn

  (* A checked application combinator can wrap a constructor. Only
     accept an exact, saturated call with the function and argument
     in the last two slots and no intervening case split. *)
  let applies st prefix =
    let rec exact n = function
      | Term.Bind t when n > 0 -> exact (n - 1) t
      | Term.Body (Term.App (Term.Var 1, Term.Var 0)) -> n = 0
      | _ -> false
    in
    let rec call n = function
      | Term.App (fn, _) when n < 16 ->
          Term.tick st;
          call (n + 1) fn
      | Term.Def id -> exact (n + 2) (root st id)
      | _ -> false
    in
    call 0 prefix

  let select ?(through_apply = false) st d branches c extra result =
    let ci = Term.constructor_info st c in
    require (ci.Term.datatype = d && not (Term.global st c).Term.sealed);
    let rec leaf n extra t =
      if n = 0 then raise Unknown;
      Term.tick st;
      match t with
      | Term.Bound (Term.Var _, t) -> leaf (n - 1) extra t
      | Term.Bind t when extra > 0 -> leaf (n - 1) (extra - 1) t
      | Term.Body body when extra = 0 ->
          let rec head n = function
            | Term.App (Term.App (prefix, fn), _)
              when through_apply && n = 0 && applies st prefix ->
                head 1 (Term.Con (constructor st fn))
            | Term.App (t, _) when n < 64 ->
                Term.tick st;
                head (n + 1) t
            | Term.Con c
              when (Term.constructor_info st c).Term.datatype = result
                   && (Term.constructor_info st c).Term.fields = n
                   && not (Term.global st c).Term.sealed ->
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
    | Term.VBlocked (f, _, blocker) when blocker = Term.rigid && f >= 0 -> (
        let n = (Term.datatype_info st data).Term.indices in
        (n = 0 || n = 2)
        &&
        match (Term.global st f).Term.definition with
        | Term.Function { Term.tree = Some _; _ } -> true
        | _ -> false)
    | Term.VDef (f, _) ->
        f = st.Term.faces.transport
        && (Term.datatype_info st data).Term.indices = 2
    | _ -> false
end

type readback_query =
  | Parent of int
  | Pending of (int -> bool)
  | Calls of (int -> bool)

(* An argument of a demand call, evaluated at most once and only when its
   callee splits on it, reads it or gets stuck. A cell lives for one call:
   it is never stored in a value, the state or another domain. *)
type deferred = { operand : Term.term; mutable forced : Term.value or_null }
type argument_cell = Evaluated of Term.value | Deferred of deferred

(* The value standing for a cell that the selected leaf never reads.
   Unread pattern variables already hold it, as in [eval]'s path case. *)
let unread = Term.VDef (Term.erased, [])

(* Evaluating these operands costs no step and nothing a callee can skip.
   A definition is immediate unless it is a function without a constant. *)
let[@inline] immediate_operand st = function
  | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Lam _ | Term.Meta _
  | Term.Sort _ ->
      true
  | Term.Def id when id < 0 || id >= st.Term.global_count -> false
  | Term.Def id -> (
      match st.Term.globals.(id).Term.definition with
      | Term.Function { Term.constant = None; _ } -> false
      | Term.Function _ | Term.Axiom | Term.Datatype _ | Term.Constructor _
      | Term.Primitive _ ->
          true)
  | Term.App _ | Term.Pi _ | Term.Proj _ -> false

(* Whether a discardable position of the spine, counted from
   [position] towards the head, holds an operand that costs work. *)
let rec demand_costly st discards position = function
  | Term.App (fn, operand) ->
      (discards land (1 lsl position) <> 0 && not (immediate_operand st operand))
      || demand_costly st discards (position - 1) fn
  | _ -> false

(* The evaluator state admits deferred operands. In the projection mode a
   demand call bypasses the projection cache for that call only; any other
   node falls back to [apply_definition], which consults the cache. *)
let[@inline] demand_enabled st =
  match (st.Term.operand_capture, st.call_inference) with
  | None, Term.Unique -> not (rewriting_active st)
  | (None | Some _), (Term.Unique | Term.Marked _ | Term.Lossy) -> false

(* [extra] counts later operands that are already values. *)
let rec demand_spine st whole extra count = function
  | Term.App (fn, _) ->
      if count >= Sys.int_size - 2 then -1
      else demand_spine st whole extra (count + 1) fn
  | Term.Def id when id >= 0 && id < st.Term.global_count -> (
      let global = Array.unsafe_get st.globals id in
      match global.Term.call_plan with
      | Term.Demand_call plan -> (
          match global.definition with
          | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
            when tree == plan.Term.source
                 && count + extra >= plan.arity
                 && demand_costly st plan.discards (count - 1) whole ->
              id
          | _ -> -1)
      | _ -> -1)
  | _ -> -1

(* The head of an application whose callee may discard one of its
   operands, or [-1]. [term] holds the operands still to evaluate and
   [evaluated] the values of any later ones. The plan must still describe
   the installed tree, and some discardable position must hold an operand
   that costs work. Every other application keeps the ordinary evaluation
   order. *)
let[@zero_alloc] demand_head st term evaluated =
  if demand_enabled st then demand_spine st term (List.length evaluated) 0 term
  else -1

(* An operand that may cost work, judged without reading the store. *)
let[@inline] maybe_costly = function
  | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Lam _ | Term.Meta _
  | Term.Sort _ ->
      false
  | Term.Def _ | Term.App _ | Term.Pi _ | Term.Proj _ -> true

exception Demand_site

(* Whether some application in [tree] has a demand head. A walk past
   65,536 nodes answers yes, which only costs the search for heads. *)
let demand_sites_in st tree =
  let budget = ref 65_536 in
  let tick () =
    decr budget;
    if !budget < 0 then raise_notrace Demand_site
  in
  let rec term t =
    tick ();
    match t with
    | Term.App _ ->
        if demand_spine st t 0 0 t >= 0 then raise_notrace Demand_site;
        spine t
    | Term.Lam (binder, body) ->
        bound binder;
        term body
    | Term.Pi (binder, domain, body) ->
        bound binder;
        term domain;
        term body
    | Term.Proj (record, _, _) -> term record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        term level
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
  and spine = function
    | Term.App (fn, operand) ->
        tick ();
        term operand;
        spine fn
    | head -> term head
  and bound binder =
    Option.iter term binder.Term.tactic;
    match binder.transport_levels with
    | Term.Open_levels (domain, codomain) ->
        term domain;
        term codomain
    | Term.Unknown_levels | Term.Closed_levels _ -> ()
  and leaves = function
    | Term.Body body -> term body
    | Term.Bind rest -> leaves rest
    | Term.Bound (bound, rest) ->
        term bound;
        leaves rest
    | Term.Split { branches; _ } ->
        Iarray.iter (Option.iter (fun (_, subtree) -> leaves subtree)) branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, subtree) -> leaves subtree) cases;
        leaves fallback
    | Term.Unreachable | Term.Copattern _ -> ()
  in
  match leaves tree with () -> false | exception Demand_site -> true

let[@inline never] find_demand_sites st global =
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; _ } ->
      let present = demand_sites_in st tree in
      global.demand_sites <-
        (if present then Term.Sites_present else Term.Sites_absent);
      present
  | _ -> false

(* Whether running a leaf of [id] should look for demand heads. The answer
   is found once per function and only affects evaluation speed. *)
let[@inline] demand_leaf st id =
  id >= 0 && id < st.Term.global_count
  &&
  let global = Array.unsafe_get st.globals id in
  match global.Term.demand_sites with
  | Term.Sites_absent -> false
  | Term.Sites_present -> true
  | Term.Sites_unknown -> find_demand_sites st global

let rec eval st env term =
  match term with
  | Term.Var index -> read_cell st env index
  | Term.Def id -> global_value st id
  | Term.Con id ->
      if id = st.Term.nat_zero then Term.VLit (Term.Nat 0)
      else Term.VCon (id, [])
  | Term.Meta id -> (
      match st.metas.(id).Term.solution with
      | Some value -> value
      | None -> Term.VFlex (id, []))
  | Term.Lam (binder, body) -> Term.VLam (binder, { Term.env; Term.body })
  | Term.Pi (binder, domain, body) ->
      Term.VPi (binder, eval st env domain, { Term.env; Term.body })
  (* A dependent path family [fun i -> B (p i)] can become constant
     after solving B. Only skip the checked argument if a bounded walk
     proves that the lambda never reads its binding. *)
  | Term.App
      ( Term.Var index,
        (Term.App
           ( Term.App
               ( Term.App
                   (Term.App (Term.App (Term.App (Term.Def id, _), _), _), _),
                 _ ),
             _ ) as operand) )
    when id >= 0 && id = st.faces.path_elim && st.operand_capture = None
         && not (rewriting_active st) ->
      let fn =
        match read_cell st env index with
        | Term.VFlex _ as v -> force st v
        | v -> v
      in
      let argument =
        match fn with
        | Term.VLam (_, c) when term_slots 0 c.Term.body land 1 = 0 ->
            Term.VDef (Term.erased, [])
        | _ -> eval st env operand
      in
      apply st fn argument
  (* Readback can share both occurrences of a large argument. In this
     binary call they are evaluated consecutively in the same environment.
     Preserve both argument positions, even when the function is stuck. *)
  | Term.App (Term.App ((Term.Def _ as fn), (Term.App _ as x)), y)
    when x == y && st.operand_capture = None && not (rewriting_active st) ->
      let arg = eval st env x in
      eval_application_from st env env 0 fn arg [ arg ]
  | Term.App (Term.App (head, Term.Var previous), Term.Var index)
    when previous = index + 1
         && st.operand_capture = None
         && st.call_inference = Term.Unique -> (
      let supplied = drop_variables env index in
      match supplied with
      | _ :: _ :: tail -> eval_variable_call st env supplied tail index head
      | _ -> raise (Term.Internal "unbound variable"))
  | Term.App
      ((Term.App (Term.App (Term.Def id, a), b) as fn), (Term.App _ as arg))
    when st.call_inference = Term.Unique
         && st.operand_capture = None
         && not (rewriting_active st) -> (
      let result = descending_result st id in
      if result < 0 then
        let head = if st.demand_depth > 0 then demand_head st term [] else -1 in
        if head >= 0 then demand_call st env head term []
        else eval_application st env fn (eval st env arg) []
      else
        let y = eval st env b in
        let x = eval st env a in
        match (x, y) with
        | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n),
            Term.VLit ((Term.Nat _ | Term.Wide_nat _) as m) )
          when Term.compare_literals n m < 0 ->
            Term.tick st;
            eval st [] (Term.Con result)
        | _ -> apply_global st id [ x; y; eval st env arg ])
  | Term.App (_, operand)
    when st.Term.demand_depth > 0 && maybe_costly operand
         && demand_head st term [] >= 0 ->
      demand_call st env (demand_head st term []) term []
  | Term.App (fn, operand) -> (
      (* Most operands are variables: read them without the stack check,
         poll, and dispatch that a call to [eval] pays on entry. *)
      let argument =
        match operand with
        | Term.Var index -> read_cell st env index
        | _ -> eval st env operand
      in
      match st.operand_capture with
      | Some capture when captures_operand st capture fn ->
          let computation = eval_application st env fn argument [] in
          remember_operand st capture (Term.Application_operand computation)
            { Term.env; Term.body = operand };
          computation
      | _ -> (
          match fn with
          | Term.App _ | Term.Def _ -> eval_application st env fn argument []
          | _ -> apply st (eval st env fn) argument))
  | Term.Proj (Term.Var slot, field, projection) ->
      project st (read_cell st env slot) field projection
  | Term.Proj (Term.Proj (Term.App ((Term.Proj _ as fn), arg), i, p), j, q)
    when st.operand_capture = None && not (rewriting_active st) ->
      project_application st env fn arg i p j q
  | Term.Proj (Term.App ((Term.Proj _ as fn), arg), i, p)
    when st.operand_capture = None && not (rewriting_active st) ->
      project_application st env fn arg i p (-1) (-1)
  | Term.Proj (record, field, projection) ->
      project st (eval st env record) field projection
  | Term.Sort sort -> Term.VSort (eval_sort st env sort)
  | Term.Lit literal -> Term.VLit literal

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
  | Term.VDef (id, spine) | Term.VCall (_, _, Term.VDef (id, spine)) ->
      let select first =
        let args =
          arguments_of st (Term.EApp { Term.operand_raw = arg } :: spine)
        in
        let second = if j < 0 then -1 else pair_field st first spine j q in
        Term.enter st;
        Term.tick st;
        if second < 0 then (
          let value = apply_global st first args in
          st.Term.depth <- st.depth - 1;
          finish value)
        else (
          Term.enter st;
          Term.tick st;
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
          Term.enter st;
          Term.tick st;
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
    | Term.Meta id -> eval_meta_slice st id supplied tail count
    | Term.Def id -> (
        (* A saturated field call needs only the record at the head of [supplied]. *)
        let global = st.Term.globals.(id) in
        match global.Term.call_plan with
        | Term.Field_call plan when plan.remaining_binders = count - 1 -> (
            match global.definition with
            | Term.Function
                { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ }
              when tree == plan.after_first ->
                Term.enter st;
                Term.tick st;
                let value =
                  project st
                    (force_operand st (List.hd supplied))
                    plan.field plan.projection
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
      let #(first, rest) = collect_slice st supplied tail [] in
      eval_application_from st env tail next head first rest

and eval_meta_slice st id supplied tail count =
  match st.Term.metas.(id).Term.solution with
  | None -> This (Term.VFlex (id, slice_spine supplied tail))
  | Some (Term.VLam (_, closure)) -> (
      match applied_leaf closure.Term.body (count - 1) with
      | Null -> Null
      | This body ->
          Term.enter st;
          let value =
            match body with
            | Term.Var slot -> slice_variable st supplied count closure.env slot
            | Term.Proj (Term.Var slot, field, projection) ->
                project st
                  (slice_variable st supplied count closure.env slot)
                  field projection
            (* These operands read a single slot and never capture its binding cell. *)
            | Term.App ((Term.Def _ as head), Term.Var slot) ->
                eval_application st [] head
                  (slice_variable st supplied count closure.env slot)
                  []
            | Term.Sort (Term.Universe (Term.Var slot)) ->
                Term.VSort
                  (Term.VUniverse
                     (slice_variable st supplied count closure.env slot))
            | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _ ->
                eval st [] body
            | _ -> eval st (bind_slice supplied tail closure.env) body
          in
          st.depth <- st.depth - 1;
          This value)
  | Some _ -> Null

and eval_sort st env = function
  | Term.Universe level -> Term.VUniverse (eval st env level)
  | Term.Proposition level -> Term.VProposition (eval st env level)
  | Term.Omega level -> Term.VOmega level
  | Term.Strict level -> Term.VStrict (eval st env level)
  | Term.Strict_omega level -> Term.VStrict_omega level
  | Term.Proposition_omega level -> Term.VProposition_omega level
  | Term.Interval_universe -> Term.VInterval_universe
  | Term.Level_universe ->
      if st.Term.level_universe then Term.VLevel_universe
      else Term.VUniverse Term.zero_level
  | Term.Size_universe -> Term.VSize_universe

(* Hold the first argument separately. Neutral globals can build their
   retained spine directly, without boxing that argument in a temporary list. *)
and eval_application st env head first rest =
  if st.Term.faces.path < 0 then
    eval_application_from st env env 0 head first rest
  else
    match head with
    | Term.App
        ( Term.App
            ( Term.App (Term.App (Term.App (Term.Def id, level), family), left),
              right ),
          path )
      when st.operand_capture = None
           && (not (rewriting_active st))
           && (not st.globals.(id).Term.sealed)
           && st.globals.(id).Term.definition = Term.Primitive Term.Path_apply
      ->
        eval_path st env id level family left right path first rest
    | _ -> eval_application_from st env env 0 head first rest

(* The point is evaluated first. Once it selects an endpoint the other
   inputs are unnecessary. In the interior try the path before building
   its type and endpoints. Keep the original arguments except when
   forcing the path exposes a constructor needed by a later split. *)
and eval_path st env id level family left right path first rest =
  Term.tick st;
  let point = force st first in
  match interval_endpoint st point with
  | Some Term.Interval_zero -> apply_all st (eval st env left) rest
  | Some _ -> apply_all st (eval st env right) rest
  | None -> (
      let original = eval st env path in
      let path = force st original in
      match path_body st path point with
      | This value -> apply_all st value rest
      | Null ->
          stuck_path st env id level family left right original first point path
            rest)

(* Resume after the interior path was evaluated and forced. Only a stuck
   eliminator needs the level, family and endpoints. Keep the original
   argument for readback unless forcing exposed a constructor. *)
and stuck_path st env id level family left right original first point path rest
    =
  let right = eval st env right in
  let left = eval st env left in
  let family = eval st env family in
  let level = eval st env level in
  let stored = match path with Term.VCon _ -> path | _ -> original in
  interval_stuck id
    (level :: family :: left :: right :: stored :: first :: rest)
    [ point; path ]

(* Reading a spine from right to left often visits the enclosing
   variables in order. [tail] is [env] without its first [next] cells.
   Read each ascending run in one pass, restarting for earlier slots. *)
and eval_application_from st env tail next head first rest =
  match head with
  | Term.App (fn, Term.Var index) -> (
      let cursor =
        if index = next then tail
        else if index > next then drop_variables tail (index - next)
        else drop_variables env index
      in
      match cursor with
      | value :: tail ->
          eval_application_from st env tail (index + 1) fn
            (force_operand st value) (first :: rest)
      | [] -> raise (Term.Internal "unbound variable"))
  | Term.App (fn, argument) ->
      if st.Term.demand_depth > 0 && maybe_costly argument then
        demand_operand st env tail next head fn argument first rest
      else
        let argument = eval st env argument in
        eval_application_from st env tail next fn argument (first :: rest)
  | Term.Def id -> (
      let global = st.Term.globals.(id) in
      match global.Term.definition with
      | Term.Function _ when st.call_inference <> Term.Unique ->
          apply_global st id (first :: rest)
      | Term.Function
          { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ }
        when direct_case_entry st.evaluation global.call_plan rest ->
          (* The collector already holds [first] outside [rest]. A body can
             use its bindings immediately. Other nodes can get stuck or
             rewrite and need the original call, including surplus arguments. *)
          Term.enter st;
          let value =
            match global.call_plan with
            | Term.Field_call plan when plan.after_first == tree -> (
                let #(record, surplus) =
                  field_argument plan.remaining_binders first rest
                in
                match record with
                | This record ->
                    Term.tick st;
                    apply_all st
                      (project st record plan.field plan.projection)
                      surplus
                | Null ->
                    let all = first :: rest in
                    stuck_run st id all (Term.VDef (id, Term.spine_of all)))
            | _ -> (
                match rest with
                | [] ->
                    run st id tree
                      [ { Term.operand_raw = first } ]
                      1 [] [ first ]
                | _ -> (
                    let #(leaf, env, size, surplus) =
                      bind_call tree [ { Term.operand_raw = first } ] 1 rest
                    in

                    match leaf with
                    | Term.Body body -> leaf_body st id body env surplus
                    | _ -> run st id leaf env size surplus (first :: rest)))
          in
          st.depth <- st.depth - 1;
          value
      | Term.Primitive Term.Level_suc when rest = [] -> level_successor st first
      | Term.Primitive Term.Level_max as definition -> (
          match rest with
          | [ right ] -> level_maximum st first right
          | _ -> apply_definition st id definition (first :: rest))
      | (Term.Axiom | Term.Datatype _) as definition when rewriting_active st ->
          apply_definition st id definition (first :: rest)
      | Term.Axiom | Term.Datatype _ ->
          (* Without rewrite rules, nothing is live across the spine. *)
          Term.VDef
            ( id,
              List.fold_left
                (fun spine value ->
                  Term.EApp { Term.operand_raw = value } :: spine)
                [ Term.EApp { Term.operand_raw = first } ]
                rest )
      | definition -> apply_definition st id definition (first :: rest))
  (* A plain constructor conses each operand onto its fields. Build
     the final field list directly, leaving numeral forcing to [apply]. *)
  | Term.Con id when id <> st.nat_zero && id <> st.nat_suc ->
      Term.VCon (id, rev_operands rest [ { Term.operand_raw = first } ])
  | _ -> apply_from st (eval st env head) first rest

(* Inside a leaf with demand sites, look for a demand head before
   evaluating an operand that may cost work. *)
and[@inline never] demand_operand st env tail next head fn argument first rest =
  let evaluated = first :: rest in
  let id = demand_head st head evaluated in
  if id >= 0 then demand_call st env id head evaluated
  else
    let argument = eval st env argument in
    eval_application_from st env tail next fn argument evaluated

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
    | _ -> raise (Term.Internal "unbound variable")

(* A call whose callee may discard an operand. Walk the demand evidence of
   its tree with deferred operands, at the caller's depth like the ordinary
   order that evaluates them first. A leaf evaluates exactly the cells it
   reads, then charges the depth and step of [run]. Any other node
   evaluates every remaining operand and makes the ordinary call, which
   pays no step twice because a split charges none. *)
and demand_call st env id term evaluated =
  let rec collect cells = function
    | Term.App (fn, operand) ->
        let cell =
          match operand with
          | Term.Var index -> Evaluated (read_cell st env index)
          | operand when immediate_operand st operand ->
              Evaluated (eval st env operand)
          | operand -> Deferred { operand; forced = Null }
        in
        collect (cell :: cells) fn
    | _ -> cells
  in
  let all = collect (List.map (fun value -> Evaluated value) evaluated) term in
  match st.Term.globals.(id).Term.call_plan with
  | Term.Demand_call plan -> demand_run st env id all plan.Term.demand [] 0 all
  | _ -> raise (Term.Internal "demand call without a plan")

and demand_run st env id all demand cells size remaining =
  match demand with
  | Term.Demand_bind rest -> (
      match remaining with
      | cell :: more ->
          demand_run st env id all rest (cell :: cells) (size + 1) more
      | [] -> demand_fallback st env id all)
  | Term.Demand_alias { index; rest } ->
      demand_run st env id all rest
        (Term.lookup cells index :: cells)
        (size + 1) remaining
  | Term.Demand_split { slot; branches } -> (
      let input = demand_force st env (Term.lookup cells (size - 1 - slot)) in
      match force st input with
      | Term.VCon (constructor, fields) ->
          demand_branch st env id all branches
            (Term.constructor_info st constructor).Term.ordinal fields cells
            size remaining
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        when st.nat_zero >= 0 ->
          if Term.natural_zero number then
            demand_branch st env id all branches
              (Term.constructor_info st st.nat_zero).Term.ordinal [] cells size
              remaining
          else
            demand_branch st env id all branches
              (Term.constructor_info st st.nat_suc).Term.ordinal
              [ { Term.operand_raw = Term.VLit (Term.natural_pred number) } ]
              cells size remaining
      | _ -> demand_fallback st env id all)
  | Term.Demand_body { body; reads } ->
      let surplus = demand_values st env remaining in
      let values = demand_env st env cells reads in
      Term.enter st;
      let value = leaf_body st id body values surplus in
      st.depth <- st.depth - 1;
      value
  | Term.Demand_stop -> demand_fallback st env id all

(* Mirror [run]'s [branch]. A leaf that only aliases the newest value is
   charged one step without [case_body]; the diagonal leaf stays with the
   ordinary call. *)
and demand_branch st env id all branches ordinal fields cells size remaining =
  let[@tail_mod_cons] rec push = function
    | [] -> cells
    | field :: more -> Evaluated (force_operand st field) :: push more
  in
  match Iarray.get branches ordinal with
  | None -> demand_fallback st env id all
  | Some
      ( _,
        Term.Demand_alias { index = 0; rest = Term.Demand_body { body; reads } }
      ) -> (
      match body with
      | Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 2)
        when target = id ->
          demand_fallback st env id all
      | _ ->
          let value =
            match fields with
            | field :: _ -> Evaluated (force_operand st field)
            | [] -> Term.lookup cells 0
          in
          let surplus = demand_values st env remaining in
          let values = demand_env st env (value :: push fields) reads in
          Term.enter st;
          Term.tick st;
          let result = apply_all st (leaf_eval st id values body) surplus in
          st.depth <- st.depth - 1;
          result)
  | Some (count, subtree) ->
      demand_run st env id all subtree (push fields) (size + count) remaining

(* Evaluate every operand from right to left, as the ordinary collector
   does, and make the ordinary call. *)
and demand_fallback st env id all =
  match demand_values st env all with
  | first :: rest -> eval_application_from st [] [] 0 (Term.Def id) first rest
  | [] -> raise (Term.Internal "demand call without operands")

and demand_values st env = function
  | [] -> []
  | cell :: more ->
      let rest = demand_values st env more in
      demand_force st env cell :: rest

and demand_env st env cells reads =
  let[@tail_mod_cons] rec build index = function
    | [] -> []
    | cell :: more ->
        let value =
          if
            reads = -1
            || (index < Sys.int_size - 2 && reads land (1 lsl index) <> 0)
          then demand_force st env cell
          else
            match cell with
            | Evaluated value | Deferred { forced = This value; _ } -> value
            | Deferred { forced = Null; _ } -> unread
        in
        { Term.operand_raw = value } :: build (index + 1) more
  in

  build 0 cells

and demand_force st env = function
  | Evaluated value -> value
  | Deferred cell -> (
      match cell.forced with
      | This value -> value
      | Null ->
          let value = eval st env cell.operand in
          cell.forced <- This value;
          value)

and global_value st id =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.constant = Some value; _ } -> value
  | Term.Function _ -> apply_global st id []
  | Term.Primitive Term.Level_zero -> Term.zero_level
  | Term.Axiom when rewriting_active st -> rewrite st id [] (Term.VDef (id, []))
  | _ -> Term.VDef (id, [])

and remember_call st id spine result =
  if st.Term.call_inference <> Term.Unique then (
    Term.tick st;
    let result = match result with Term.VCall (_, _, v) -> v | _ -> result in
    Term.VCall (id, spine, result))
  else result

and apply_global st id arguments =
  let definition = st.Term.globals.(id).Term.definition in
  let value = apply_definition st id definition arguments in
  match definition with
  | Term.Function _
    when st.call_inference <> Term.Unique
         && arguments <> [] && st.operand_capture = None
         && not st.scope.reading_line ->
      Term.charge st (List.length arguments);
      remember_call st id (Term.spine_of arguments) value
  | _ -> value

and apply_definition st id definition arguments =
  match definition with
  | Term.Function fn -> (
      match fn.Term.tree with
      | None ->
          stuck_run st id arguments
            (Term.VBlocked (id, Term.spine_of arguments, Term.undefined id))
      | Some tree -> (
          let fast =
            match fn.builtin with
            | Some builtin -> builtin_nat st id builtin arguments
            | None -> Null
          in
          match fast with
          | This value -> value
          | Null ->
              Term.enter st;
              let value =
                match (st.Term.evaluation, arguments) with
                | Term.Projections cache, _ -> (
                    match Case_projection.reduce st cache id tree arguments with
                    | Null -> run st id tree [] 0 arguments arguments
                    | This value ->
                        Term.tick st;
                        cache.Term.reductions <- cache.reductions + 1;
                        value)
                | Term.Families cache, [ first ] ->
                    let target = family_target st cache id tree first in
                    if target < 0 then run st id tree [] 0 arguments arguments
                    else (
                      Term.tick st;
                      global_value st target)
                | _ -> run st id tree [] 0 arguments arguments
              in
              st.depth <- st.depth - 1;
              value))
  | Term.Primitive primitive -> (
      match (primitive, arguments) with
      | Term.Level_suc, [ level ] -> level_successor st level
      | Term.Level_max, [ left; right ] -> level_maximum st left right
      | Term.Level_zero, [] -> Term.zero_level
      | Term.Strict strict, _ -> apply_strict st id strict arguments
      | Term.Text_operation operation, _ -> apply_text st id operation arguments
      | Term.Word_operation operation, _ -> apply_word st id operation arguments
      | Term.Float_operation operation, _ ->
          apply_float st id operation arguments
      | Term.Name_operation operation, _ -> apply_name st id operation arguments
      | Term.Conversion_injective (_, refl), _ ->
          apply_injective st id refl arguments
      | Term.Erase_equality refl, [ _; _; left; right; _ ] -> (
          match erase_endpoints st left right with
          | Matched -> Term.VCon (refl, [])
          | Waiting blocker ->
              Term.VBlocked (id, Term.spine_of arguments, blocker)
          | Unmatched | Undecided ->
              Term.VBlocked (id, Term.spine_of arguments, Term.rigid))
      | (Term.Interval_min | Term.Interval_max), [ left; right ] ->
          interval_connection st id primitive left right arguments
      | Term.Interval_negation names, [ operand ] ->
          interval_negation st id names operand arguments
      | Term.Sub_out inclusion, _ :: _ :: face :: partial :: element :: rest ->
          sub_out st id inclusion face partial element rest arguments
      | Term.Path_apply, _ :: _ :: left :: right :: path :: point :: rest ->
          path_apply st id left right path point rest arguments
      | ( Term.Partial_union _,
          level :: left_face :: right_face :: family :: left :: right :: rest )
        ->
          (* The proof of [IsOne] that a partial element is applied to is
             irrelevant, so a stuck union keeps the canonical one. *)
          let rest, arguments =
            match rest with
            | _ :: later ->
                let rest = Term.VDef (Term.erased, []) :: later in
                ( rest,
                  level :: left_face :: right_face :: family :: left :: right
                  :: rest )
            | [] -> (rest, arguments)
          in
          partial_union st id left_face right_face left right rest arguments
      | Term.Kan (Term.Face_forall, names), [ line ] ->
          face_forall st id names line arguments
      | Term.Kan (Term.Glue_type _, _), _ :: _ :: _ :: face :: side :: _ :: rest
      | ( Term.Kan (Term.Glue _, _),
          _ :: _ :: _ :: face :: _ :: _ :: side :: _ :: rest )
      | ( Term.Kan (Term.Glue_universe _, _),
          _ :: face :: _ :: _ :: side :: _ :: rest ) -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Term.Interval_one ->
              apply_all st (apply st side (Term.VDef (Term.erased, []))) rest
          | _ -> interval_stuck id arguments [ face ])
      | ( Term.Kan (Term.Unglue { equiv_fun; glue }, _),
          la :: lt :: base :: face :: family :: equiv :: element :: rest ) -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Term.Interval_one ->
              apply_all st
                (glue_image st equiv_fun la lt base family equiv element)
                rest
          | _ -> (
              match force st element with
              | Term.VDef (head, [ Term.EApp base; _; _; _; _; _; _; _ ])
                when head = glue ->
                  let base = force_operand st base in
                  apply_all st base rest
              | element -> interval_stuck id arguments [ face; element ]))
      | ( Term.Kan (Term.Unglue_universe { transport; glue }, names),
          level :: face :: family :: _ :: element :: rest ) -> (
          let face = force st face in
          match interval_endpoint st face with
          | Some Term.Interval_one ->
              apply_all st
                (transport_back st names transport level family element)
                rest
          | _ -> (
              match force st element with
              | Term.VDef (head, [ Term.EApp base; _; _; _; _; _ ])
                when head = glue ->
                  let base = force_operand st base in
                  apply_all st base rest
              | element -> interval_stuck id arguments [ face; element ]))
      | ( Term.Kan (Term.Transport, names),
          level :: family :: face :: base :: rest ) ->
          transport st id names level family face base rest arguments
      | ( Term.Kan (Term.Homogeneous_composition, names),
          level :: type_ :: face :: sides :: base :: rest ) ->
          composition st id names level type_ face sides base rest arguments
      | ( Term.Kan (Term.Composition { transport; composition }, names),
          level :: family :: face :: sides :: base :: rest ) ->
          heterogeneous_composition st ~transport ~composition names level
            family face sides base rest
      | _ -> Term.VDef (id, Term.spine_of arguments))
  | Term.Axiom | Term.Datatype _ ->
      stuck_run st id arguments (Term.VDef (id, Term.spine_of arguments))
  | Term.Constructor _ ->
      raise (Term.Internal "constructor used as a definition")

(* An application that its definition leaves stuck, which rewrite rules for
   its head may still reduce, as in Agda's [rewrite]: when a rule matches,
   its right-hand side replaces the arguments it consumes. *)
and[@inline] stuck_run st id arguments stuck =
  if rewriting_active st then rewrite st id arguments stuck else stuck

and rewrite st id arguments stuck =
  match Term.rewrite_rules_for st id with
  | [] -> stuck
  | rules ->
      try_rewrite st arguments (List.length arguments) stuck Term.rigid rules

and try_rewrite st arguments count stuck blocker = function
  | [] -> (
      if
        (* No rule applies. One that may apply once a metavariable is solved
         makes the application wait for it. *)
        blocker = Term.rigid
      then stuck
      else
        match stuck with
        | Term.VDef (id, spine) -> Term.VBlocked (id, spine, blocker)
        | Term.VBlocked (id, spine, existing) when existing = Term.rigid ->
            Term.VBlocked (id, spine, blocker)
        | _ -> stuck)
  | rule :: rest -> (
      if count < rule.Term.arity then
        try_rewrite st arguments count stuck blocker rest
      else
        let bound = Array.make rule.variables (Term.VDef (Term.erased, [])) in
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
            Term.tick st;
            (* Arguments are evaluated eagerly, so a rule whose right-hand
               side applies its own head can recurse without bound where
               Agda's lazy reduction stops; the depth bound catches it. *)
            Term.enter st;
            let env =
              Array.fold_left
                (fun env value -> { Term.operand_raw = value } :: env)
                [] bound
            in

            let value = apply_all st (eval st env rule.rhs) remaining in
            let value =
              if st.Term.rewriting.constructor_heads then force st value
              else value
            in
            st.depth <- st.depth - 1;
            value
        | Unmatched, _ -> try_rewrite st arguments count stuck blocker rest
        | Undecided, _ -> try_rewrite st arguments count stuck blocker []
        | Waiting waiting, _ ->
            try_rewrite st arguments count stuck
              (if blocker = Term.rigid then waiting else blocker)
              rest)

(* Agda's [match] of a non-linear pattern against a term: the term is
   reduced as far as the pattern needs. A value of a record type with eta
   is compared by its fields. *)
and match_rewrite st bound pattern value =
  match pattern with
  | Term.Rewrite_variable level ->
      bound.(level) <- value;
      Matched
  | Term.Rewrite_repeat (level, first_order) ->
      same_value st first_order bound.(level) value
  | Term.Rewrite_literal literal -> match_literal st literal value
  | Term.Rewrite_application (head, patterns) ->
      Term.tick st;
      Term.enter st;
      let outcome =
        match force st value with
        | (Term.VDef (other, spine) | Term.VBlocked (other, spine, _))
          when other = head ->
            let rec applied arguments = function
              | [] -> Some arguments
              | Term.EApp argument :: rest ->
                  let argument = force_operand st argument in
                  applied (argument :: arguments) rest
              | Term.EProj _ :: _ -> None
            in
            match_all st bound patterns (applied [] spine)
        | Term.VCon (constructor, fields) when constructor = head ->
            match_all st bound patterns (Some (rev_values st fields []))
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.Term.nat_zero && st.nat_zero >= 0 ->
            if Term.natural_zero number then
              match_all st bound patterns (Some [])
            else Unmatched
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
          when head = st.nat_suc && st.nat_suc >= 0 ->
            if not (Term.natural_zero number) then
              match_all st bound patterns
                (Some [ Term.VLit (Term.natural_pred number) ])
            else Unmatched
        | forced -> (
            match st.globals.(head).Term.definition with
            | Term.Constructor { Term.datatype; _ }
              when Term.eta_record st datatype ->
                let info = Term.datatype_info st datatype in
                let fields =
                  Array.to_list
                    (Array.mapi
                       (fun field projection ->
                         if Term.irrelevant_field info field then
                           Term.VDef (Term.erased, [])
                         else project st forced field projection)
                       info.Term.projections)
                in
                match_all st bound patterns (Some fields)
            | _ -> (
                match forced with
                | Term.VFlex (meta, _) -> Waiting meta
                | Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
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
    Term.tick st;
    Term.enter st;
    let datatype_constructor constructor =
      not
        (Term.eta_record st (Term.constructor_info st constructor).Term.datatype)
    in
    (* A head that no rule or clause can change. *)
    let settled = function
      | Term.VRigid (variable, _) -> Some (-variable - 1)
      | Term.VDef (id, _)
        when st.Term.globals.(id).Term.definition = Term.Axiom
             && Term.rewrite_rules_for st id = [] ->
          Some id
      | Term.VCon (constructor, _) when datatype_constructor constructor ->
          Some constructor
      | _ -> None
    in
    (* Two applications of one head differ when their arguments do, if the
       head cannot compute and their type has no eta. *)
    let rec spines certain left right =
      match (left, right) with
      | [], [] -> Matched
      | Term.EApp left :: lefts, Term.EApp right :: rights -> (
          let left = force_operand st left in
          let right = force_operand st right in
          match same_value st false left right with
          | Matched -> spines certain lefts rights
          | Unmatched when not certain -> Undecided
          | outcome -> outcome)
      | Term.EProj (field, left) :: lefts, Term.EProj (other, right) :: rights
        when field = other && left = right ->
          spines certain lefts rights
      | _ -> if certain then Unmatched else Undecided
    in
    let rec fields first_order left right =
      match (left, right) with
      | left :: lefts, right :: rights -> (
          let left = force_operand st left in
          let right = force_operand st right in
          match same_value st first_order left right with
          | Matched -> fields first_order lefts rights
          | outcome -> outcome)
      | _ -> Matched
    in
    let outcome =
      match (force st left, force st right) with
      | Term.VFlex (meta, _), _ | _, Term.VFlex (meta, _) -> Waiting meta
      | Term.VBlocked (_, _, blocker), _
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      | _, Term.VBlocked (_, _, blocker)
        when blocker <> Term.rigid && not (Term.is_undefined blocker) ->
          Waiting blocker
      | Term.VLit left, Term.VLit right ->
          if Term.equal_literals left right then Matched else Unmatched
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number),
          Term.VCon (constructor, [ predecessor ]) )
      | ( Term.VCon (constructor, [ predecessor ]),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) )
        when constructor = st.nat_suc ->
          let predecessor = force_operand st predecessor in
          if Term.natural_zero number then Unmatched
          else
            same_value st true
              (Term.VLit (Term.natural_pred number))
              predecessor
      (* Distinct constructors at one type belong to a datatype, since a
         record has one. *)
      | Term.VCon (left, lefts), Term.VCon (right, rights) ->
          if left <> right then Unmatched
          else fields (left = st.nat_suc) lefts rights
      (* A record with eta: compare the fields with the other side's
         projections, as conversion does. *)
      | Term.VCon (constructor, values), other
      | other, Term.VCon (constructor, values)
        when not (datatype_constructor constructor) ->
          let info =
            Term.datatype_info st
              (Term.constructor_info st constructor).Term.datatype
          in
          (* Irrelevant fields are convertible. *)
          let rec go field = function
            | [] -> Matched
            | _ :: values when Term.irrelevant_field info field ->
                go (field + 1) values
            | value :: values -> (
                let value = force_operand st value in
                match
                  same_value st false value
                    (project st other field info.Term.projections.(field))
                with
                | Matched -> go (field + 1) values
                | outcome -> outcome)
          in
          go 0 (List.rev values)
      | (Term.VRigid (left, lefts) as head), Term.VRigid (right, rights)
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | ( ((Term.VDef (left, lefts) | Term.VBlocked (left, lefts, _)) as head),
          (Term.VDef (right, rights) | Term.VBlocked (right, rights, _)) )
        when left = right ->
          spines (first_order && settled head <> None) lefts rights
      | Term.VLit _, other | other, Term.VLit _ -> (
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
  Term.tick st;
  match (literal, force st value) with
  | _, Term.VLit other ->
      if Term.equal_literals literal other then Matched else Unmatched
  | ( ((Term.Nat _ | Term.Wide_nat _) as number),
      Term.VCon (constructor, [ predecessor ]) )
    when constructor = st.Term.nat_suc && st.nat_suc >= 0 ->
      let predecessor = force_operand st predecessor in
      if Term.natural_zero number then Unmatched
      else match_literal st (Term.natural_pred number) predecessor
  | _, Term.VFlex (meta, _) -> Waiting meta
  | _, Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
      Waiting blocker
  | _ -> Unmatched

and apply_strict st id strict arguments =
  match arguments with
  | _ :: _ :: _ :: _ :: input :: continuation :: rest ->
      Term.tick st;
      Term.enter st;
      let input = force st input in
      let blocker =
        match input with
        | Term.VCall _ | Term.VField_transport _ -> assert false
        | Term.VFlex (meta, _) -> Some meta
        | Term.VBlocked (_, _, blocker) -> Some blocker
        | Term.VDef (head, _) -> (
            match (Term.global st head).Term.definition with
            | Term.Datatype _ -> None
            | _ when head = Term.erased -> None
            | _ -> Some Term.rigid)
        | Term.VRigid _ -> Some Term.rigid
        | Term.VCon _ | Term.VLam _ | Term.VPi _ | Term.VSort _ | Term.VLit _
        | Term.VLevel _ ->
            None
      in
      let result =
        match blocker with
        | Some blocker -> Term.VBlocked (id, Term.spine_of arguments, blocker)
        | None ->
            let result =
              match strict with
              | Term.Force -> apply st continuation input
              | Term.Force_lemma refl -> Term.VCon (refl, [])
            in
            apply_all st result rest
      in
      st.Term.depth <- st.depth - 1;
      result
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_text st id operation arguments =
  let blocked first second =
    let blocker = function
      | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) -> meta
      | _ -> Term.rigid
    in
    let first = blocker first in
    Term.VBlocked
      ( id,
        Term.spine_of arguments,
        if first = Term.rigid then blocker second else first )
  in
  let boolean value =
    Term.VCon ((if value then st.Term.bool_true else st.bool_false), [])
  in
  Term.tick st;
  match (operation, arguments) with
  | ( ( Term.Char_to_nat | Term.Nat_to_char | Term.Char_property _
      | Term.Char_upper | Term.Char_lower | Term.Show_char | Term.Show_string
      | Term.String_to_list _ | Term.String_from_list _ | Term.String_uncons _
      | Term.Show_nat | Term.Show_int _ ),
      [ input ] ) -> (
      let input = force st input in
      match (operation, input) with
      | Term.Char_to_nat, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Nat scalar)
      | Term.Nat_to_char, Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        ->
          let scalar =
            match number with
            | Term.Nat n -> n mod 0x110000
            | _ -> (
                match Term.natural_div_mod number (Term.Nat 0x10ffff) with
                | _, Term.Nat n -> n
                | _ -> raise (Term.Internal "character remainder"))
          in
          Term.VLit
            (Term.Character
               (if scalar >= 0xd800 && scalar <= 0xdfff then 0xfffd else scalar))
      | Term.Show_nat, Term.VLit (Term.Nat number) ->
          Term.VLit (Term.text (string_of_int number))
      | Term.Show_nat, Term.VLit (Term.Wide_nat number) ->
          Term.VLit (Term.text (Term.Wide.to_string number))
      | Term.Char_property property, Term.VLit (Term.Character scalar) ->
          boolean (character_property property scalar)
      | Term.Char_upper, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Character (Unicode.to_upper scalar))
      | Term.Char_lower, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.Character (Unicode.to_lower scalar))
      | Term.Show_char, Term.VLit (Term.Character scalar) ->
          Term.VLit (Term.text (display_character scalar))
      | Term.Show_string, Term.VLit (Term.Text (bytes, start)) ->
          Term.VLit (Term.text (display_string st bytes ~start))
      | Term.String_to_list constructors, Term.VLit (Term.Text (bytes, start))
        ->
          string_to_list st constructors bytes ~start
      | Term.String_from_list constructors, value -> (
          match string_from_list st constructors value with
          | Ok bytes -> Term.VLit (Term.text bytes)
          | Error stuck -> blocked stuck stuck)
      | Term.String_uncons { Term.nothing; _ }, Term.VLit (Term.Text ("", _)) ->
          Term.VCon (nothing, [])
      | ( Term.String_uncons { Term.just; Term.pair; _ },
          Term.VLit (Term.Text (bytes, start)) ) ->
          let head = Utf8.decode bytes ~offset:start in
          if head.#scalar < 0 then
            raise (Term.Internal "invalid UTF-8 in a checked string");
          let start = start + head.#width in
          let suffix = String.length bytes - start in
          let tail =
            if start >= suffix then (
              Term.charge st suffix;
              Term.text (String.sub bytes start suffix))
            else Term.Text (bytes, start)
          in
          let tail = Term.VLit tail in
          Term.VCon
            ( just,
              [
                {
                  Term.operand_raw =
                    Term.VCon
                      ( pair,
                        [
                          { Term.operand_raw = tail };
                          {
                            Term.operand_raw =
                              Term.VLit (Term.Character head.#scalar);
                          };
                        ] );
                };
              ] )
      | ( Term.Show_int { positive; negative },
          Term.VCon (constructor, [ magnitude ]) )
        when constructor = positive || constructor = negative -> (
          let magnitude = force_operand st magnitude in
          match force st magnitude with
          | Term.VLit (Term.Nat number) ->
              let value =
                if constructor = positive then number else -1 - number
              in
              Term.VLit (Term.text (string_of_int value))
          | Term.VLit (Term.Wide_nat number) ->
              let value =
                if constructor = positive then Term.Wide.to_string number
                else
                  "-"
                  ^ Term.Wide.to_string
                      (Term.widen
                         (Term.natural_result (Term.Wide.add number Term.one)))
              in
              Term.VLit (Term.text value)
          | magnitude -> blocked magnitude magnitude)
      | _ -> blocked input input)
  | (Term.Char_equal | Term.String_append | Term.String_equal), [ left; right ]
    -> (
      let left = force st left and right = force st right in
      match (operation, left, right) with
      | ( Term.Char_equal,
          Term.VLit (Term.Character left),
          Term.VLit (Term.Character right) ) ->
          boolean (left = right)
      | ( Term.String_append,
          Term.VLit (Term.Text ("", _)),
          (Term.VLit (Term.Text _) as right) ) ->
          right
      | ( Term.String_append,
          (Term.VLit (Term.Text _) as left),
          Term.VLit (Term.Text ("", _)) ) ->
          left
      | ( Term.String_append,
          Term.VLit (Term.Text (left, left_start)),
          Term.VLit (Term.Text (right, right_start)) ) ->
          let size = String.length left - left_start in
          let added = String.length right - right_start in
          if added > Sys.max_string_length - size then
            raise (Term.Resource_exhausted Term.Literal);
          Term.charge st (size + added);
          let joined =
            if left_start = 0 && right_start = 0 then left ^ right
            else
              let output = Bytes.create (size + added) in
              Bytes.blit_string left left_start output 0 size;
              Bytes.blit_string right right_start output size added;
              Bytes.unsafe_to_string output
          in
          Term.VLit (Term.text joined)
      | ( Term.String_equal,
          Term.VLit (Term.Text (left, left_start)),
          Term.VLit (Term.Text (right, right_start)) ) ->
          let size = String.length left - left_start in
          if left == right && left_start = right_start then boolean true
          else if size <> String.length right - right_start then boolean false
          else (
            Term.charge st size;
            boolean (Term.equal_text left left_start right right_start))
      | _ -> blocked left right)
  | _ -> Term.VDef (id, Term.spine_of arguments)

(* Agda qualifies the constructor of a datatype by the datatype, whose module
   holds it. A record's constructor belongs to the enclosing module. *)
and qualified_name st id =
  let name = (Term.global st id).Term.name in
  match (Term.global st id).Term.definition with
  | Term.Constructor { Term.datatype; _ }
    when match (Term.global st datatype).Term.definition with
         | Term.Datatype { Term.record; _ } -> not record
         | _ -> false ->
      let parts = String.split_on_char '.' name in
      (Term.global st datatype).Term.name ^ "."
      ^ List.nth parts (List.length parts - 1)
  | _ -> name

(* Name comparison uses definition and copy identities. Showing a name
   uses the spelling of the declaration or its copy. *)
and apply_name st id operation arguments =
  let blocked value =
    let blocker =
      match value with
      | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) -> meta
      | _ -> Term.rigid
    in
    Term.VBlocked (id, Term.spine_of arguments, blocker)
  in
  match (operation, arguments) with
  | Term.Show_name, [ name ] -> (
      Term.tick st;
      match force st name with
      | Term.VLit
          (Term.Name (Term.Defined_name name | Term.Refixed_name (name, _))) ->
          Term.VLit (Term.text (qualified_name st name))
      | Term.VLit (Term.Name (Term.Copied_name { spelling; _ })) ->
          Term.VLit (Term.text spelling)
      | name -> blocked name)
  | Term.Name_fixity kit, [ name ] -> (
      Term.tick st;
      match force st name with
      | Term.VLit (Term.Name name) ->
          let fixity =
            match name with
            | Term.Refixed_name (_, fixity)
            | Term.Copied_name { refixed = Some fixity; _ } ->
                Some fixity
            | Term.Defined_name id | Term.Copied_name { target = id; _ } ->
                st.Term.globals.(id).Term.declared_fixity
          in
          let associativity, precedence =
            match fixity with
            | None -> (kit.non_assoc, Term.VCon (kit.unrelated, []))
            | Some (assoc, level) ->
                let constructor =
                  match assoc with
                  | Term.Left_assoc -> kit.left_assoc
                  | Term.Right_assoc -> kit.right_assoc
                  | Term.Non_assoc -> kit.non_assoc
                in
                ( constructor,
                  Term.VCon
                    ( kit.related,
                      [ { Term.operand_raw = Term.VLit (Term.Float level) } ] )
                )
          in
          Term.VCon
            ( kit.make,
              [
                { Term.operand_raw = precedence };
                { Term.operand_raw = Term.VCon (associativity, []) };
              ] )
      | value -> blocked value)
  | (Term.Name_equal | Term.Name_less), [ left; right ] -> (
      Term.tick st;
      match (force st left, force st right) with
      | Term.VLit (Term.Name left), Term.VLit (Term.Name right) ->
          let order = Term.compare_names left right in
          let value =
            if operation = Term.Name_equal then order = 0 else order < 0
          in
          Term.VCon ((if value then st.bool_true else st.bool_false), [])
      | Term.VLit (Term.Name _), other | other, _ -> blocked other)
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_float st id operation arguments =
  let result x = Term.VLit (Term.Float x) in
  let boolean b =
    Term.VCon ((if b then st.Term.bool_true else st.bool_false), [])
  in
  let nothing ids = Term.VCon (ids.Term.none, []) in
  let just ids value =
    Term.VCon (ids.Term.some, [ { Term.operand_raw = value } ])
  in
  let blocked value = blocked_primitive id arguments value in
  let integer ids value consume =
    match force st value with
    | Term.VCon (con, [ payload ]) when con = ids.Term.pos || con = ids.negsuc
      -> (
        let payload = force_operand st payload in
        match force st payload with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
            consume (con = ids.negsuc) n
        | value -> blocked value)
    | value -> blocked value
  in
  Term.tick st;
  match (operation, arguments) with
  | Term.Float_from_nat, [ input ] -> (
      match force st input with
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
          result (natural_float n)
      | other -> blocked other)
  | Term.Float_from_int ids, [ input ] ->
      integer ids input (fun negative n -> result (integer_float negative n))
  | Term.Float_encode (ids, optional), [ mantissa; exponent ] ->
      integer ids mantissa (fun neg_m m ->
          integer ids exponent (fun neg_e e ->
              match (m, e) with
              | Term.Nat m, Term.Nat e ->
                  let m = if neg_m then -1 - m else m in
                  let e = if neg_e then -1 - e else e in
                  if
                    m < -9007199254740991 || m > 9007199254740991 || e < -1075
                    || e > 971
                  then nothing optional
                  else just optional (result (ldexp (float_of_int m) e))
              | _ -> nothing optional))
  | Term.Float_binary operation, [ a; b ] -> (
      match force st a with
      | Term.VLit (Term.Float x) -> (
          match force st b with
          | Term.VLit (Term.Float y) -> (
              match operation with
              | Term.Pow -> result (Float.pow x y)
              | Term.Atan2 -> result (haskell_atan2 x y))
          | other -> blocked other)
      | other -> blocked other)
  | Term.Float_function operation, [ input ] -> (
      match force st input with
      | Term.VLit (Term.Float x) ->
          result
            (match operation with
            | Term.Exp -> Float.exp x
            | Term.Log -> Float.log x
            | Term.Sin -> Float.sin x
            | Term.Cos -> Float.cos x
            | Term.Tan -> Float.tan x
            | Term.Asin -> Float.asin x
            | Term.Acos -> Float.acos x
            | Term.Atan -> Float.atan x
            | Term.Sinh -> Float.sinh x
            | Term.Cosh -> Float.cosh x
            | Term.Tanh -> Float.tanh x
            | Term.Asinh -> Stdlib.Float.asinh x
            | Term.Acosh -> Stdlib.Float.acosh x
            | Term.Atanh -> Stdlib.Float.atanh x)
      | other -> blocked other)
  | ( ( Term.Float_equal | Term.Float_less | Term.Float_le | Term.Float_add
      | Term.Float_sub | Term.Float_mul | Term.Float_div ),
      [ a; b ] ) -> (
      match force st a with
      | Term.VLit (Term.Float x) -> (
          match force st b with
          | Term.VLit (Term.Float y) -> (
              match operation with
              | Term.Float_equal -> boolean (x = y)
              | Term.Float_less -> boolean (x < y)
              | Term.Float_le -> boolean (x <= y)
              | Term.Float_add -> result (x +. y)
              | Term.Float_sub -> result (x -. y)
              | Term.Float_mul -> result (x *. y)
              | Term.Float_div -> result (x /. y)
              | _ -> raise (Term.Internal "binary float primitive"))
          | other -> blocked other)
      | other -> blocked other)
  | ( ( Term.Float_infinite | Term.Float_nan | Term.Float_negative_zero
      | Term.Float_safe_integer | Term.Float_negate | Term.Float_sqrt
      | Term.Float_to_word _ | Term.Float_round _ | Term.Float_decode _
      | Term.Float_to_ratio _ ),
      [ input ] ) -> (
      match force st input with
      | Term.VLit (Term.Float x) -> (
          match operation with
          | Term.Float_infinite -> boolean (Float.is_infinite x)
          | Term.Float_nan -> boolean (Float.is_nan x)
          | Term.Float_negative_zero -> boolean (x = 0. && Float.sign_bit x)
          | Term.Float_safe_integer ->
              boolean (abs_float x < 0x1p53 && Float.is_integer x)
          | Term.Float_negate -> result (-.x)
          | Term.Float_sqrt -> result (sqrt x)
          | Term.Float_to_word optional ->
              if Float.is_nan x then nothing optional
              else
                let bits = Int64.bits_of_float x in
                let high = Int64.to_int (Int64.shift_right_logical bits 32) in
                let low = Int64.to_int bits land 0xffff_ffff in
                just optional (Term.VLit (Term.Word { high; low }))
          | Term.Float_round (mode, ids, optional) ->
              if Float.is_finite x then
                just optional (integral_float ids (rounded_float mode x))
              else nothing optional
          | Term.Float_to_ratio (ids, pair) -> float_ratio ids pair x
          | Term.Float_decode (ids, optional, pair) ->
              if not (Float.is_finite x) then nothing optional
                (* The pinned normalizer divides out factors of two until
                  odd. Neither signed zero reaches that stopping point. *)
              else if x = 0. then raise (Term.Resource_exhausted Term.Steps)
              else
                let n, e = decode_float x in
                just optional
                  (Term.VCon
                     ( pair,
                       [
                         { Term.operand_raw = integer_value ids e };
                         { Term.operand_raw = integer_value ids n };
                       ] ))
          | _ -> raise (Term.Internal "unary float primitive"))
      | other -> blocked other)
  | _ -> Term.VDef (id, Term.spine_of arguments)

and apply_word st id operation arguments =
  match arguments with
  | [ input ] -> (
      Term.tick st;
      match (operation, force st input) with
      | Term.Word_from_nat, Term.VLit (Term.Nat number) ->
          if number < 0 then raise (Term.Resource_exhausted Term.Literal);
          Term.VLit
            (Term.Word { high = number lsr 32; low = number land 0xffff_ffff })
      | Term.Word_from_nat, Term.VLit (Term.Wide_nat number) ->
          let high, low = Term.Wide.low_word number in
          Term.VLit (Term.Word { high; low })
      | Term.Word_to_nat, Term.VLit (Term.Word { high; low }) ->
          if high > max_int lsr 32 then
            Term.VLit (Term.natural_of_wide (Term.Wide.of_word ~high ~low))
          else Term.VLit (Term.Nat ((high lsl 32) lor low))
      | _, input -> blocked_primitive id arguments input)
  | _ -> Term.VDef (id, Term.spine_of arguments)

(* The primitive compares untyped normal forms. Restrict comparison to
   data and bare variables, even under constructors. In particular neither
   normalizing a lambda body nor typed eta conversion is sound here (0664). *)
and erase_endpoints st left right =
  Term.tick st;
  Term.enter st;
  let rec fields left right =
    match (left, right) with
    | [], [] -> Matched
    | x :: xs, y :: ys -> (
        let x = force_operand st x in
        let y = force_operand st y in
        match erase_endpoints st x y with
        | Matched -> fields xs ys
        | outcome -> outcome)
    | _ -> Unmatched
  in
  let result =
    match (force st left, force st right) with
    | Term.VFlex (meta, _), _ | _, Term.VFlex (meta, _) -> Waiting meta
    | Term.VBlocked (_, _, blocker), _ when blocker <> Term.rigid ->
        Waiting blocker
    | _, Term.VBlocked (_, _, blocker) when blocker <> Term.rigid ->
        Waiting blocker
    | Term.VLit x, Term.VLit y ->
        (match x with
        | Term.Text (bytes, start) ->
            Term.charge st (String.length bytes - start)
        | _ -> ());
        if Term.equal_literals x y then Matched else Unmatched
    | Term.VRigid (x, []), Term.VRigid (y, []) when x = y -> Matched
    | Term.VCon (x, xs), Term.VCon (y, ys) when x = y -> fields xs ys
    | _ -> Undecided
  in
  st.Term.depth <- st.depth - 1;
  result

and apply_injective st id refl arguments =
  match arguments with
  | [ _; _; proof ] -> (
      Term.tick st;
      match force st proof with
      | Term.VCon (constructor, []) when constructor = refl ->
          Term.VCon (refl, [])
      | proof -> blocked_primitive id arguments proof)
  | _ -> Term.VDef (id, Term.spine_of arguments)

(* Agda's reduction of the De Morgan operations on the interval. A
   connection returns its absorbing element, or its other argument, when one
   argument is an endpoint. Negation swaps the endpoints, cancels a negation,
   and moves inwards through the connections by De Morgan's laws. Anything
   else stays an application, and conversion compares those by their
   disjunctive normal forms. *)
and interval_connection st id primitive left right arguments =
  Term.tick st;
  (* The unit of the connection and its absorbing element. *)
  let unit =
    if primitive = Term.Interval_min then Term.Interval_one
    else Term.Interval_zero
  in
  let left = force st left in
  match interval_endpoint st left with
  | Some endpoint -> if endpoint = unit then right else left
  | None -> (
      let right = force st right in
      match interval_endpoint st right with
      | Some endpoint -> if endpoint = unit then left else right
      | None -> interval_stuck id arguments [ left; right ])

and interval_negation st id names operand arguments =
  Term.tick st;
  let negate operand = apply_global st id [ operand ] in
  let operand = force st operand in
  match interval_view st operand with
  | Interval_endpoint Term.Interval_zero -> Term.VDef (names.Term.one, [])
  | Interval_endpoint _ -> Term.VDef (names.zero, [])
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
  | Term.VLam (_, closure) -> (
      let size = rigid_bound st line in
      let body = instantiate st closure (Term.VRigid (size, [])) in
      match uniform_face st names size body with
      | Some result -> result
      | None -> interval_stuck id arguments [ force st body ])
  | line -> interval_stuck id arguments [ line ]

and uniform_face st names size body =
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let rec visit value =
    Term.tick st;
    Term.enter st;
    let value = force st value in
    let result =
      match interval_view st value with
      | Interval_meet (x, y) -> combine names.endpoints.min x y
      | Interval_join (x, y) -> combine names.endpoints.max x y
      | Interval_complement (Term.VRigid (slot, [])) when slot = size ->
          Some zero
      | _ -> (
          match value with
          | Term.VRigid (slot, []) when slot = size -> Some zero
          | _ -> if rigid_bound st value <= size then Some value else None)
    in
    st.Term.depth <- st.depth - 1;
    result
  and combine op x y =
    match visit x with
    | None -> None
    | Some x -> Option.map (fun y -> apply_global st op [ x; y ]) (visit y)
  in
  visit body

(* A projection body returns before its field takes any surplus arguments. *)
and project_field_call st record field projection =
  Term.enter st;
  Term.tick st;
  let value = project st record field projection in
  st.depth <- st.depth - 1;
  value

(* On the glue face the equivalence maps the partial type to the base. *)
and glue_image st equiv_fun la lt base family equiv element =
  let at side = apply st side (Term.VDef (Term.erased, [])) in
  apply_global st equiv_fun [ lt; la; at family; base; at equiv; element ]

(* On the total face a universe composition reduces to its final type.
   Both unglueU and the glueU boundary check transport back to the base. *)
and transport_back st names transport level family element =
  transport_side st names transport ~reverse:true level family element

and transport_side st names transport ~reverse level family element =
  let level_line =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = [ { Term.operand_raw = level } ]; Term.body = Term.Var 1 }
      )
  in
  let point =
    if reverse then Term.App (Term.Def names.Term.negation, Term.Var 0)
    else Term.Var 0
  in
  let family_line =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = [ { Term.operand_raw = family } ];
          Term.body =
            Term.App (Term.App (Term.Var 1, point), Term.Def Term.erased);
        } )
  in
  apply_global st transport
    [ level_line; family_line; Term.VDef (names.endpoints.zero, []); element ]

(* [primSubOut] of an element of [Sub A φ u] is [u] applied to a proof where
   [φ] is [i1], and [x] for [inS x], as upstream [primSubOut'] reduces. *)
and sub_out st id inclusion face partial element rest arguments =
  Term.tick st;
  let face = force st face in
  match interval_endpoint st face with
  | Some Term.Interval_one ->
      apply_all st (apply st partial (Term.VDef (Term.erased, []))) rest
  | _ -> (
      match force st element with
      | Term.VDef (head, [ Term.EApp inner; _; _; _ ]) when head = inclusion ->
          let inner = force_operand st inner in
          apply_all st inner rest
      | element -> interval_stuck id arguments [ face; element ])

(* A path applied at an endpoint is that endpoint of its type. A path
   lambda, or a function defined by interval clauses, is applied. Any other
   path is neutral, and the application keeps the endpoints for later. *)
and path_apply st id left right path point rest arguments =
  Term.tick st;
  let point = force st point in
  match interval_endpoint st point with
  | Some Term.Interval_zero -> apply_all st left rest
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
          | Term.VCon _, level :: family :: _ ->
              interval_stuck id
                (level :: family :: left :: right :: path :: point :: rest)
                [ point; path ]
          | _ -> interval_stuck id arguments [ point; path ])
      | Null -> interval_stuck id arguments [ point; path ])

and path_transport_ready st names =
  st.Term.faces.path_elim >= 0
  && st.faces.union >= 0 && st.faces.hcomp >= 0
  &&
  match st.globals.(st.faces.hcomp).Term.definition with
  | Term.Primitive (Term.Kan (Term.Homogeneous_composition, other)) ->
      names = other
  | _ -> false

and path_transport st head spine =
  match (st.Term.globals.(head).Term.definition, spine) with
  | ( Term.Primitive (Term.Kan (Term.Transport, names)),
      [ Term.EApp _; Term.EApp _; Term.EApp family; Term.EApp _ ] )
    when path_transport_ready st names -> (
      let family = force_operand st family in
      match force st family with
      | Term.VLam _ as family -> (
          let #(_, line) = open_record_line st family in
          match line with Term.VDef (p, _) -> p = st.faces.path | _ -> false)
      | _ -> false)
  | _ -> false

and path_body st path point =
  match path with
  | Term.VLam (_, closure) -> This (instantiate st closure point)
  | Term.VDef (head, _) when awaits_arguments st head ->
      This (apply st path point)
  (* Keep Kan operations under the path eliminator until conversion needs
     its value. The eliminator stores both endpoints and the interior
     coordinate. [Unify.path_unfold] applies the operation at that point. *)
  | _ -> Null

and awaits_arguments st id =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some _; _ } -> true
  | _ -> false

(* [primPOr i j u v] is [u] where [i] is [i1] or [j] is [i0], and [v] where
   [i] is [i0] or [j] is [i1], as upstream [primPOr] reduces. *)
and partial_union st id left_face right_face left right rest arguments =
  Term.tick st;
  let left_face = force st left_face in
  match interval_endpoint st left_face with
  | Some Term.Interval_one -> apply_all st left rest
  | Some _ -> apply_all st right rest
  | None -> (
      let right_face = force st right_face in
      match interval_endpoint st right_face with
      | Some Term.Interval_one -> apply_all st right rest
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
     parameter field can move along its own line. At fixed parameters, a
     recursive middle field can supply the filler for a final field. Two
     independent fields may follow direct parameters or an unchanged
     recursive application;
   - a function type, whose domain is the interval or a type known to be
     in a universe, transports an argument [u] backwards along the domain
     and the result forwards along the codomain.
   - Glue on the endpoint faces at extent zero transports through
     the source equivalence, the base line and the inverse target.
   - A composition in Set on the same faces traverses its three edges.
   Every other line keeps the application stuck. *)
and transport st id names level family face base rest arguments =
  with_line_bounds st (fun () ->
      reduce_transport st id names level family face base rest arguments)

and reduce_transport st id names level family face base rest arguments =
  Term.tick st;
  let face = force st face in
  let stuck line = interval_stuck id arguments [ face; line ] in
  match interval_endpoint st face with
  | Some Term.Interval_one -> apply_all st base rest
  | _ -> (
      let source = force st family in
      match projected_family st (interior_family st source) with
      | family
        when st.operand_capture = None
             && (not (rewriting_active st))
             && applied_record_family st family ->
          stuck family
      | family
        when match family with
             | Term.VLam _ -> true
             | Term.VDef (head, _) -> awaits_arguments st head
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
            | Term.VDef
                ( elim,
                  [
                    Term.EProj (field, projection);
                    Term.EApp point;
                    Term.EApp path;
                    Term.EApp _;
                    Term.EApp _;
                    Term.EApp _;
                    Term.EApp _;
                  ] )
              when elim >= 0
                   && elim = st.Term.faces.path_elim
                   && st.operand_capture = None
                   && (not (rewriting_active st))
                   && interval_endpoint st face = Some Term.Interval_zero
                   &&
                   match force_operand st path with
                   | Term.VDef (head, spine) ->
                       head >= 0 && path_transport st head spine
                   | _ -> false ->
                let point = force_operand st point in
                let path = force_operand st path in
                Term.enter st;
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
            when interval_endpoint st face = Some Term.Interval_zero ->
              Term.enter st;
              let result =
                transport_glue st id names size kit family la lt a side equiv
                  base
              in
              st.depth <- st.depth - 1;
              apply_all st result rest
          | `Universe (la, sides, a)
            when interval_endpoint st face = Some Term.Interval_zero ->
              Term.enter st;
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
                       binder.Term.transport_levels face base domain codomain
                       argument)
                    rest
              | [] ->
                  (* Upstream keeps the transport of a function unreduced
                     until it is applied, and its type-directed conversion
                     applies it to a fresh variable. agx's conversion is
                     untyped, so the transport is a lambda that applies it. *)
                  Term.VLam
                    ( binder,
                      {
                        Term.env =
                          [
                            {
                              Term.operand_raw =
                                Term.VDef (id, Term.spine_of arguments);
                            };
                          ];
                        Term.body = Term.App (Term.Var 1, Term.Var 0);
                      } ))
          | `Data (head, parameters) -> (
              match force st base with
              | Term.VCon (constructor, fields) as base -> (
                  match
                    transport_constructor st id names size face source head
                      parameters constructor fields
                  with
                  | `Base -> apply_all st base rest
                  | `Moved value -> apply_all st value rest
                  | `Stuck reason -> stuck reason)
              | Term.VDef
                  ( comp,
                    [
                      Term.EApp bottom;
                      Term.EApp walls;
                      Term.EApp extent;
                      Term.EApp carrier;
                      Term.EApp _;
                    ] )
                when rest = [] && comp >= 0 && comp = st.faces.hcomp
                     && id = st.faces.transport && st.operand_capture = None
                     && (not (rewriting_active st))
                     && path_transport_ready st names
                     && (not (Term.global st comp).sealed)
                     && (not (Term.global st id).sealed)
                     && interval_endpoint st face = Some Term.Interval_zero
                     && is_hit_box st head carrier extent ->
                  transport_box st id comp names level family face
                    (force_operand st extent) (force_operand st walls)
                    (force_operand st bottom)
              | other -> stuck other)
          | `Stuck when rest = [] -> (
              match line with
              | Term.VDef
                  ( head,
                    [
                      Term.EApp equiv;
                      Term.EApp side;
                      Term.EApp phi;
                      Term.EApp a;
                      Term.EApp lt;
                      Term.EApp la;
                    ] )
                when head >= 0 -> (
                  let equiv = force_operand st equiv in
                  let side = force_operand st side in
                  let phi = force_operand st phi in
                  let a = force_operand st a in
                  let lt = force_operand st lt in
                  let la = force_operand st la in
                  match st.globals.(head).definition with
                  | Term.Primitive (Term.Kan (Term.Glue_type kit, other))
                    when other = names && st.operand_capture = None
                         && (not (rewriting_active st))
                         && path_transport_ready st names -> (
                      Term.enter st;
                      let result =
                        transport_uniform_glue st names size kit la lt a phi
                          side equiv face base
                      in
                      st.depth <- st.depth - 1;
                      match result with Some v -> v | None -> stuck line)
                  | _ -> stuck line)
              | _ -> stuck line)
          | `Stuck when rest <> [] && path_transport_ready st names -> (
              match (line, rest) with
              | ( Term.VDef
                    ( p,
                      [
                        Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp _;
                      ] ),
                  j :: rest )
                when p = st.faces.path ->
                  let y = force_operand st y in
                  let x = force_operand st x in
                  let family = force_operand st family in
                  transport_path st id names size level family x y face base j
                    rest
              | _ -> stuck line)
          | `Stuck -> stuck line)
      | family -> stuck family)

(* Keep this rule to one wall over a unary type parameter, optionally
   preceded by its universe level. More general extents would require
   comparing mapped systems on their faces for applied carriers. *)
and is_hit_box st data carrier extent =
  let rec path n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        path (n - 1) body
    | Term.App (Term.App (Term.App (Term.App (Term.Def p, _), _), _), _) ->
        n = 0 && p = st.Term.faces.path
    | _ -> false
  in
  let info = Term.datatype_info st data in
  let coordinates = function
    | Term.VRigid (_, []) -> true
    | v -> (
        match interval_view st v with
        | Interval_complement (Term.VRigid (_, [])) -> true
        | _ -> false)
  in
  let unary =
    match (Term.global st data).type_ with
    | Term.Pi (_, Term.Sort (Term.Universe _), Term.Sort (Term.Universe _)) ->
        true
    | Term.Pi
        ( _,
          Term.Def l,
          Term.Pi (_, Term.Sort (Term.Universe _), Term.Sort (Term.Universe _))
        ) ->
        l = Term.level_type
    | _ -> false
  in
  match force st (force_operand st carrier) with
  | Term.VDef (head, params)
    when head = data && unary
         && Array.length info.constructors = 2
         && List.compare_length_with params info.parameters = 0
         && coordinates (force st (force_operand st extent)) ->
      let point = info.constructors.(0) and edge = info.constructors.(1) in
      let con = Term.constructor_info st edge in
      let n = con.parameters + con.fields in
      (Term.constructor_info st point).fields = 1
      && (not (Term.global st point).sealed)
      && (not (Term.global st edge).sealed)
      && n <= 64
      && path n (Term.global st edge).type_
  | _ -> false

(* Agda's [compData] transports a box by mapping the same transport
   over its walls and base. Preserve the original composition extent. *)
and transport_box st id comp names level family face extent walls bottom =
  let b = Build.create () in
  let cap = Build.capture b in
  let move =
    Build.applied (Build.global id) [ cap level; cap family; cap face ]
  in
  let u = cap walls in
  let system =
    Build.lambda "j"
      (fun j ->
        Build.lambda ~irrelevant:true "o" (fun o -> move <@> (u <@> j <@> o)))
      0
  in
  let one = Term.VDef (names.Term.endpoints.one, []) in
  Term.enter st;
  let start = apply_global st id [ level; family; face; bottom ] in
  let result =
    apply_global st comp
      [
        apply st level one;
        apply st family one;
        extent;
        eval st (Build.environment b) system;
        start;
      ]
  in
  st.depth <- st.depth - 1;
  result

(* Agda's [doPathPKanOp] transports a dependent path by composing
   at the observed point j. Keep the original base on the transport
   face and follow the two endpoint lines on ~ j and j. *)
and transport_path st id names size level family x y face base j rest =
  Term.charge st size;
  let close = abstract_line st size in
  let b = Build.create () in
  let cap = Build.capture b in
  let x = cap (close x) and y = cap (close y) and family = cap (close family) in
  let j = cap j and phi = cap face and l = cap level and base = cap base in
  let zero = Build.global names.Term.endpoints.zero in
  let neg = Build.global names.negation <@> j in
  let join a c = Build.global names.endpoints.max <@> a <@> c in
  let ty i = family <@> i <@> j in
  let start =
    Build.applied
      (Build.global st.Term.faces.path_elim)
      [ l <@> zero; family <@> zero; x <@> zero; y <@> zero; base; j ]
  in
  let side v = Build.lambda ~irrelevant:true "o" (fun _ -> v) in
  let walls =
    Build.lambda "i" (fun i ->
        let combine a c u v =
          Build.applied
            (Build.global st.faces.union)
            [ l <@> i; a; c; side (ty i); u; v ]
        in
        combine phi (join neg j) (side start)
          (combine j neg (side (y <@> i)) (side (x <@> i))))
  in
  let env = Build.environment b in
  let run v = eval st env (v 0) in
  heterogeneous_composition st ~transport:id ~composition:st.faces.hcomp names
    level
    (run (Build.lambda "i" ty))
    (run (join phi (join neg j)))
    (run walls) (run start) rest

(* Upstream's [compData] transports a point constructor field by field.
   Instantiate only its parameters at the fresh point. Each field whose
   transport is the identity stays arbitrary when checking later domains. *)
and transport_constructor st id names size face source head parameters
    constructor fields =
  let info = Term.constructor_info st constructor in
  let entry = Term.global st constructor in
  (* A bare [λ i → D i] can eta-contract to [D], whose transport
     stays neutral. For nested fields, require a constant family,
     an explicit path elimination or a reversed coordinate. *)
  let explicit_line () =
    match source with
    | Term.VLam
        (_, { Term.body = Term.App (_, Term.App (Term.Def inv, Term.Var 0)); _ })
      ->
        inv >= 0 && inv = names.Term.negation
    | Term.VLam (_, closure) -> (
        match captured_path st closure.env closure.body with
        | This (Term.VLam _) -> true
        | _ -> not (mentions_parent st size (Term.VDef (head, parameters))))
    | _ -> false
  in
  (* Read direct parameter positions before substitution. Recover the
     field universe from its own arrow, or from the datatype result
     for an unchanged recursive application. *)
  let rec follow n type_ args =
    Term.tick st;
    match (force st type_, args) with
    | Term.VSort (Term.VUniverse level), [] when n = 0 ->
        Some (level, Term.VDef (head, parameters))
    | Term.VPi (_, sort, _), arg :: _ when n = 0 -> (
        match force st sort with
        | Term.VSort (Term.VUniverse level) -> Some (level, arg)
        | _ -> None)
    | Term.VPi (_, _, body), arg :: rest when n > 0 ->
        follow (n - 1) (instantiate st body arg) rest
    | _ -> None
  in
  let parameter index =
    if index < 0 || index >= info.Term.parameters then None
    else
      follow
        (info.parameters - index - 1)
        entry.Term.type_value
        (arguments_of st parameters)
  in
  let rec telescope n type_ =
    match type_ with
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        telescope (n - 1) body
    | _ -> type_
  in
  let move domain field =
    let moved level arg =
      Term.enter st;
      let moved = transport_field st id size face level arg field in
      st.Term.depth <- st.depth - 1;
      `Moved (Term.VCon (constructor, [ { Term.operand_raw = moved } ]))
    in
    match telescope info.parameters entry.type_ with
    | Term.Pi (_, Term.Var index, _) -> (
        match parameter index with
        | Some (level, arg) -> moved level arg
        | None -> `Stuck domain)
    | Term.Pi _
      when st.operand_capture = None
           && (not (rewriting_active st))
           && explicit_line () -> (
        (* Instantiate the nested datatype's own sort to obtain the level
           of this field, keeping the moving parameters in the line. *)
        match transport_line st names size domain with
        | `Data (owner, spine) when owner <> head -> (
            let args = arguments_of st spine in
            match
              follow (List.length args) (Term.global st owner).Term.type_value
                args
            with
            | Some (level, _) -> moved level domain
            | None -> `Stuck domain)
        | _ -> `Stuck domain)
    | _ -> `Stuck domain
  in
  (* In a product the second domain skips the first field. In a list
     the tail must repeat every parameter in declaration order. The
     result skips both fields. Neither case needs a dependent filler. *)
  let move_pair domain env first second =
    let rec original offset n = function
      | Term.App (fn, Term.Var index) when n > 0 && index = offset ->
          Term.tick st;
          original (offset + 1) (n - 1) fn
      | Term.Def target -> n = 0 && target = head
      | _ -> false
    in
    let last = function
      | Term.Var j when j > 0 -> parameter (j - 1)
      | t when original 1 info.parameters t ->
          follow info.parameters (Term.global st head).Term.type_value
            (arguments_of st parameters)
      | _ -> None
    in
    let initial x = function
      | Term.Var i -> parameter i
      | Term.Proj (Term.Var _, _, _) when explicit_line () -> (
          (* The module parameter is fixed but transport of a value in
             its projected type need not be the identity. *)
          match domain with
          | Term.VRigid (slot, [ Term.EProj _ ]) when slot < size -> (
              match x.Term.transport_levels with
              | Term.Closed_levels (d, _) -> Some (Term.VLevel (d, []), domain)
              | Term.Open_levels (d, _) -> Some (eval st env d, domain)
              | Term.Unknown_levels -> None)
          | _ -> None)
      | _ -> None
    in
    match telescope info.parameters entry.type_ with
    | Term.Pi (x, first_type, Term.Pi (y, next, target))
      when (not (x.Term.erased || x.irrelevant || y.erased || y.irrelevant))
           && original 2 info.parameters target -> (
        match (initial x first_type, last next) with
        | Some (l, a), Some (m, b) ->
            Term.enter st;
            let first = transport_field st id size face l a first in
            let second = transport_field st id size face m b second in
            st.Term.depth <- st.depth - 1;
            `Moved
              (Term.VCon
                 ( constructor,
                   [
                     { Term.operand_raw = second }; { Term.operand_raw = first };
                   ] ))
        | _ -> `Stuck domain)
    | _ -> `Stuck domain
  in
  let rec check level type_ remaining =
    Term.tick st;
    match force st type_ with
    | Term.VPi (binder, domain, codomain) when remaining > 0 -> (
        let domain = force st domain in
        match transport_line st names level domain with
        | `Base ->
            check (level + 1)
              (instantiate st codomain (Term.VRigid (level, [])))
              (remaining - 1)
        | _ -> (
            match (domain, fields) with
            | (Term.VFlex _ | Term.VBlocked _), _ -> `Stuck domain
            | _, [ field ] when not (binder.Term.erased || binder.irrelevant)
              -> (
                match
                  force st (instantiate st codomain (Term.VRigid (level, [])))
                with
                | Term.VDef (target, _) when target = head -> move domain field
                | _ -> `Stuck domain)
            | _, [ second; first ]
              when st.operand_capture = None && not (rewriting_active st) ->
                move_pair domain codomain.env first second
            | _ -> `Stuck domain))
    | Term.VDef (target, _) when target = head && remaining = 0 -> `Base
    | other -> `Stuck other
  in
  (* At a fixed family parameter, a natural first field transports
     constantly. Open the next domain at the actual number and move
     the payload at the universe recorded on that arrow. Its context
     may be larger than the line's, so close over the values directly. *)
  let indexed_payload type_ =
    let rec fixed = function
      | [] -> true
      | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
        when i >= 0 && i < size ->
          Term.tick st;
          fixed rest
      | Term.EApp { Term.operand_raw = Term.VLevel (_, []) } :: rest ->
          Term.tick st;
          fixed rest
      | _ -> false
    in
    match (fields, force st type_) with
    | [ payload; index ], Term.VPi (first, input, body)
      when st.nat_suc >= 0
           && (not (first.Term.irrelevant || first.erased))
           && st.operand_capture = None
           && (not (rewriting_active st))
           && fixed (observed_spine st parameters) -> (
        match force st input with
        | Term.VDef (nat, [])
          when nat = (Term.constructor_info st st.nat_suc).Term.datatype -> (
            match force st (instantiate st body (force_operand st index)) with
            | Term.VPi
                ( binder,
                  (Term.VRigid (_, [ Term.EApp _; Term.EProj _ ]) as domain),
                  result )
              when not (binder.Term.erased || binder.irrelevant) -> (
                let move level =
                  let constant v =
                    Term.VLam
                      ( Term.explicit "i",
                        {
                          Term.env = [ { Term.operand_raw = v } ];
                          Term.body = Term.Var 1;
                        } )
                  in
                  Term.enter st;
                  let value =
                    apply_global st id
                      [
                        constant level;
                        constant domain;
                        face;
                        force_operand st payload;
                      ]
                  in
                  st.depth <- st.depth - 1;
                  Some
                    (Term.VCon
                       (constructor, [ { Term.operand_raw = value }; index ]))
                in
                match binder.transport_levels with
                | Term.Closed_levels (d, _) -> move (Term.VLevel (d, []))
                | Term.Open_levels (d, _) -> move (eval st result.Term.env d)
                | Term.Unknown_levels -> None)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* With fixed global parameters, the middle field has a constant
     domain but transport can still move it. At extent zero, its filler
     at i transports at extent ~i. Feed that filler to the final domain. *)
  let recursive_payload type_ =
    let relevant b = not (b.Term.erased || b.irrelevant) in
    let rec point n = function
      | Term.App (fn, _) when n > 0 ->
          Term.tick st;
          point (n - 1) fn
      | Term.Def target -> n = 0 && target = head
      | _ -> false
    in
    (* The payload transport remains neutral. In particular, do not
       recurse into both branches of a shared binary tree. *)
    let rec indexed n = function
      | Term.App (fn, _) when n < 32 ->
          Term.tick st;
          indexed (n + 1) fn
      | Term.Def id -> (
          match (Term.global st id).Term.definition with
          | Term.Datatype data ->
              data.indices > 0 && n = data.parameters + data.indices
          | _ -> false)
      | _ -> false
    in
    match (fields, force st type_) with
    | [ proof; tail; index ], Term.VPi (first, input, body)
      when relevant first && st.operand_capture = None
           && (not (rewriting_active st))
           && names.Term.negation >= 0
           && interval_endpoint st face = Some Term.Interval_zero
           && List.for_all
                (function
                  | Term.EApp { Term.operand_raw = Term.VDef (_, []) } ->
                      Term.tick st;
                      true
                  | _ -> false)
                (observed_spine st parameters)
           && transport_line st names size (force st input) = `Base -> (
        match force st (instantiate st body (force_operand st index)) with
        | Term.VPi
            ( ({ Term.transport_levels = Term.Closed_levels (d, _); _ } as middle),
              (Term.VDef (recursive, _) as domain),
              {
                Term.env;
                body =
                  Term.Pi
                    ( ({ Term.transport_levels = Term.Closed_levels (e, _); _ }
                       as last),
                      (Term.App (fn, Term.Var 0) as payload),
                      target );
              } )
          when recursive = head && relevant middle && relevant last
               && point info.parameters target
               && indexed 1 fn ->
            let b = Build.create () in
            let cap = Build.capture b in
            let level u = cap (Term.VLevel (u, [])) in
            let const v = Build.lambda "i" (fun _ -> v) in
            let family =
              cap (Term.VLam (Term.explicit "x", { Term.env; body = payload }))
            in
            let phi = cap face and tail = cap (force_operand st tail) in
            let move =
              Build.global id <@> const (level d) <@> const (cap domain)
            in
            let line =
              Build.lambda "i" (fun i ->
                  let neg = Build.global names.negation <@> i in
                  family <@> (move <@> neg <@> tail))
            in
            let move_payload =
              Build.global id <@> const (level e) <@> line <@> phi
            in
            let env = Build.environment b in
            Term.enter st;
            let tail = eval st env ((move <@> phi <@> tail) 0) in
            let proof =
              apply st (eval st env (move_payload 0)) (force_operand st proof)
            in
            st.depth <- st.depth - 1;
            Some
              (Term.VCon
                 ( constructor,
                   [
                     { Term.operand_raw = proof };
                     { Term.operand_raw = tail };
                     index;
                   ] ))
        | _ -> None)
    | _ -> None
  in
  let payload type_ =
    match fields with
    | [ _; _; _ ] -> recursive_payload type_
    | _ -> indexed_payload type_
  in
  let rec open_parameters type_ = function
    | [] -> (
        match payload type_ with
        | Some value -> `Moved value
        | None -> check (size + 1) type_ info.fields)
    | argument :: rest -> (
        Term.tick st;
        match force st type_ with
        | Term.VPi (_, _, body) ->
            open_parameters (instantiate st body argument) rest
        | other -> `Stuck other)
  in
  if
    info.datatype = head
    && info.parameters = List.length parameters
    && info.fields = List.length fields
    && not (Term.global st constructor).Term.sealed
  then open_parameters entry.type_value (arguments_of st parameters)
  else `Stuck (Term.VDef (head, parameters))

and transport_field st id size face level arg field =
  Term.charge st size;
  let outer =
    List.init size (fun i ->
        { Term.operand_raw = Term.VRigid (size - 1 - i, []) })
  in
  let line value =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = outer; Term.body = quote_line st (size + 1) value } )
  in
  apply_global st id [ line level; line arg; face; force_operand st field ]

(* Abstract the fresh point of a line once for all its components. *)
and abstract_line st size =
  let env =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  fun value ->
    Term.VLam
      (Term.explicit "i", { Term.env; Term.body = quote st (size + 1) value })

(* Rebuild the part of a line that reads the fresh interval variable.
   Keep independent values in the environment so closing a line does
   not unfold their proofs. *)
and close_transport_line st size ordinary value =
  if not (demand_enabled st) then ordinary value
  else
    let exception Unsupported in
    let captures = Build.create () in
    let binder = Term.explicit "i" in
    let remaining = ref 256 in
    let rec read depth value =
      if depth > 6 || captures.count >= 64 || !remaining = 0 then
        raise Unsupported;
      decr remaining;
      match value with
      | Term.VRigid (i, []) when i = size -> Term.Var 0
      | _ when transport_bound st value <= size ->
          Build.capture captures value 1
      | Term.VDef (head, spine) -> apply depth head 0 spine
      | Term.VLam (p, { Term.env; body })
        when List.compare_length_with env 40 <= 0 ->
          close depth env (Term.Lam (p, body)) None
      | Term.VPi (p, domain, { Term.env; body })
        when List.compare_length_with env 40 <= 0 ->
          close depth env
            (Term.Pi (p, Term.Var (List.length env), body))
            (Some domain)
      | Term.VCon (c, fields) when List.compare_length_with fields 8 <= 0 ->
          List.fold_right
            (fun v f ->
              let v = force_operand st v in
              Term.App (f, read (depth + 1) v))
            fields (Term.Con c)
      | _ -> raise Unsupported
    and close depth env body domain =
      (* Each wrapper binds one captured value. The oldest capture
         comes first in the application. A Pi binds its domain outside
         all the captures, leaving the original binder terms in scope. *)
      let f = List.fold_left (fun t _ -> Term.Lam (binder, t)) body env in
      let f =
        match domain with
        | None -> f
        | Some v -> Term.App (Term.Lam (binder, f), read (depth + 1) v)
      in
      List.fold_right
        (fun x f -> Term.App (f, read (depth + 1) (force_operand st x)))
        env f
    and apply depth head n = function
      | [] -> Term.Def head
      | Term.EApp arg :: rest when n < 20 ->
          let fn = apply depth head (n + 1) rest in
          Term.App (fn, read (depth + 1) (force_operand st arg))
      | _ -> raise Unsupported
    in
    try
      let body = read 0 value in
      Term.VLam (binder, { Term.env = Build.environment captures; body })
    with Unsupported -> ordinary value

(* In Agda's [doHCompUKanOp], the endpoint-only system has empty
   uniform extent. At zero transport extent, unglueU transports back
   down the left edge, gcomp follows the base and transpProof at zero
   transports forward up the right edge. *)
and transport_universe st id names size la sides a base =
  let line = close_transport_line st size (abstract_line st size) in
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let one = Term.VDef (names.endpoints.one, []) in
  let levels = line la and system = line sides in
  let source =
    transport_back st names id (apply st levels zero) (apply st system zero)
      base
  in
  let target = apply_global st id [ levels; line a; zero; source ] in
  transport_side st names id ~reverse:false (apply st levels one)
    (apply st system one) target

(* A Glue system with a single common face across the transport
   direction and a total final face. Both base and final side must be
   closed datatypes. On the common face the equivalence stays fixed,
   so gcomp has two constant walls. Project the fibre extension's
   composition to its first field. *)
and transport_uniform_glue st names size kit la lt a face side equiv extent base
    =
  let exception Unsupported in
  let require b = if not b then raise Unsupported in
  try
    require (size < 4096);
    Term.charge st size;
    let zero = Term.VDef (names.Term.endpoints.zero, []) in
    let one = Term.VDef (names.endpoints.one, []) in
    let erased = Term.VDef (Term.erased, []) in
    let line = abstract_line st size in
    let finish value = force st (apply st (line value) one) in
    let at value = force st (apply st value erased) in
    let uniform =
      match uniform_face st names size face with
      | Some u -> force st u
      | None -> raise Unsupported
    in
    let literal v =
      match (interval_view st v, v) with
      | _, Term.VRigid (slot, []) -> (slot, true)
      | Interval_complement (Term.VRigid (slot, [])), _ -> (slot, false)
      | _ -> raise Unsupported
    in
    let slot, positive = literal uniform in
    require
      (slot >= 0 && slot < size
      && (interval_endpoint st extent = Some Term.Interval_zero
         || literal extent = (slot, positive)));
    require (interval_endpoint st (finish face) = Some Term.Interval_one);
    let image =
      match force st base with
      | Term.VDef (head, [ Term.EApp image; _; _; _; _; _; _; _ ])
        when head >= 0
             &&
             match st.globals.(head).definition with
             | Term.Primitive (Term.Kan (Term.Glue f, other)) ->
                 f = kit.Term.equiv_fun && other = names
             | _ -> false ->
          let image = force_operand st image in
          image
      | _ -> raise Unsupported
    in
    let restrict v =
      let depth = max size (rigid_bound st v) in
      require (depth < 4096);
      let env =
        List.init depth (fun n ->
            Term.tick st;
            let i = depth - 1 - n in
            {
              Term.operand_raw =
                (if i = slot then if positive then one else zero
                 else Term.VRigid (i, []));
            })
      in
      force st (eval st env (quote st depth v))
    in
    let data v =
      match force st v with
      | Term.VDef (head, []) when head >= 0 && not st.globals.(head).sealed -> (
          match st.globals.(head).definition with
          | Term.Datatype
              {
                defined = true;
                parameters = 0;
                indices = 0;
                record = false;
                constructors;
                _;
              } ->
              (head, constructors)
          | _ -> raise Unsupported)
      | _ -> raise Unsupported
    in
    (* Only point constructors without arguments can discharge an entire
       composition here. In particular, retain the walls of a HIT. *)
    let discrete (head, constructors) =
      Array.for_all
        (fun con ->
          Term.tick st;
          match st.globals.(con).type_ with
          | Term.Def h -> h = head
          | _ -> false)
        constructors
    in
    let a = force st a in
    let initial = data a in
    let target = at (finish side) in
    let final = data target in
    let fixed = restrict (at equiv) in
    require
      (rigid_bound st fixed <= size
      && rigid_bound st la <= size
      && rigid_bound st lt <= size
      && fst (data (restrict (at side))) = fst final);
    let opp = apply_global st names.negation [ uniform ] in
    let boundary = apply_global st names.endpoints.max [ uniform; opp ] in
    let hcomp level ty sides value =
      apply_global st st.faces.hcomp [ level; ty; boundary; sides; value ]
    in
    let point v =
      match force st v with Term.VCon (k, []) -> k | _ -> raise Unsupported
    in
    let partial =
      Term.VLam
        ( { (Term.explicit "o") with Term.irrelevant = true },
          { Term.env = [ { Term.operand_raw = image } ]; body = Term.Var 1 } )
    in
    let moved =
      if discrete initial then (
        ignore (point image);
        image)
      else hcomp la a (constant_line partial) image
    in
    let final_equiv = at (finish equiv) in
    let pair =
      match final_equiv with
      | Term.VCon (c, [ _; _ ]) -> c
      | _ -> raise Unsupported
    in
    let contract value arg =
      apply st (project st (project st value 1 kit.Term.snd) 0 kit.proof) arg
    in
    let centre =
      project st (project st (contract final_equiv moved) 0 kit.fst) 0 kit.fst
    in
    (* On the common face, the transported side is the original element.
       Contract towards its fibre with reflexive image path. *)
    let fixed_image = restrict image in
    let contraction = project st (contract fixed fixed_image) 1 kit.snd in
    let path =
      apply st contraction
        (Term.VCon
           ( pair,
             [
               { Term.operand_raw = constant_line fixed_image };
               { Term.operand_raw = restrict base };
             ] ))
    in
    let level = max (rigid_bound st path) size in
    require (level < 4096);
    let wall =
      match path_body st (force st path) (Term.VRigid (level, [])) with
      | This p -> project st p 0 kit.fst
      | Null -> raise Unsupported
    in
    (* The opposite wall stays at the centre of the final fibre. *)
    if discrete final && point centre = point wall then Some centre
    else
      let b = Build.create () in
      let cap = Build.capture b in
      let branch x = Build.lambda ~irrelevant:true "o" (fun _ -> x) in
      let body =
        Build.lambda "k"
          (fun k ->
            Build.applied
              (Build.global st.faces.union)
              [
                cap lt;
                cap uniform;
                cap opp;
                branch (cap target);
                branch (cap (abstract_line st level wall) <@> k);
                branch (cap centre);
              ])
          0
      in
      Some (hcomp lt target (eval st (Build.environment b) body) centre)
  with Unsupported -> None

(* On the two endpoint faces the uniform part of the system is empty.
   At extent zero, Agda's gcomp is ordinary transport and equivProof
   selects the centre of the fibre of the final equivalence. *)
and transport_glue st id names size kit family la lt a side equiv base =
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let one = Term.VDef (names.endpoints.one, []) in
  let base_lines () =
    let line = abstract_line st size in
    let levels = line la and types = line a in
    #(levels, types, line)
  in
  let move levels types image =
    apply_global st id [ levels; types; zero; image ]
  in
  let erased = Term.VDef (Term.erased, []) in
  let at line point = apply st (apply st line point) erased in
  let #(transported, final) =
    match glue_image_field st kit.Term.equiv_fun with
    | Term.Field_call plan -> (
        let forward levels types e =
          move levels types (glue_forward st plan.field plan.projection base e)
        in
        match glue_branches st names size family kit.snd equiv with
        | #(This left, This right, inputs) ->
            let select body point =
              glue_select st kit.snd inputs body point erased
            in
            (* The validated tail excludes the fresh point. A base type
               and level already in that tail are constant along the line. *)
            let #(levels, types) =
              let captured v =
                List.exists (fun cell -> force_operand st cell == v) inputs
              in
              if captured la && captured a then
                #(constant_line la, constant_line a)
              else
                let #(levels, types, _) = base_lines () in
                #(levels, types)
            in
            let transported = forward levels types (select left zero) in
            #(transported, select right one)
        | _ ->
            let #(levels, types, line) = base_lines () in
            let equivalences = line equiv in
            let transported = forward levels types (at equivalences zero) in
            #(transported, at equivalences one))
    | _ ->
        let #(levels, types, line) = base_lines () in
        let equivalences = line equiv in
        let image =
          glue_image st kit.equiv_fun (apply st levels zero)
            (apply st (line lt) zero)
            (apply st types zero)
            (apply st (line side) zero)
            (apply st equivalences zero)
            base
        in
        let transported = move levels types image in
        #(transported, at equivalences one)
  in
  glue_centre st kit transported final

(* A validated pair of branches can also be applied directly. Keep their
   evaluation order, field projections and resource checks in one place. *)
and glue_select st snd inputs body point erased =
  Term.tick st;
  let pair =
    apply_body st ({ Term.operand_raw = point } :: inputs) body erased []
  in
  project st pair 1 snd

and glue_forward st field projection base e =
  Term.enter st;
  Term.tick st;
  let f = project_field_call st e field projection in
  let image = apply st f base in
  st.depth <- st.depth - 1;
  image

and glue_centre st kit transported final =
  let proof = project st (project st final 1 kit.Term.snd) 0 kit.proof in
  let centre = project st (apply st proof transported) 0 kit.fst in
  project st centre 0 kit.fst

(* [primHComp {ℓ} {A} {φ} u a] reduces as upstream [primTransHComp] does.
   It is [u i1 1=1] where [φ] is [i1]. At a function type whose domain is
   the interval or a type known to be in a universe, applied to [x], it is
   [hcomp {B x} {φ} (λ i o → u i o x) (a x)]. Path and natural number
   compositions have separate rules below. *)
and composition st id names level type_ face sides base rest arguments =
  Term.tick st;
  let face = force st face in
  match interval_endpoint st face with
  | Some Term.Interval_one ->
      apply_all st
        (apply st
           (apply st sides (Term.VDef (names.Term.endpoints.one, [])))
           (Term.VDef (Term.erased, [])))
        rest
  | _ -> (
      let type_ = force st type_ in
      let stuck () = interval_stuck id arguments [ face; type_ ] in
      match type_ with
      | Term.VPi (binder, domain, codomain) -> (
          let fibrant =
            match force st domain with
            | Term.VDef (head, []) when head = names.interval -> true
            | domain ->
                binder.Term.transport_levels <> Term.Unknown_levels
                || type_in_universe st (rigid_bound st type_) domain
          in
          if not fibrant then stuck ()
          else
            match rest with
            | argument :: rest ->
                let level =
                  match binder.transport_levels with
                  | Term.Unknown_levels -> level
                  | Term.Closed_levels (_, c) -> Term.VLevel (c, [])
                  | Term.Open_levels (_, c) -> eval st codomain.Term.env c
                in
                (* [λ i o → u i o x], with [u] and [x] in its environment. *)
                let sides =
                  Term.VLam
                    ( Term.explicit "i",
                      {
                        Term.env =
                          [
                            { Term.operand_raw = argument };
                            { Term.operand_raw = sides };
                          ];
                        Term.body =
                          Term.Lam
                            ( { (Term.explicit "o") with Term.irrelevant = true },
                              Term.App
                                ( Term.App
                                    ( Term.App (Term.Var 3, Term.Var 1),
                                      Term.Var 0 ),
                                  Term.Var 2 ) );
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
                Term.VLam
                  ( binder,
                    {
                      Term.env =
                        [
                          {
                            Term.operand_raw =
                              Term.VDef (id, Term.spine_of arguments);
                          };
                        ];
                      Term.body = Term.App (Term.Var 1, Term.Var 0);
                    } ))
      | Term.VDef
          (p, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp l ])
        when p = st.Term.faces.path && st.faces.path_elim >= 0
             && st.faces.union >= 0 -> (
          let y = force_operand st y in
          let x = force_operand st x in
          let family = force_operand st family in
          let l = force_operand st l in
          match rest with
          | [] -> stuck ()
          | point :: rest ->
              (* Agda's doPathPKanOp fixes the two endpoints in the
                 new direction. At an interior point the original wall
                 and base must both use path application. *)
              let b = Build.create () in
              let cap = Build.capture b in
              let l = cap l
              and family = cap family
              and x = cap x
              and y = cap y
              and j = cap point
              and phi = cap face in
              let at path =
                Build.applied
                  (Build.global st.faces.path_elim)
                  [ l; family; x; y; path; j ]
              in
              let side t = Build.lambda ~irrelevant:true "o" (fun _ -> t) in
              let neg = Build.global names.negation <@> j in
              let join a c = Build.global names.endpoints.max <@> a <@> c in
              let dimension = join neg j in
              let combine a c u v =
                Build.applied
                  (Build.global st.faces.union)
                  [ l; a; c; side (family <@> j); u; v ]
              in
              let walls = cap sides in
              let system =
                Build.lambda "i" (fun i ->
                    combine phi dimension
                      (side (at (walls <@> i <@> Build.global Term.erased)))
                      (combine j neg (side y) (side x)))
              in
              let body =
                Build.applied (Build.global id)
                  [ l; family <@> j; join phi dimension; system; at (cap base) ]
                  0
              in
              apply_all st (eval st (Build.environment b) body) rest)
      | Term.VDef (head, [])
        when st.nat_suc >= 0 && st.faces.union >= 0 && rest = []
             && head = (Term.constructor_info st st.nat_suc).Term.datatype
             && (not (Term.global st head).Term.sealed)
             && st.operand_capture = None
             && not (rewriting_active st) ->
          Term.enter st;
          let value =
            compose_successors st id level type_ face sides (force st base)
              arguments
          in
          st.depth <- st.depth - 1;
          value
      | _ -> stuck ())

(* Agda's compData pushes a composition at Nat through a common
   constructor. A closed numeral is a literal here, so read a nonzero
   literal base or wall as the successor of its predecessor. Return a
   literal base when every wall reads the same literal. Otherwise open
   the wall at a fresh coordinate, above every live capture and the face,
   and read each leaf of its partial unions at a fresh proof. When every
   leaf exposes suc, keep the unions and the original extent and compose
   the predecessors over the predecessor of the base. A leaf read without
   the face constraint has the same head on each component. *)
and compose_successors st id level type_ face sides base arguments =
  let stuck () = interval_stuck id arguments [ face; type_; base ] in
  let literal, predecessor =
    match base with
    | Term.VCon (c, [ pred ]) when c = st.Term.nat_suc ->
        let pred = force_operand st pred in
        (None, Some pred)
    | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
        ( Some number,
          if Term.natural_zero number then None
          else Some (Term.VLit (Term.natural_pred number)) )
    | _ -> (None, None)
  in
  if literal = None && predecessor = None then stuck ()
  else
    let size = max (rigid_bound st face) (transport_bound st sides) in
    match
      (nat_walls st literal (predecessor <> None) size sides, predecessor)
    with
    | Same_literal, _ -> base
    | Peeled body, Some pred ->
        Term.charge st size;
        let env =
          List.init size (fun i ->
              { Term.operand_raw = Term.VRigid (size - i - 1, []) })
        in
        let walls = Term.VLam (Term.explicit "j", { Term.env; Term.body }) in
        Term.VCon
          ( st.nat_suc,
            [
              {
                Term.operand_raw =
                  apply_global st id [ level; type_; face; walls; pred ];
              };
            ] )
    | (Peeled _ | Mixed_walls), _ -> stuck ()

(* One walk over the wall at coordinate [size], reading each leaf of its
   partial unions at a fresh proof [size + 1]. [Same_literal] means every
   leaf reads [literal]. [Peeled] is the wall with every leaf replaced by
   its predecessor, quoted under the coordinate, when [peel] is requested
   and every leaf exposes suc or a nonzero literal. The walk stops at the
   first leaf that rules out both. *)
and nat_walls st literal peel size sides =
  let proof = Term.VRigid (size + 1, []) in
  let same = ref (literal <> None) in
  let leaf body =
    Some (Term.Lam ({ (Term.explicit "o") with Term.irrelevant = true }, body))
  in
  (* [walk] returns the peeled partial while peeling is still possible. *)
  let rec walk peeling partial =
    Term.tick st;
    match force st partial with
    | Term.VDef
        ( u,
          Term.EApp rhs
          :: Term.EApp lhs
          :: ([ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] as prefix)
        )
      when u = st.Term.faces.union -> (
        let rhs = force_operand st rhs in
        let lhs = force_operand st lhs in
        Term.enter st;
        let left = walk peeling lhs in
        let right =
          if left = None && not !same then None
          else walk (peeling && left <> None) rhs
        in
        st.depth <- st.depth - 1;
        match (left, right) with
        | Some l, Some r ->
            let head = quote_line st (size + 1) (Term.VDef (u, prefix)) in
            Some (Term.App (Term.App (head, l), r))
        | _ -> None)
    | partial -> (
        match force st (apply st partial proof) with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number) ->
            (match literal with
            | Some expected when !same ->
                same := Term.equal_literals expected number
            | _ -> same := false);
            if peeling && not (Term.natural_zero number) then
              leaf (Term.Lit (Term.natural_pred number))
            else None
        | Term.VCon (s, [ n ]) when peeling && s = st.nat_suc ->
            let n = force_operand st n in
            same := false;
            leaf (quote_line st (size + 2) n)
        | _ ->
            same := false;
            None)
  in
  let peeled = walk peel (apply st sides (Term.VRigid (size, []))) in
  if !same then Same_literal
  else match peeled with Some body -> Peeled body | None -> Mixed_walls

(* [primComp {ℓ} A {φ} u a] is [u i1 1=1] where [φ] is [i1]. Otherwise it is
   upstream's [mkComp]:
     hcomp {ℓ i1} {A i1} {φ} (λ i o → forward i (u i o)) (forward i0 a)
     where forward r x = transp {λ i → ℓ (i ∨ r)} (λ i → A (i ∨ r)) r x.
   Decision 0621 records the rule. *)
and heterogeneous_composition st ~transport ~composition names level family face
    sides base rest =
  Term.tick st;
  let face = force st face in
  let one = names.Term.endpoints.one in
  match interval_endpoint st face with
  | Some Term.Interval_one ->
      apply_all st
        (apply st
           (apply st sides (Term.VDef (one, [])))
           (Term.VDef (Term.erased, [])))
        rest
  | _ ->
      let builder = Build.create () in
      let level = Build.capture builder level
      and family = Build.capture builder family
      and face = Build.capture builder face
      and sides = Build.capture builder sides
      and base = Build.capture builder base in
      let max left right =
        Build.applied (Build.global names.endpoints.max) [ left; right ]
      in
      let forward r x =
        Build.applied (Build.global transport)
          [
            Build.lambda "i" (fun i -> level <@> max i r);
            Build.lambda "i" (fun i -> family <@> max i r);
            r;
            x;
          ]
      in
      let term =
        Build.applied (Build.global composition)
          [
            level <@> Build.global one;
            family <@> Build.global one;
            face;
            Build.lambda "i" (fun i ->
                Build.lambda ~irrelevant:true "o" (fun o ->
                    forward i (sides <@> i <@> o)));
            forward (Build.global names.endpoints.zero) base;
          ]
      in
      apply_all st (eval st (Build.environment builder) (term 0)) rest

and endpoint_faces st size face =
  let positive v =
    match force st v with Term.VRigid (i, []) -> i = size | _ -> false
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
  | Term.VSort (Term.VUniverse _) -> `Base
  | Term.VDef (head, (Term.EApp _ :: _ as parameters))
    when match (Term.global st head).Term.definition with
         | Term.Datatype data ->
             data.Term.defined && (not data.record) && data.indices = 0
             && List.compare_length_with parameters data.parameters = 0
             && List.for_all
                  (function Term.EApp _ -> true | _ -> false)
                  parameters
             && type_in_universe st (size + 1) line
         | _ -> false ->
      `Data (head, parameters)
  | Term.VDef
      ( head,
        [ Term.EApp a; Term.EApp sides; Term.EApp face; Term.EApp type_; _ ] )
    when let face = force_operand st face in
         st.Term.transp_proof
         && (match (Term.global st head).Term.definition with
            | Term.Primitive (Term.Kan (Term.Homogeneous_composition, system))
              ->
                system = names
            | _ -> false)
         && endpoint_faces st size face -> (
      let a = force_operand st a in
      let sides = force_operand st sides in
      let type_ = force_operand st type_ in
      match force st type_ with
      | Term.VSort (Term.VUniverse la) -> (
          (* Opening a dependent function on all three edges substitutes a
             fresh transport filler into the codomain each time. Nested
             compositions can expand that work exponentially. Keep the
             original neutral transport until we can share those fillers. *)
          match force st a with
          | Term.VPi (_, _, codomain) when Term.free_in 0 codomain.Term.body ->
              `Stuck
          | _ -> `Universe (la, sides, a))
      | _ -> `Stuck)
  | Term.VDef
      ( head,
        [
          Term.EApp equiv;
          Term.EApp side;
          Term.EApp face;
          Term.EApp a;
          Term.EApp lt;
          Term.EApp la;
        ] ) -> (
      let equiv = force_operand st equiv in
      let side = force_operand st side in
      let face = force_operand st face in
      let a = force_operand st a in
      let lt = force_operand st lt in
      let la = force_operand st la in
      match st.globals.(head).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue_type kit, _))
        when endpoint_faces st size face ->
          `Glue (kit, la, lt, a, side, equiv)
      | _ -> `Stuck)
  | Term.VDef (head, []) when not st.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype
          { Term.parameters = 0; Term.indices = 0; Term.record = false; _ } ->
          `Base
      | Term.Datatype
          {
            Term.parameters = 0;
            Term.record = true;
            Term.projections = [||];
            _;
          } ->
          `Base
      | Term.Primitive (Term.Text_type _ | Term.Word_type) -> `Base
      | Term.Primitive Term.Level_type when not st.level_universe -> `Base
      | _ -> `Stuck)
  | Term.VPi (binder, domain, codomain) -> (
      let domain = force st domain in
      match domain with
      | Term.VDef (head, []) when head = names.Term.interval ->
          `Function (binder, `Interval, codomain)
      | _
        when binder.Term.transport_levels <> Term.Unknown_levels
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
  Term.tick st;
  match force st value with
  | Term.VSort (Term.VUniverse _) -> true
  | Term.VDef (head, spine) when not st.Term.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> (
          (* A saturated Glue type lives in the universe of its side. *)
          match spine with
          | [
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
          ] ->
              true
          | _ -> false)
      | Term.Datatype _ | Term.Axiom
      | Term.Primitive (Term.Text_type _ | Term.Word_type | Term.Level_type) ->
          let rec target type_ = function
            | [] -> (
                match force st type_ with
                | Term.VSort (Term.VUniverse _) ->
                    not
                      (st.level_universe
                      && st.globals.(head).Term.definition
                         = Term.Primitive Term.Level_type)
                | _ -> false)
            | argument :: rest -> (
                match force st type_ with
                | Term.VPi (_, _, closure) ->
                    target (instantiate st closure argument) rest
                | _ -> false)
          in
          target st.globals.(head).Term.type_value (arguments_of st spine)
      | Term.Primitive Term.Path_apply -> (
          (* [p r] for [p : PathP A x y] is in [A r]. *)
          match spine with
          | [
           Term.EApp point;
           Term.EApp _;
           Term.EApp _;
           Term.EApp _;
           Term.EApp line;
           Term.EApp _;
          ] -> (
              let point = force_operand st point in
              let line = force_operand st line in
              match force st (apply st line point) with
              | Term.VSort (Term.VUniverse _) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | Term.VPi (_, domain, closure) -> (
      let codomain = instantiate st closure (Term.VRigid (level, [])) in
      type_in_universe st (level + 1) codomain
      &&
      match force st domain with
      | Term.VDef (head, []) -> (
          match st.globals.(head).Term.definition with
          | Term.Primitive Term.Interval_type -> true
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
  let outer =
    List.init size (fun index ->
        { Term.operand_raw = Term.VRigid (size - 1 - index, []) })
  in
  let { Term.zero; Term.max; _ } = names.Term.endpoints in
  let binder = Term.explicit in
  let domain_level, codomain_level =
    match levels with
    | Term.Unknown_levels -> (level, level)
    | Term.Open_levels (d, c) ->
        let line term =
          let value = eval st codomain.Term.env term in
          Term.VLam
            ( binder "i",
              { Term.env = outer; Term.body = quote st (size + 1) value } )
        in
        (line d, line c)
    | Term.Closed_levels (d, c) ->
        let constant n =
          Term.VLam
            ( binder "i",
              {
                Term.env = [ { Term.operand_raw = Term.VLevel (n, []) } ];
                Term.body = Term.Var 1;
              } )
        in
        (constant d, constant c)
  in
  let applied fn arguments =
    List.fold_left (fun fn argument -> Term.App (fn, argument)) fn arguments
  in
  (* Closures below see the [size] outer variables and then the extra
     values listed after them, so under [depth] binders extra [k] is
     [Var (depth + size + k)]. *)
  let extra depth k = Term.Var (depth + size + k) in
  let filler =
    match domain with
    | `Interval -> None
    | `Fibrant domain ->
        let line =
          Term.VLam
            ( binder "i",
              { Term.env = outer; Term.body = quote_line st (size + 1) domain }
            )
        in
        (* [i ∨ ~ j] under [λ i] and [λ j]. *)
        let point =
          Term.App
            ( Term.App (Term.Def max, Term.Var 1),
              Term.App (Term.Def names.negation, Term.Var 0) )
        in
        let along k = Term.Lam (binder "j", Term.App (extra 2 k, point)) in
        Some
          (Term.VLam
             ( binder "i",
               {
                 Term.env =
                   outer
                   @ [
                       { Term.operand_raw = line };
                       { Term.operand_raw = face };
                       { Term.operand_raw = argument };
                       { Term.operand_raw = domain_level };
                     ];
                 Term.body =
                   applied (Term.Def id)
                     [
                       along 3;
                       along 0;
                       Term.App (Term.App (Term.Def max, extra 1 1), Term.Var 0);
                       extra 1 2;
                     ];
               } ))
  in
  (* Domain and codomain can contain many copies of the same graph.
     Share completed reads as for field lines. The codomain is under
     the interval point and the function argument. *)
  let codomain =
    Term.Lam
      ( binder "x",
        quote_line st (size + 2)
          (instantiate st codomain (Term.VRigid (size + 1, []))) )
  in
  let line, start =
    match filler with
    | None ->
        ( Term.VLam
            ( binder "i",
              {
                Term.env = outer @ [ { Term.operand_raw = argument } ];
                Term.body = Term.App (codomain, extra 1 0);
              } ),
          argument )
    | Some filler ->
        ( Term.VLam
            ( binder "i",
              {
                Term.env = outer @ [ { Term.operand_raw = filler } ];
                Term.body = Term.App (codomain, Term.App (extra 1 0, Term.Var 0));
              } ),
          apply st filler (Term.VDef (zero, [])) )
  in
  apply_global st id [ codomain_level; line; face; apply st base start ]

(* One more than the largest level of a rigid variable in [value], or 0. *)
and rigid_bound st value = variable_bound st false value

(* Only the line being opened can refer to the fresh point. Keep the
   full traversal for uniform face tests, which inspect existing levels. *)
and transport_bound st family =
  let live = st.Term.operand_capture = None && not (rewriting_active st) in
  variable_bound st live family

and variable_bound st live value =
  (* A traversal can skip a subtree once it has contributed to the
     running maximum. To share across traversals, store its own bound
     computed from zero, never the maximum of preceding siblings. *)
  let remaining = ref 256 and seen = ref [||] and levels = ref [||] in
  let cache = st.Term.scope in
  (if live && cache.Term.bounds_at = st.solved then
     match cache.bounds with
     | Some (keys, bounds) ->
         remaining := 0;
         seen := keys;
         levels := bounds
     | None -> ());
  let start () =
    if live && cache.bounds_at = st.solved then (
      let keys, bounds =
        match cache.bounds with
        | Some pair -> pair
        | None ->
            let pair =
              (Array.make 256 (Term.VLit (Term.Nat 0)), Array.make 256 0)
            in
            cache.bounds <- Some pair;
            pair
      in
      seen := keys;
      levels := bounds)
    else seen := Array.make 256 (Term.VLit (Term.Nat 0))
  in
  let rec find keys value i stop =
    if i = stop then -1
    else if keys.(i) == value then i
    else find keys value (i + 1) stop
  in
  let rec go bound value =
    Term.tick st;
    Term.enter st;
    let bound =
      if !remaining > 0 then (
        decr remaining;
        visit bound value)
      else (
        if Array.length !seen = 0 then start ();
        if Array.length !levels <> 0 then (
          (* Rebuilt families repeatedly collide in the bounded hash. Keep four
             recent results per bucket, in the original 256 slots. A leaf cannot
             save a step on the next visit. Only publish after the walk returns. *)
          match value with
          | Term.VRigid (_, [])
          | Term.VDef (_, [])
          | Term.VLit _
          | Term.VCon (_, []) ->
              visit bound value
          | _ ->
              let keys = !seen and bounds = !levels in
              let slot = Hashtbl.hash value land 63 * 4 in
              let hit = find keys value slot (slot + 4) in
              if hit >= 0 then Int.max bound bounds.(hit)
              else
                let before = st.fuel in
                let result = visit 0 value in
                if st.fuel < before then (
                  Array.blit keys slot keys (slot + 1) 3;
                  Array.blit bounds slot bounds (slot + 1) 3;
                  keys.(slot) <- value;
                  bounds.(slot) <- result);
                Int.max bound result)
        else
          let index = Hashtbl.hash value land 255 in
          if !seen.(index) == value then bound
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
      match value with Term.VField_transport _ -> value | _ -> force st value
    in
    match value with
    | Term.VCall _ -> assert false
    | Term.VField_transport (_, spine) -> spine_bound bound spine
    | Term.VRigid (level, spine) ->
        spine_bound (Int.max bound (level + 1)) spine
    | Term.VFlex (_, spine) | Term.VDef (_, spine) | Term.VBlocked (_, spine, _)
      ->
        spine_bound bound spine
    | Term.VCon (_, fields) ->
        List.fold_left
          (fun bound field ->
            let field = force_operand st field in
            go bound field)
          bound fields
    | Term.VLam (binder, closure) -> captured bound binder closure
    | Term.VPi (binder, domain, closure) ->
        captured (go bound domain) binder closure
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
        go bound level
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          )
    | Term.VLit _ ->
        bound
    | Term.VLevel (_, atoms) ->
        List.fold_left (fun bound (atom, _) -> go bound atom) bound atoms
  and captured bound binder closure =
    if
      live && binder.Term.tactic = None
      &&
      match binder.transport_levels with
      | Term.Open_levels _ -> false
      | _ -> true
    then slots bound (closure_slots closure.Term.body) closure.env
    else List.fold_left go_cell bound closure.env
  and go_cell bound cell = go bound (force_operand st cell)
  and slots bound mask env =
    match (mask, env) with
    | 0, _ | _, [] -> bound
    | -1, _ -> List.fold_left go_cell bound env
    | _, head :: tail ->
        let bound = if mask land 1 = 0 then bound else go_cell bound head in

        slots bound (mask lsr 1) tail
  and spine_bound bound spine =
    List.fold_left
      (fun bound -> function
        | Term.EApp value ->
            let value = force_operand st value in
            go bound value
        | Term.EProj _ -> bound)
      bound spine
  in
  go 0 value

(* A stuck interval operation waits for the first operand that waits for a
   metavariable, so it runs again once that is solved. *)
and interval_stuck id arguments operands =
  let rec waiting = function
    | [] -> Term.VDef (id, Term.spine_of arguments)
    | (Term.VFlex (meta, _) | Term.VBlocked (_, _, meta)) :: _
      when meta <> Term.rigid ->
        Term.VBlocked (id, Term.spine_of arguments, meta)
    | _ :: rest -> waiting rest
  in
  waiting operands

and interval_endpoint st value =
  match value with
  | Term.VDef (id, []) -> (
      match st.Term.globals.(id).Term.definition with
      | Term.Primitive ((Term.Interval_zero | Term.Interval_one) as endpoint) ->
          Some endpoint
      | _ -> None)
  | _ -> None

(* The outermost operation of an interval value that is already forced. *)
and interval_view st value =
  match value with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) -> (
      match (st.Term.globals.(id).Term.definition, spine) with
      | ( Term.Primitive ((Term.Interval_zero | Term.Interval_one) as endpoint),
          [] ) ->
          Interval_endpoint endpoint
      | Term.Primitive Term.Interval_min, [ Term.EApp right; Term.EApp left ] ->
          let right = force_operand st right in
          let left = force_operand st left in
          Interval_meet (left, right)
      | Term.Primitive Term.Interval_max, [ Term.EApp right; Term.EApp left ] ->
          let right = force_operand st right in
          let left = force_operand st left in
          Interval_join (left, right)
      | Term.Primitive (Term.Interval_negation _), [ Term.EApp operand ] ->
          let operand = force_operand st operand in
          Interval_complement operand
      | _ -> Interval_atom)
  | _ -> Interval_atom

and blocked_primitive id arguments = function
  | Term.VFlex (meta, _) | Term.VBlocked (_, _, meta) ->
      Term.VBlocked (id, Term.spine_of arguments, meta)
  | _ -> Term.VBlocked (id, Term.spine_of arguments, Term.rigid)

and string_from_list st { Term.nil; Term.cons } value =
  (* A known neutral tail prevents conversion even if every unknown
     character is solved. Expose that rigidity to comparison, retaining
     the first character blocker when this list could still reduce.
     Only inspect the available spine, without forcing more elements. *)
  let rec blocker head = function
    | Term.VRigid _ as tail -> tail
    | Term.VBlocked (_, _, reason) as tail when reason = Term.rigid -> tail
    | Term.VCon (constructor, [ tail; _ ]) when constructor = cons ->
        let tail = force_operand st tail in
        Term.tick st;
        blocker head tail
    | _ -> head
  in
  let rec write output value =
    Term.tick st;
    match force st value with
    | Term.VCon (constructor, []) when constructor = nil ->
        Ok (Buffer.contents output)
    | Term.VCon (constructor, [ tail; head ]) when constructor = cons -> (
        let tail = force_operand st tail in
        let head = force_operand st head in
        match force st head with
        | Term.VLit (Term.Character scalar) ->
            Term.charge st 4;
            if Buffer.length output > Sys.max_string_length - 4 then
              raise (Term.Resource_exhausted Term.Literal);
            Buffer.add_utf_8_uchar output (Uchar.of_int scalar);
            write output tail
        | (Term.VFlex (meta, _) | Term.VBlocked (_, _, meta)) as head
          when meta >= 0 ->
            Error (blocker head tail)
        | stuck -> Error stuck)
    | stuck -> Error stuck
  in
  match value with
  | Term.VCon (constructor, []) when constructor = nil -> Ok ""
  | Term.VCon (constructor, [ _; _ ]) when constructor = cons ->
      write (Buffer.create 64) value
  | stuck -> Error stuck

and builtin_nat st id builtin arguments =
  let boolean value =
    if st.Term.bool_true < 0 || st.bool_false < 0 then Null
    else This (Term.VCon ((if value then st.bool_true else st.bool_false), []))
  in
  match (builtin, arguments) with
  | ( ( Term.Nat_plus | Term.Nat_minus | Term.Nat_times | Term.Nat_equal
      | Term.Nat_less ),
      [ left; right ] ) -> (
      match (force st left, force st right) with
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as left),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as right) ) -> (
          match builtin with
          | Term.Nat_plus -> This (Term.VLit (Term.natural_add left right))
          | Term.Nat_minus -> This (Term.VLit (Term.natural_sub left right))
          | Term.Nat_times -> This (Term.VLit (Term.natural_mul left right))
          | Term.Nat_equal -> boolean (Term.equal_literals left right)
          | Term.Nat_less -> boolean (Term.compare_literals left right < 0)
          | Term.Nat_div_helper | Term.Nat_mod_helper -> Null)
      (* Keep small numerals in their usual constructor form. Beyond the
         eager prefix, retain a saturated call until a consumer needs the
         next constructor. Rigid tails cannot later become literals. *)
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as count),
          (Term.VRigid _ as tail) )
        when builtin = Term.Nat_plus
             && Term.compare_literals count (Term.Nat 64) > 0
             && left_addition st id ->
          This (offset id count tail)
      | _ -> Null)
  | (Term.Nat_div_helper | Term.Nat_mod_helper), [ k; m; n; j ] -> (
      match (force st k, force st m, force st n, force st j) with
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as k),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as m),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as j) ) ->
          let result =
            if Term.compare_literals n j > 0 then
              let remaining = Term.natural_pred (Term.natural_sub n j) in
              let quotient, remainder = Term.natural_div_mod remaining m in
              if builtin = Term.Nat_div_helper then
                Term.natural_add k (Term.natural_add quotient (Term.Nat 1))
              else remainder
            else if builtin = Term.Nat_div_helper then k
            else Term.natural_add k n
          in
          This (Term.VLit result)
      | _ -> Null)
  | _ -> Null

(* When a with-function only observes a constructor, computing each
   discarded field can normalize a proof proportional to a large literal.
   Trace checked binary calls to a point, then read the selected branch.
   No partial constructor or placeholder field escapes this traversal. *)
and observe_binary_call st observer producer x y =
  (* The third argument is the result of the with-expression. Prefix
     bindings can reconstruct patterns but cannot select a branch. *)
  let observe fn =
    let rec skip n = function
      | Term.Bound ((Term.Var _ | Term.App (Term.Con _, Term.Var _)), t)
        when n > 0 ->
          Term.tick st;
          skip (n - 1) t
      | Term.Split { slot = 2; data; branches; _ } ->
          ignore (Constructor_tag.ordinary st data);
          (data, branches)
      | _ -> raise Constructor_tag.Unknown
    in
    match Constructor_tag.root st fn with
    | Term.Bind (Term.Bind (Term.Bind t)) -> skip 16 t
    | _ -> raise Constructor_tag.Unknown
  in
  let rec walk depth result env size args t =
    if depth = 0 then raise Constructor_tag.Unknown;
    Term.tick st;
    let next = walk (depth - 1) result in
    match (t, args) with
    | Term.Bind t, a :: rest ->
        next ({ Term.operand_raw = a } :: env) (size + 1) rest t
    | Term.Bound (Term.Var i, t), _ ->
        next (Term.lookup env i :: env) (size + 1) args t
    | Term.Split { slot; data; branches; _ }, _ -> (
        match force st (read_cell st env (size - 1 - slot)) with
        | Term.VCon (c, fields)
          when (Term.constructor_info st c).Term.datatype = data
               && (not (Term.global st data).Term.sealed)
               && not (Term.global st c).Term.sealed -> (
            match
              Iarray.get branches (Term.constructor_info st c).Term.ordinal
            with
            | Some (n, t)
              when n = (Term.constructor_info st c).Term.fields
                   && n <= 8
                   && List.compare_length_with fields n = 0 ->
                next (push_fields fields env) (size + n) args t
            | _ -> raise Constructor_tag.Unknown)
        | _ -> raise Constructor_tag.Unknown)
    | Term.Body (Term.App (Term.Con c, _)), []
      when (Term.constructor_info st c).Term.datatype = result
           && (Term.constructor_info st c).Term.fields = 1
           && not (Term.global st c).Term.sealed ->
        c
    (* A nested observer can change the tag while wrapping the proof. *)
    | ( Term.Body
          (Term.App
            ( Term.App (Term.App (Term.Def map, Term.Var _), Term.Var _),
              Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b) )),
        [] ) ->
        let data, branches = observe map in
        let c =
          walk (depth - 1) data [] 0
            [ read_cell st env a; read_cell st env b ]
            (Constructor_tag.root st fn)
        in
        Constructor_tag.select ~through_apply:true st data branches c 0 result
    (* Preserve the evaluation order of two explicit decisions. Both
       are real values. A blocked decision leaves normal reduction in charge. *)
    | ( Term.Body
          (Term.App
            ( Term.App
                ( Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b),
                  (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as l)
                ),
              (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as r) )),
        [] ) ->
        let right = eval st env r in
        let left = eval st env l in
        next [] 0
          [ read_cell st env a; read_cell st env b; left; right ]
          (Constructor_tag.root st fn)
    | _ -> raise Constructor_tag.Unknown
  in
  try
    let data, branches = observe observer in
    match Constructor_tag.target st 3 (Term.global st observer).Term.type_ with
    | Term.Def d ->
        let output = Constructor_tag.ordinary st d in
        Constructor_tag.require
          (output.Term.parameters = 0 && output.indices = 0);
        let c = walk 48 data [] 0 [ x; y ] (Constructor_tag.root st producer) in
        let result = Constructor_tag.select st data branches c 0 d in
        Constructor_tag.require
          ((Term.constructor_info st result).Term.fields = 0);
        This (eval st [] (Term.Con result))
    | _ -> Null
  with Constructor_tag.Unknown -> Null

and case_body st body env arguments =
  Term.tick st;
  match (body, arguments) with
  | ( Term.App
        ( Term.App (Term.App (Term.Def observer, Term.Var 1), Term.Var 0),
          Term.App (Term.App (Term.Def producer, Term.Var 1), Term.Var 0) ),
      [] )
    when st.Term.operand_capture = None
         && st.call_inference = Term.Unique
         && not (rewriting_active st) -> (
      match
        observe_binary_call st observer producer (read_cell st env 1)
          (read_cell st env 0)
      with
      | This v -> v
      | Null -> eval st env body)
  | Term.App (prefix, _), record :: rest
    when st.operand_capture = None && not (rewriting_active st) -> (
      match pending_field st 1 prefix with
      | Term.Field_call plan ->
          (* The partial call and its immediate resumption enter at the same
             depth. Only the resumed body ticks. Release its depth before
             applying any arguments of the projected function. *)
          field_parameters st env body;
          let value = project_field_call st record plan.field plan.projection in
          apply_all st value rest
      | _ -> apply_all st (eval st env body) arguments)
  | _ -> apply_all st (eval st env body) arguments

(* Preserve the right-to-left order, failures and cost of the parameter
   terms. The verified field body reads only the missing record. *)
and field_parameters st env = function
  | Term.App (fn, arg) ->
      ignore (eval st env arg);
      field_parameters st env fn
  | _ -> ()

(* A first split returning a dependent path has a generated hcomp
   clause. The result type follows the filler of the input box. *)
and split_path_composition st fn data comp face sides base rest codomain =
  let transport = st.Term.faces.transport in
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st data).Term.type_value )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)),
      Term.VSort (Term.VUniverse level) )
    when transport >= 0 && comp = st.faces.hcomp
         && path_transport_ready st names
         && st.operand_capture = None
         && (not (Term.global st transport).Term.sealed)
         && (not (Term.global st comp).Term.sealed)
         && (match (Term.global st st.faces.union).Term.definition with
            | Term.Primitive (Term.Partial_union ep) -> ep = names.endpoints
            | _ -> false)
         &&
         match (Term.global st transport).Term.definition with
         | Term.Primitive (Term.Kan (Term.Transport, ns)) -> ns = names
         | _ -> false -> (
      let motive = Term.VLam (Term.explicit "x", codomain) in
      let x = Term.VRigid (rigid_bound st motive, []) in
      match observed st (force st (instantiate st codomain x)) with
      | Term.VDef
          ( p,
            [
              Term.EApp _;
              Term.EApp _;
              Term.EApp _;
              Term.EApp { Term.operand_raw = Term.VLevel (_, []) as target };
            ] )
        when p = st.faces.path ->
          let b = Build.create () in
          let cap = Build.capture b in
          let l = cap level
          and ty = Build.global data
          and phi = cap face
          and u = cap sides
          and a = cap base
          and family = cap motive in
          let side = Build.lambda ~irrelevant:true "o" in
          let fill i =
            let neg = Build.global names.negation <@> i in
            let wall j =
              let ij = Build.global names.endpoints.min <@> i <@> j in
              Build.applied
                (Build.global st.faces.union)
                [
                  l;
                  phi;
                  neg;
                  side (fun _ -> ty);
                  side (fun o -> u <@> ij <@> o);
                  side (fun _ -> a);
                ]
            in
            Build.applied (Build.global comp)
              [
                l;
                ty;
                Build.global names.endpoints.max <@> phi <@> neg;
                Build.lambda "j" wall;
                a;
              ]
          in
          let line = Build.lambda "i" (fun i -> family <@> fill i) in
          let walls =
            Build.lambda "i" (fun i ->
                side (fun o -> Build.global fn <@> (u <@> i <@> o)))
          in
          let env = Build.environment b in
          let run term = eval st env (term 0) in
          Term.enter st;
          let result =
            heterogeneous_composition st ~transport ~composition:comp names
              (constant_line target) (run line) face (run walls)
              (apply_global st fn [ base ])
              rest
          in
          st.depth <- st.depth - 1;
          This result
      | _ -> Null)
  | _ -> Null

and has_path_branch st constructors branches i =
  if i = Array.length constructors then false
  else (
    Term.tick st;
    match Iarray.get branches i with
    | Some (count, _)
      when count > (Term.constructor_info st constructors.(i)).Term.fields ->
        true
    | _ -> has_path_branch st constructors branches (i + 1))

(* Agda generates a composition clause when splitting on a higher
   inductive datatype. A path branch binds interval coordinates in
   addition to the constructor fields. For a constant motive, map the
   function over the sides and base, keeping any trailing argument fixed. *)
and split_composition st fn data comp face sides base rest slot env projection =
  let root = Term.global st fn in
  match
    ( (Term.global st comp).Term.definition,
      (Term.global st data).Term.definition,
      root.Term.definition )
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)),
      Term.Datatype
        {
          Term.indices = 0;
          Term.record = false;
          Term.defined = true;
          Term.constructors;
          _;
        },
      Term.Function { Term.tree = Some tree; _ } )
    when (not root.sealed)
         && (not (Term.global st data).Term.sealed)
         && (not (rewriting_active st))
         && (slot = 0 || rest = []) -> (
      (* A recursor can take its result type and its point and line
         cases before it splits. Only follow ordinary binders to the
         first split. Their values stay fixed over the composition. *)
      let prefix = if slot = 0 then [] else rev_values st (List.tl env) [] in

      let rec locate tree type_ args =
        Term.tick st;
        match (tree, force st type_, args) with
        | Term.Bind next, Term.VPi (_, _, codomain), arg :: more ->
            locate next (instantiate st codomain arg) more
        | ( Term.Bind
              (Term.Split
                {
                  slot = split;
                  data = owner;
                  branches;
                  index_refinements = None;
                }),
            Term.VPi (_, Term.VDef (input, _), codomain),
            [] )
          when split = slot && owner = data && input = data
               && has_path_branch st constructors branches 0 ->
            This codomain
        | _ -> Null
      in
      match locate tree root.type_value prefix with
      | Null -> Null
      | This codomain when Term.free_in 0 codomain.Term.body ->
          if
            slot = 0 && projection = None
            && List.compare_length_with rest 1 <= 0
          then
            split_path_composition st fn data comp face sides base rest codomain
          else Null
      | This codomain -> (
          let map level target =
            let builder = Build.create () in
            let call =
              Build.applied (Build.global fn)
                (List.map (Build.capture builder) prefix)
            in
            let u = Build.capture builder sides in
            let args = List.map (Build.capture builder) rest in
            let term =
              Build.lambda "i"
                (fun i ->
                  Build.lambda ~irrelevant:true "o" (fun o ->
                      let image =
                        Build.applied call ((u <@> i <@> o) :: args)
                      in
                      match projection with
                      | None -> image
                      | Some (field, id) ->
                          fun depth -> Term.Proj (image depth, field, id)))
                0
            in
            let mapped = eval st (Build.environment builder) term in
            let start = apply_global st fn (prefix @ (base :: rest)) in
            let start =
              match projection with
              | None -> start
              | Some (field, id) -> project st start field id
            in
            This
              (Term.VDef
                 ( comp,
                   [
                     Term.EApp { Term.operand_raw = start };
                     Term.EApp { Term.operand_raw = mapped };
                     Term.EApp { Term.operand_raw = face };
                     Term.EApp { Term.operand_raw = target };
                     Term.EApp { Term.operand_raw = level };
                   ] ))
          in
          let result = force st (instantiate st codomain base) in
          let closed = function
            | Term.VDef (id, []) as target -> (
                match
                  ( (Term.global st id).Term.definition,
                    (Term.global st id).Term.type_value )
                with
                | ( Term.Datatype
                      {
                        Term.record = false;
                        Term.indices = 0;
                        Term.parameters = 0;
                        Term.defined = true;
                        _;
                      },
                    Term.VSort (Term.VUniverse level) )
                  when not (Term.global st id).Term.sealed ->
                    map level target
                | _ -> Null)
            | _ -> Null
          in
          match (projection, result, rest) with
          | Some (field, proj), Term.VDef (head, params), []
            when head >= 0 && not (Term.global st head).Term.sealed -> (
              (* Project only independent fields of an eta record. A
                 dependent second field needs the first field's filler. *)
              match (Term.global st head).Term.definition with
              | Term.Datatype info
                when info.Term.record && info.defined && info.eta && field >= 0
                     && field < Array.length info.transport_parameters
                     && field < Array.length info.projections
                     && info.projections.(field) = proj
                     && List.compare_length_with params info.parameters = 0
                     && List.for_all
                          (function Term.EApp _ -> true | _ -> false)
                          params -> (
                  let parameter pos =
                    force st (List.nth (arguments_of st params) pos)
                  in
                  match info.transport_parameters.(field) with
                  | Term.Type_parameter pos -> closed (parameter pos)
                  | Term.Family_parameter { position; _ } -> (
                      match parameter position with
                      | Term.VLam (_, body)
                        when not (Term.free_in 0 body.Term.body) ->
                          closed
                            (force st
                               (instantiate st body
                                  (Term.VDef (Term.erased, []))))
                      | _ -> Null)
                  | _ -> Null)
              | _ -> Null)
          | Some _, _, _ -> Null
          | None, Term.VSort (Term.VUniverse level), [] ->
              map (level_successor st level) result
          | _ when slot <> 0 -> Null
          | None, Term.VPi (_, Term.VDef (id, []), body), [ arg ]
            when id = data && not (Term.free_in 0 body.Term.body) ->
              closed (force st (instantiate st body arg))
          | None, result, [] -> closed result
          | _ -> Null))
  | _ -> Null

(* A homogeneous identity family has exactly one nullary constructor.
   Check the universe telescope too. The level will be passed to Kan
   operations, so the shape of the indices alone is insufficient. *)
and identity_family st data con =
  let relevant (b : Term.binder) = not (b.Term.erased || b.irrelevant) in
  match ((Term.global st data).Term.type_, (Term.global st con).Term.type_) with
  | ( Term.Pi
        ( a,
          Term.Def l,
          Term.Pi
            ( b,
              Term.Sort (Term.Universe (Term.Var 0)),
              Term.Pi
                ( c,
                  Term.Var 0,
                  Term.Pi (d, Term.Var 1, Term.Sort (Term.Universe (Term.Var 3)))
                ) ) ),
      Term.Pi
        ( e,
          Term.Def l',
          Term.Pi
            ( f,
              Term.Sort (Term.Universe (Term.Var 0)),
              Term.Pi
                ( g,
                  Term.Var 0,
                  Term.App
                    ( Term.App
                        ( Term.App
                            (Term.App (Term.Def id, Term.Var 2), Term.Var 1),
                          Term.Var 0 ),
                      Term.Var 0 ) ) ) ) ) ->
      id = data && l = Term.level_type && l' = l
      && List.for_all relevant [ a; b; c; d; e; f; g ]
  | _ -> false

(* Open the actual signature at fresh variables. Only the first split,
   with plain binders through the proof argument, is eligible. *)
and identity_split st data fn =
  let rec walk i tree ty =
    Term.tick st;
    match (tree, force st ty) with
    | Term.Bind next, Term.VPi (b, domain, c)
      when not (b.Term.irrelevant || b.erased) -> (
        let result = instantiate st c (Term.VRigid (i, [])) in
        match (next, observed st (force st domain)) with
        | ( Term.Split { slot; data = d; branches; _ },
            Term.VDef
              ( id,
                [
                  Term.EApp { Term.operand_raw = Term.VRigid (y, []) };
                  Term.EApp { Term.operand_raw = Term.VRigid (x, []) };
                  Term.EApp carrier;
                  Term.EApp l;
                ] ) )
          when i = slot && slot >= 3 && d = data && id = d && x + 1 = y -> (
            let carrier = force_operand st carrier in
            let l = force_operand st l in
            let carrier =
              match carrier with
              | Term.VRigid (a, []) when a < x -> (
                  match force st l with
                  | Term.VRigid (v, []) when v < a -> Some (`Term a)
                  | Term.VLevel (_, []) -> Some (`Term a)
                  | _ -> None)
              | _ -> (
                  match force st carrier with
                  | Term.VSort (Term.VUniverse _) -> Some `Type
                  | _ -> None)
            in
            match (carrier, Iarray.get branches 0) with
            | Some carrier, Some (0, body) ->
                Some (slot, x, carrier, c.Term.body, force st result, body)
            | _ -> None)
        | _ -> walk (i + 1) next result)
    | _ -> None
  in
  let root = Term.global st fn in
  match root.Term.definition with
  | Term.Function { Term.tree = Some tree; _ } when not root.sealed ->
      walk 0 tree root.type_value
  | _ -> None

(* At extent zero the constructor clause of trD corrects the varying
   index with two walls. Transport of an existing trX first slides its
   index along the incoming line. Keep each resulting empty composition
   in the count until the target of elimination is known. *)
and identity_line st names level carrier base kind =
  let b = Build.create () in
  let cap = Build.capture b in
  let l = cap level and a = cap carrier and x = cap base in
  let side v = Build.lambda ~irrelevant:true "o" (fun _ -> v) in
  let neg v = Build.global names.Term.negation <@> v in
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
    Build.lambda "i"
      (fun i ->
        let face =
          Build.applied (Build.global names.endpoints.max) [ neg i; i ]
        in
        let wall =
          Build.lambda "j" (fun j ->
              let u, v = walls j in
              Build.applied
                (Build.global st.Term.faces.union)
                [ l; neg i; i; side a; side u; side v ])
        in
        Build.applied
          (Build.global st.faces.hcomp)
          [ l; a; face; wall; bottom i ])
      0
  in
  eval st (Build.environment b) body

(* Only admit closed point or type constants as endpoints. In particular,
   avoid comparing unrelated arguments of an arbitrary stuck application
   by record eta before inspecting its signature. *)
and same_endpoint st u v =
  match (force st u, force st v) with
  | Term.VCon (a, []), Term.VCon (b, []) | Term.VDef (a, []), Term.VDef (b, [])
    ->
      a = b
  | _ -> false

and identity_index st names data con endpoint proof =
  let same = same_endpoint st in
  let eq a x y value =
    match observed st value with
    | Term.VDef
        ( d,
          [
            Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
            Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
            Term.EApp { Term.operand_raw = Term.VRigid (t, []) };
            _;
          ] ) ->
        d = data && a = t && l = x && r = y
    | _ -> false
  in
  let rec view fuel v =
    Term.tick st;
    if fuel = 0 then None
    else
      match force st v with
      | Term.VDef
          ( head,
            [ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] )
        when let face = force_operand st face in
             head = st.Term.faces.transport
             && interval_endpoint st (force st face) = Some Term.Interval_zero
        -> (
          let base = force_operand st base in
          let family = force_operand st family in
          let #(size, line) = open_record_line st family in
          match (line, force st base) with
          | ( Term.VDef
                ( id,
                  [
                    Term.EApp y; Term.EApp x; Term.EApp carrier; Term.EApp level;
                  ] ),
              Term.VCon (c, []) )
            when let x = force_operand st x in
                 let carrier = force_operand st carrier in
                 let level = force_operand st level in
                 id = data && c = con
                 && rigid_bound st level = 0
                 && rigid_bound st x = 0
                 && rigid_bound st carrier = 0
                 && same x endpoint
                 &&
                 match transport_line st names size (force st carrier) with
                 | `Base -> true
                 | _ -> false ->
              let y = force_operand st y in
              let x = force_operand st x in
              let carrier = force_operand st carrier in
              let level = force_operand st level in
              Term.charge st size;
              let make = identity_line st names level carrier x in
              Some (make, make (`Correct (abstract_line st size y)), 0, carrier)
          | _ -> None)
      | Term.VBlocked (fn, spine, blocker) when blocker = Term.rigid && fn >= 0
        -> (
          match (identity_split st data fn, spine) with
          | ( Some (n, x, `Term a, _, result, Term.Body (Term.Con constructor)),
              Term.EApp p :: Term.EApp r :: Term.EApp l :: rest )
            when let r = force_operand st r in
                 let l = force_operand st l in
                 n = x + 2
                 && constructor = con
                 && eq a (x + 1) x result
                 && List.compare_length_with rest x = 0
                 && same r endpoint && same l endpoint -> (
              let p = force_operand st p in
              match view (fuel - 1) p with
              | Some (make, k, 0, carrier) ->
                  Some (make, make (`Reverse k), 0, carrier)
              | _ -> None)
          | ( Some
                ( n,
                  x,
                  `Term a,
                  _,
                  Term.VPi (b, dom, c),
                  Term.Bind (Term.Body (Term.Var 0)) ),
              Term.EApp q
              :: Term.EApp p
              :: Term.EApp z
              :: Term.EApp r
              :: Term.EApp l
              :: rest )
            when let z = force_operand st z in
                 let r = force_operand st r in
                 let l = force_operand st l in
                 n = x + 3
                 && (not (b.Term.erased || b.irrelevant))
                 && eq a (x + 1) (x + 2) (force st dom)
                 && eq a x (x + 2)
                      (force st (instantiate st c (Term.VRigid (n + 1, []))))
                 && List.compare_length_with rest x = 0
                 && same z endpoint && same l endpoint && same r endpoint -> (
              let q = force_operand st q in
              let p = force_operand st p in
              match (view (fuel - 1) p, view (fuel - 1) q) with
              | Some (make, k, m, carrier), Some (_, h, n, _)
                when (3 * m) + n + 2 <= 16 ->
                  let slide p = make (`Slide p) in
                  let shift p = make (`Correct (slide p)) in
                  let rec repeat n p =
                    if n = 0 then p
                    else (
                      Term.tick st;
                      repeat (n - 1) (shift p))
                  in
                  (* Each outer composition transports the right proof in,
                      transports the result out and composes once. The
                      constructor clause itself adds two transports. *)
                  let combined = make (`Combine (k, slide (repeat m h))) in
                  Some (make, repeat (m + 1) combined, (3 * m) + n + 2, carrier)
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
  (* Check the head on neutral inputs. A result family computing
     by case analysis on the transported value is not sufficient. *)
  let rec codomain i n result value =
    Term.tick st;
    match force st value with
    | Term.VPi (_, _, c) when n > 0 ->
        codomain (i + 1) (n - 1) result (instantiate st c (Term.VRigid (i, [])))
    | Term.VDef (d, _) when n = 0 && d = result -> ()
    | _ -> raise Constructor_tag.Unknown
  in
  let rec tag depth moved d v =
    if depth = 0 then raise Constructor_tag.Unknown;
    Term.tick st;
    match force st v with
    | Term.VCon (c, xs)
      when moved
           && (Term.constructor_info st c).Term.datatype = d
           && List.compare_length_with xs
                (Term.constructor_info st c).Term.fields
              = 0 ->
        c
    | Term.VDef
        (f, [ Term.EApp base; Term.EApp face; Term.EApp line; Term.EApp _ ])
      when f = st.Term.faces.transport -> (
        let base = force_operand st base in
        let face = force_operand st face in
        let line = force_operand st line in
        Constructor_tag.require
          (interval_endpoint st (force st face) = Some Term.Interval_zero);
        (* A neutral base has no observable tag. Look for the point
           before opening any families or codomains along the way. *)
        let c = tag (depth - 1) true d base in
        Constructor_tag.indexed st d;
        let size = transport_bound st line in
        match force st (apply st line (Term.VRigid (size, []))) with
        | Term.VDef (head, Term.EApp _ :: Term.EApp _ :: params) when head = d
          ->
            Constructor_tag.require
              (List.for_all
                 (function
                   | Term.EApp v ->
                       let v = force_operand st v in
                       not (mentions_parent st size v)
                   | _ -> false)
                 params);
            c
        | _ -> raise Constructor_tag.Unknown)
    | Term.VBlocked (f, sp, k) when k = Term.rigid && f >= 0 ->
        let count, src, branches =
          Constructor_tag.split st 0 (Constructor_tag.root st f)
        in
        Constructor_tag.require
          ((Constructor_tag.ordinary st src).Term.indices = 2
          && List.compare_length_with sp 65 <= 0
          && List.for_all (function Term.EApp _ -> true | _ -> false) sp);
        let n = List.length sp in
        Constructor_tag.require (n = count || n = count + 1);
        (* Spines store the latest argument first. *)
        let arg =
          match List.nth sp (n - count) with
          | Term.EApp v ->
              let v = force_operand st v in
              v
          | _ -> raise Constructor_tag.Unknown
        in
        let c = tag (depth - 1) moved src arg in
        Constructor_tag.indexed st src;
        codomain 0 n d (Term.global st f).Term.type_value;
        Constructor_tag.select st src branches c (n - count) d
    | _ -> raise Constructor_tag.Unknown
  in
  try
    let n, src, branches =
      Constructor_tag.split st 0 (Constructor_tag.root st id)
    in
    Constructor_tag.require (n = slot + 1 && src = data);
    match Constructor_tag.target st n (Term.global st id).Term.type_ with
    | Term.Def d ->
        let info = Constructor_tag.ordinary st d in
        Constructor_tag.require
          (info.Term.parameters = 0 && info.indices = 0
          && Array.length info.constructors <= 32
          && Array.for_all
               (fun c -> (Term.constructor_info st c).Term.fields = 0)
               info.constructors
          &&
          match (Term.global st d).Term.type_value with
          | Term.VSort (Term.VUniverse _) -> true
          | _ -> false);
        let c = tag 32 false data scrutinee in
        Constructor_tag.points st d info;
        let source = Constructor_tag.ordinary st data in
        if source.Term.indices = 0 then Constructor_tag.points st data source;
        let out = Constructor_tag.select st data branches c 0 d in
        This (eval st [] (Term.Con out))
    | _ -> Null
  with Constructor_tag.Unknown -> Null

and split_index_transport st fn data slot env args =
  let root = Term.global st fn in
  let info = Term.datatype_info st data in
  match
    ( (Term.global st st.Term.faces.transport).Term.definition,
      env,
      info.Term.constructors )
  with
  | ( Term.Primitive (Term.Kan (Term.Transport, names)),
      proof :: y :: x :: _,
      [| con |] )
    when (not
            ((Term.global st data).Term.sealed
           || (Term.global st con).Term.sealed))
         && (not (rewriting_active st))
         && info.defined && (not info.record) && info.indices = 1
         && info.parameters = 3
         && identity_family st data con
         && path_transport_ready st names -> (
      let proof = force_operand st proof in
      let y = force_operand st y in
      let x = force_operand st x in
      match identity_split st data fn with
      | Some (n, i, carrier, result, codomain, branch)
        when n = slot && i = slot - 2 && same_endpoint st x y -> (
          match (carrier, identity_index st names data con x proof) with
          | `Term a, Some (make, index, depth, _) ->
              eliminate_index st root fn slot a env args branch result codomain
                names make x index
                (Term.VCon (con, []))
                depth
          | `Type, Some (_, index, 0, carrier) ->
              eliminate_type_index st names slot branch result codomain carrier
                x index args
          | _ -> Null)
      | _ -> Null)
  | _ -> Null

(* The identity eliminator at Set takes a value from the starting type to
   the final type. Its trX clause transports the argument in the fixed
   starting fiber, then transports the result along the corrected index. *)
and eliminate_type_index st names slot branch result codomain carrier x index
    args =
  match (branch, result, codomain, force st carrier) with
  | ( Term.Bind (Term.Body (Term.Var 0)),
      Term.Pi (_, Term.Var 2, Term.Var 2),
      Term.VPi (binder, Term.VRigid (from, []), body),
      Term.VSort (Term.VUniverse level) )
    when from = slot - 2
         && (not (binder.Term.erased || binder.irrelevant))
         &&
         match force st (instantiate st body (Term.VRigid (slot + 1, []))) with
         | Term.VRigid (into, []) -> into = slot - 1
         | _ -> false ->
      let b = Build.create () in
      let level = Build.capture b level in
      let source = Build.capture b x and index = Build.capture b index in
      let const value = Build.lambda "i" (fun _ -> value) in
      let tr line value =
        Build.applied
          (Build.global st.Term.faces.transport)
          [ const level; line; Build.global names.Term.endpoints.zero; value ]
      in
      let term = (tr index (tr (const source) (fun _ -> Term.Var 0))) 1 in
      let cast =
        Term.VLam (binder, { Term.env = Build.environment b; body = term })
      in
      This (apply_all st cast args)
  | _ -> Null

(* Empty compositions disappear on concrete point constructors whose
   only fields are natural literals. Retain a neutral application for
   other targets until full composition on datatypes is available. *)
and closed_point st v =
  match force st v with
  | Term.VCon (id, fields) ->
      let info = Term.constructor_info st id in
      let ty = Term.datatype_info st info.Term.datatype in
      (not
         ((Term.global st id).Term.sealed
        || (Term.global st info.datatype).Term.sealed))
      && ty.Term.defined && (not ty.record) && ty.indices = 0
      && ty.parameters = 0
      && List.compare_length_with fields info.fields = 0
      && List.for_all
           (fun f ->
             let f = force_operand st f in
             match force st f with
             | Term.VLit (Term.Nat _ | Term.Wide_nat _) -> true
             | _ -> false)
           fields
  | _ -> false

and eliminate_index st root fn slot a env args branch result codomain names make
    x index base depth =
  match (result, branch, env, args) with
  | ( Term.Pi
        (_, Term.App (Term.Var 3, Term.Var 2), Term.App (Term.Var 4, Term.Var 2)),
      Term.Bind (Term.Body (Term.Var 0)),
      _ :: _ :: _ :: motive :: prefix,
      arg :: rest ) -> (
      let motive = force_operand st motive in
      let rec target type_ = function
        | [] -> (
            match force st type_ with
            | Term.VPi (_, Term.VPi (_, _, c), _)
              when not (Term.free_in 0 c.Term.body) -> (
                match force st (instantiate st c x) with
                | Term.VSort (Term.VUniverse l) -> This l
                | _ -> Null)
            | _ -> Null)
        | a :: more -> (
            let a = force_operand st a in
            Term.tick st;
            match force st type_ with
            | Term.VPi (_, _, c) -> target (instantiate st c a) more
            | _ -> Null)
      in
      match target root.Term.type_value (List.rev prefix) with
      | Null -> Null
      | This l ->
          let zero = Term.VDef (names.Term.endpoints.zero, []) in
          let const v =
            Term.VLam
              ( Term.explicit "i",
                {
                  Term.env = [ { Term.operand_raw = v } ];
                  Term.body = Term.Var 1;
                } )
          in
          let line =
            Term.VLam
              ( Term.explicit "i",
                {
                  Term.env =
                    [
                      { Term.operand_raw = motive };
                      { Term.operand_raw = index };
                    ];
                  Term.body =
                    Term.App (Term.Var 1, Term.App (Term.Var 2, Term.Var 0));
                } )
          in
          let tr line v =
            apply_global st st.Term.faces.transport [ const l; line; zero; v ]
          in
          let value = tr line (tr (const (apply st motive x)) arg) in
          (* Here P x and P y coincide. On a concrete ordinary
              datatype transport in the fixed type is the identity, and
              its empty composites compute field by field. *)
          if depth = 0 || closed_point st value then
            This (apply_all st value rest)
          else Null)
  | Term.App (Term.App (_, Term.Var 2), Term.Var 1), _, _ :: _ :: _ :: prefix, _
    when depth = 0 && a = slot - 3 ->
      let path =
        match observed st codomain with
        | Term.VDef
            ( p,
              [
                Term.EApp { Term.operand_raw = Term.VRigid (r, []) };
                Term.EApp { Term.operand_raw = Term.VRigid (l, []) };
                Term.EApp fam;
                _;
              ] )
          when p = st.faces.path && l = slot - 2 && r = slot - 1 -> (
            let fam = force_operand st fam in
            match force st (apply st fam (Term.VRigid (slot + 1, []))) with
            | Term.VRigid (v, []) -> v = a
            | _ -> false)
        | _ -> false
      in
      if not path then Null
      else
        let start = apply_global st fn (rev_values st prefix [ x; x; base ]) in

        let i =
          Term.VRigid (max (rigid_bound st start) (rigid_bound st x), [])
        in
        if same_endpoint st (apply st start i) x then
          This (apply_all st (make (`Correct index)) args)
        else Null
  | _ -> Null

and run st id tree env size arguments all =
  match tree with
  | Term.Body body -> leaf_body st id body env arguments
  | Term.Bind rest -> (
      match arguments with
      | argument :: remaining ->
          let #(tree, env, size, surplus) =
            bind_call rest
              ({ Term.operand_raw = argument } :: env)
              (size + 1) remaining
          in
          run st id tree env size surplus all
      | [] -> stuck_run st id all (Term.VDef (id, Term.spine_of all)))
  | Term.Bound (term, rest) ->
      run st id rest
        ({ Term.operand_raw = eval st env term } :: env)
        (size + 1) arguments all
  | Term.Unreachable | Term.Copattern _ ->
      stuck_run st id all (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | Term.Split_literal { slot; cases; fallback } ->
      run_literal st id slot cases fallback env size arguments all
  | Term.Split { slot; data; branches; _ } -> (
      let input = read_cell st env (size - 1 - slot) in
      let scrutinee = force st input in
      (* The stuck call keeps its original arguments. Remember one input
         that forced through a solution to another flexible head, before
         any special handling of higher inductive constructors. *)
      (match (input, scrutinee) with
      | Term.VFlex _, Term.VFlex _
        when input != scrutinee && can_reuse_opening st ->
          st.scope.flexible_scrutinee <- This input
      | _ -> ());
      (* A higher inductive split observes the point of a transported
         path. Open it here so a resulting composition reaches the same
         branches as an explicit one. Keep ordinary path application lazy. *)
      let scrutinee =
        match scrutinee with
        | Term.VDef (elim, [ Term.EApp point; Term.EApp path; _; _; _; _ ])
          when elim >= 0
               && elim = st.Term.faces.path_elim
               &&
               match force_operand st path with
               | Term.VDef (head, spine) ->
                   head >= 0 && head = st.faces.transport
                   && size = slot + 1
                   && (not (Term.global st data).Term.sealed)
                   && st.operand_capture = None
                   && (not (rewriting_active st))
                   && has_path_branch st
                        (Term.datatype_info st data).Term.constructors branches
                        0
                   && path_transport st head spine
               | _ -> false ->
            let point = force_operand st point in
            let path = force_operand st path in
            Term.enter st;
            let result = force st (apply st path point) in
            st.depth <- st.depth - 1;
            result
        | _ -> scrutinee
      in
      let branch ordinal fields =
        match Iarray.get branches ordinal with
        | Some (_, Term.Bound (Term.Var 0, Term.Body body)) ->
            (* Bind the newest value before charging the body. A nullary
               branch takes it from the environment surrounding the split. *)
            let value =
              match fields with field :: _ -> field | [] -> Term.lookup env 0
            in
            Term.tick st;
            let result =
              match body with
              | Term.Var 0 | Term.Var 1 -> force_operand st value
              | Term.Con _ | Term.Def _ | Term.Lit _ | Term.Meta _ ->
                  eval st [] body
              | Term.App (Term.App (Term.Def target, Term.Var 0), Term.Var 2)
                when target = id -> (
                  match all with
                  | Term.VLit (Term.Nat m) :: Term.VLit (Term.Nat n) :: _
                    when m > 0 && n > 0 && diagonal_leaf st id body ->
                      let pairs = min m n in
                      apply_global st id
                        [
                          Term.VLit (Term.Nat (m - pairs));
                          Term.VLit (Term.Nat (n - pairs));
                        ]
                  | _ -> leaf_eval st id (value :: push_fields fields env) body)
              | _ -> leaf_eval st id (value :: push_fields fields env) body
            in
            apply_all st result arguments
        | Some (count, subtree) ->
            run st id subtree (push_fields fields env) (size + count) arguments
              all
        | None ->
            stuck_run st id all
              (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      in
      (* A polymorphic hcomp can retain a solved implicit argument in
         its spine. Observe only that carrier before selecting the
         datatype's composition clause. Keep the original stuck call. *)
      let matching_carrier comp = function
        | Term.VDef (head, _) -> head = data
        | Term.VFlex (meta, _) as carrier
          when comp >= 0 && comp = st.faces.hcomp && st.operand_capture = None
               && (not (rewriting_active st))
               && Term.meta_solved st meta -> (
            Term.tick st;
            match force st carrier with
            | Term.VDef (head, _) -> head = data
            | _ -> false)
        | _ -> false
      in
      match scrutinee with
      | Term.VCon (constructor, fields) ->
          branch (Term.constructor_info st constructor).Term.ordinal fields
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
        when st.nat_zero >= 0 ->
          if Term.natural_zero number then
            branch (Term.constructor_info st st.nat_zero).Term.ordinal []
          else
            branch (Term.constructor_info st st.nat_suc).Term.ordinal
              [ { Term.operand_raw = Term.VLit (Term.natural_pred number) } ]
      | _ when Term.eta_record st data ->
          let info = Term.datatype_info st data in
          let fields = ref [] in
          Array.iteri
            (fun field projection ->
              fields :=
                {
                  Term.operand_raw =
                    (if Term.irrelevant_field info field then
                       Term.VDef (Term.erased, [])
                     else project st scrutinee field projection);
                }
                :: !fields)
            info.Term.projections;
          branch 0 !fields
      | Term.VFlex (meta, _) ->
          stuck_run st id all (Term.VBlocked (id, Term.spine_of all, meta))
      | (Term.VDef (head, _) | Term.VBlocked (head, _, _))
        when st.faces.transport >= 0
             && size = slot + 1
             && slot >= 3
             && (head = st.faces.transport
                ||
                match scrutinee with
                | Term.VBlocked (_, _, k) -> k = Term.rigid
                | _ -> false)
             && (Term.datatype_info st data).Term.indices = 1 -> (
          match split_index_transport st id data slot env arguments with
          | This result -> result
          | Null ->
              stuck_run st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | (Term.VBlocked _ | Term.VDef _) as v
        when st.faces.transport >= 0 && id >= 0 && slot < 64
             && size = slot + 1
             && arguments = [] && st.operand_capture = None
             && (not (rewriting_active st))
             && Constructor_tag.candidate st data v -> (
          match observed_tag st id data slot v with
          | This result -> result
          | Null ->
              stuck_run st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VBlocked (_, _, blocker) ->
          stuck_run st id all (Term.VBlocked (id, Term.spine_of all, blocker))
      | Term.VDef
          ( comp,
            [
              Term.EApp base;
              Term.EApp sides;
              Term.EApp face;
              Term.EApp carrier;
              _;
            ] )
        when let carrier = force_operand st carrier in
             size = slot + 1 && matching_carrier comp carrier -> (
          let base = force_operand st base in
          let sides = force_operand st sides in
          let face = force_operand st face in
          match
            split_composition st id data comp face sides base arguments slot env
              None
          with
          | This value -> value
          | Null ->
              stuck_run st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VDef _ -> (
          match path_constructor st scrutinee with
          | Some (constructor, fields, _)
            when (Term.constructor_info st constructor).Term.datatype = data ->
              branch (Term.constructor_info st constructor).Term.ordinal fields
          | _ ->
              stuck_run st id all
                (Term.VBlocked (id, Term.spine_of all, Term.rigid)))
      | Term.VRigid _ ->
          stuck_run st id all
            (Term.VBlocked (id, Term.spine_of all, Term.rigid))
      | _ -> raise (Term.Internal "split on a non-data value"))

(* A leaf of a function with demand sites looks for demand heads while it
   runs, including in the calls it makes. *)
and[@inline] leaf_body st id body env arguments =
  if demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match case_body st body env arguments with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else case_body st body env arguments

and leaf_eval st id env body =
  if demand_leaf st id then (
    st.Term.demand_depth <- st.demand_depth + 1;
    match eval st env body with
    | value ->
        st.demand_depth <- st.demand_depth - 1;
        value
    | exception error ->
        st.demand_depth <- st.demand_depth - 1;
        raise error)
  else eval st env body

and[@inline never] run_literal st id slot cases fallback env size arguments all
    =
  match force st (read_cell st env (size - 1 - slot)) with
  | Term.VLit literal ->
      let branch =
        literal_branch st cases fallback literal 0 (Iarray.length cases)
      in
      run st id branch env size arguments all
  | Term.VFlex (meta, _) ->
      stuck_run st id all (Term.VBlocked (id, Term.spine_of all, meta))
  | Term.VBlocked (_, _, blocker) ->
      stuck_run st id all (Term.VBlocked (id, Term.spine_of all, blocker))
  | Term.VRigid _ | Term.VDef _ ->
      stuck_run st id all (Term.VBlocked (id, Term.spine_of all, Term.rigid))
  | _ -> raise (Term.Internal "split on a non-literal value")

and instantiate st closure argument =
  instantiate_body st closure.Term.env closure.body argument

and instantiate_body st env body argument = apply_body st env body argument []

and apply_all st fn = function
  | [] -> fn
  | argument :: rest -> apply_from st fn argument rest

and apply_from st fn argument rest =
  match fn with
  | Term.VLam (_, { Term.env; Term.body }) ->
      apply_body st env body argument rest
  | _ -> apply_all st (apply st fn argument) rest

(* Consecutive lambdas share one depth slot until the final body returns.
   A variable body selects an existing value. Other bodies need the environment
   extended with exactly the consumed prefix, including for partial application. *)
and apply_body st env body argument rest =
  Term.enter st;
  let #(value, surplus) =
    match (body, rest) with
    | Term.Lam (_, inner), next :: more ->
        let #(leaf, last, tail, distance) = curried_leaf inner next more 1 in
        (* [distance] is the index of the outermost supplied binder. The
           intervening arguments occur in reverse de Bruijn order in [rest]. *)
        let value =
          match leaf with
          | Term.Var 0 -> last
          | Term.Var i when i = distance -> argument
          | Term.Var i when i > distance -> read_cell st env (i - distance - 1)
          | Term.Var i when i > 0 -> Term.lookup rest (distance - i - 1)
          | leaf ->
              eval st
                (bind_prefix ({ Term.operand_raw = argument } :: env) rest tail)
                leaf
        in
        #(value, tail)
    | _ ->
        let value =
          match body with
          | Term.Var 0 -> argument
          | Term.Var index -> read_cell st env (index - 1)
          | body -> eval st ({ Term.operand_raw = argument } :: env) body
        in
        #(value, rest)
  in

  st.Term.depth <- st.depth - 1;
  apply_all st value surplus

(* The ordinary argument after an interval belongs to the branch.
   Its two faces are the endpoint functions at that same argument. *)
and path_constructor st value =
  match observed st value with
  | Term.VDef
      ( head,
        [
          Term.EApp (arg as arg_operand);
          Term.EApp (i as i_operand);
          Term.EApp { Term.operand_raw = Term.VCon (id, fields) };
          Term.EApp y;
          Term.EApp x;
          _;
          _;
        ] )
    when st.Term.globals.(head).Term.definition = Term.Primitive Term.Path_apply
    ->
      let arg = force_operand st arg in
      let i = force_operand st i in
      let y = force_operand st y in
      let x = force_operand st x in
      Some
        ( id,
          arg_operand :: i_operand :: fields,
          Line_faces (i, apply st x arg, apply st y arg) )
  | value -> direct_path_constructor st value

and apply st fn argument =
  match fn with
  | Term.VField_transport (id, spine) ->
      Term.VField_transport
        (id, Term.EApp { Term.operand_raw = argument } :: spine)
  | Term.VCall (_, _, result) when st.scope.reading_line ->
      apply st result argument
  | Term.VCall (id, spine, result) ->
      remember_call st id
        (Term.EApp { Term.operand_raw = argument } :: spine)
        (apply st result argument)
  | Term.VLam (_, closure) -> instantiate st closure argument
  | Term.VRigid (level, spine) ->
      Term.VRigid (level, Term.EApp { Term.operand_raw = argument } :: spine)
  | Term.VCon (constructor, fields) ->
      if constructor = st.Term.nat_suc then
        match force st argument with
        | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n) ->
            Term.VLit (Term.natural_add n (Term.Nat 1))
        | _ -> Term.VCon (constructor, [ { Term.operand_raw = argument } ])
      else Term.VCon (constructor, { Term.operand_raw = argument } :: fields)
  | Term.VDef (id, spine) -> (
      match st.globals.(id).Term.definition with
      | Term.Primitive Term.Path_apply
        when List.compare_length_with spine 6 >= 0 ->
          (* A neutral path at an interior point stays neutral under
             further eliminations, including a projected function. *)
          Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.Primitive (Term.Kan _ | Term.Partial_union _ | Term.Sub_out _)
        when List.exists
               (function Term.EProj _ -> true | Term.EApp _ -> false)
               spine ->
          (* The argument belongs to a field of the neutral result. Replaying
             it as an argument to the primitive would lose the projection. *)
          Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.Function _ | Term.Primitive _ ->
          apply_global st id
            (arguments_of st
               (Term.EApp { Term.operand_raw = argument } :: spine))
      | Term.Axiom
        when rewriting_active st
             && List.for_all
                  (function Term.EApp _ -> true | Term.EProj _ -> false)
                  spine ->
          apply_global st id
            (arguments_of st
               (Term.EApp { Term.operand_raw = argument } :: spine))
      | _ -> Term.VDef (id, Term.EApp { Term.operand_raw = argument } :: spine))
  | Term.VFlex _ | Term.VBlocked _ -> (
      match force st fn with
      | Term.VFlex (meta, spine) ->
          Term.VFlex (meta, Term.EApp { Term.operand_raw = argument } :: spine)
      | Term.VBlocked (id, spine, blocker) ->
          Term.VBlocked
            (id, Term.EApp { Term.operand_raw = argument } :: spine, blocker)
      | reduced -> apply st reduced argument)
  | Term.VPi _ | Term.VSort _ | Term.VLit _ | Term.VLevel _ ->
      raise (Term.Internal "applied a value that is not a function")

(* A TC continuation receives a checked operand along with its ordinary
   value. Key its syntax by the fresh environment cell, so equal values
   in different bindings never share syntax. *)
and apply_with_operand st fn argument operand =
  match st.Term.operand_capture with
  | None -> apply st fn argument
  | Some capture -> (
      match force st fn with
      | Term.VLam (_, closure) ->
          let env = { Term.operand_raw = argument } :: closure.Term.env in

          remember_operand st capture (Term.Bound_operand env) operand;
          Term.enter st;
          let value = eval st env closure.body in
          st.depth <- st.depth - 1;
          value
      | Term.VDef (id, spine) as fn
        when captures_continuation st capture id spine ->
          let computation = apply st fn argument in
          remember_operand st capture (Term.Application_operand computation)
            operand;
          computation
      | fn -> apply st fn argument)

and arguments_of st spine = reverse_arguments st [] spine

(* A constructor under a few transports is worth projecting now. Keeping
   the record intact there can repeat the whole reduction at each use of
   a field. Inspect only the latest argument and never force a blocker.
   This chooses when to evaluate. Both routes use the same field rule. *)
and constructor_argument st id spine =
  let rec concrete remaining = function
    | Term.VCon _ -> true
    | Term.VDef (op, [ Term.EApp base; Term.EApp _; Term.EApp _; Term.EApp _ ])
    | Term.VBlocked
        (op, [ Term.EApp base; Term.EApp _; Term.EApp _; Term.EApp _ ], _)
      when op = id && remaining > 0 ->
        let base = force_operand st base in
        Term.tick st;
        concrete (remaining - 1) base
    | _ -> false
  in
  match spine with
  | Term.EApp argument :: _ ->
      let argument = force_operand st argument in
      concrete 8 argument
  | _ -> false

(* The trX clause for a cast of transported reflexivity moves the
   input in the starting fiber and then along the corrected index.
   A direct field of a fixed parameterless datatype is unchanged by
   both moves. Never expose the rest of the record or the proof. *)
and project_identity_cast st fn prefix con family motive arg projection =
  let data = (Term.constructor_info st con).Term.datatype in
  let info = Term.datatype_info st data in
  let cast () =
    match identity_split st data fn with
    | Some
        ( n,
          x,
          `Term _,
          Term.Pi
            ( b,
              Term.App (Term.Var 3, Term.Var 2),
              Term.App (Term.Var 4, Term.Var 2) ),
          _,
          Term.Bind (Term.Body (Term.Var 0)) ) ->
        n = prefix + 3 && x = n - 2 && not (b.Term.erased || b.irrelevant)
    | _ -> false
  in
  let fixed_parameters () =
    let #(size, line) = open_record_line st family in
    match line with
    | Term.VDef (d, [ Term.EApp _; Term.EApp x; Term.EApp a; Term.EApp l ])
      when d = data ->
        let x = force_operand st x in
        let a = force_operand st a in
        let l = force_operand st l in
        not
          (mentions_parent st size l || mentions_parent st size a
         || mentions_parent st size x)
    | _ -> false
  in
  let constant = function
    | Term.EApp ty -> (
        match force_operand st ty with
        | Term.VDef (ty, []) when ty >= 0 -> (
            let d = Term.global st ty in
            match (d.Term.definition, d.type_value) with
            | ( Term.Datatype
                  {
                    parameters = 0;
                    indices = 0;
                    record = false;
                    defined = true;
                    _;
                  },
                Term.VSort (Term.VUniverse _) ) ->
                not d.sealed
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let direct head params =
    match (Term.global st head).Term.definition with
    | Term.Datatype entry
      when entry.Term.defined && entry.record && entry.eta
           && Array.length entry.transport_parameters > 0
           && Array.length entry.projections > 0
           && entry.projections.(0) = projection
           && entry.parameters <= 32
           && List.compare_length_with params entry.parameters = 0
           && List.for_all (function Term.EApp _ -> true | _ -> false) params
      -> (
        match entry.transport_parameters.(0) with
        | Term.Type_parameter pos when pos >= 0 && pos < entry.parameters ->
            constant (List.nth params (entry.parameters - pos - 1))
        | _ -> false)
    | _ -> false
  in
  if
    info.defined && (not info.record) && info.indices = 1 && info.parameters = 3
    && (not (Term.global st data).Term.sealed)
    && (not (Term.global st con).Term.sealed)
    && Array.length info.constructors = 1
    && info.constructors.(0) = con
    && identity_family st data con
    && cast () && fixed_parameters ()
  then
    let #(_, record) = open_record_line st motive in
    match record with
    | Term.VDef (head, params)
      when head >= 0
           && (not (Term.global st head).Term.sealed)
           && direct head params ->
        This (project st arg 0 projection)
    | _ -> Null
  else Null

and project st record field projection =
  match record with
  | Term.VField_transport (id, spine)
    when st.Term.call_inference = Term.Unique
         && st.operand_capture = None
         && (not (rewriting_active st))
         && not (constructor_argument st id spine) ->
      Term.VField_transport (id, Term.EProj (field, projection) :: spine)
  | Term.VField_transport (id, spine) ->
      project st (force_field_transport st id spine) field projection
  | Term.VCall (_, _, result) -> project st result field projection
  | Term.VCon (_, fields) ->
      force_operand st (Term.field_at fields (List.length fields - 1 - field))
  | Term.VRigid (level, spine) ->
      Term.VRigid (level, Term.EProj (field, projection) :: spine)
  | Term.VDef
      ( id,
        (( [
             Term.EProj _;
             Term.EApp base;
             Term.EApp face;
             Term.EApp family;
             Term.EApp _;
           ]
         | [ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] )
         as spine) )
    when match st.globals.(id).Term.definition with
         | Term.Primitive (Term.Kan (Term.Transport, _)) -> true
         | _ -> false ->
      let base = force_operand st base in
      let face = force_operand st face in
      let family = force_operand st family in
      Term.enter st;
      let result =
        project_transport st ~defer:true id spine family face base field
          projection
      in
      st.depth <- st.depth - 1;
      result
  | Term.VDef
      ( id,
        ([
           Term.EApp base;
           Term.EApp sides;
           Term.EApp face;
           Term.EApp carrier;
           Term.EApp _;
         ] as spine) )
    when id >= 0 && id = st.faces.hcomp && st.operand_capture = None
         && not (rewriting_active st) -> (
      match force_operand st carrier with
      | Term.VDef (head, parameters)
        when head >= 0 && not st.globals.(head).Term.sealed ->
          let base = force_operand st base in
          let sides = force_operand st sides in
          let face = force_operand st face in
          Term.enter st;
          let result =
            project_composition st id spine head parameters face sides base
              field projection
          in
          st.depth <- st.depth - 1;
          result
      | _ -> Term.VDef (id, Term.EProj (field, projection) :: spine))
  | Term.VDef (id, spine) ->
      Term.VDef (id, Term.EProj (field, projection) :: spine)
  | Term.VFlex _ | Term.VBlocked _ -> (
      match force st record with
      | Term.VFlex (meta, spine) ->
          Term.VFlex (meta, Term.EProj (field, projection) :: spine)
      | Term.VBlocked (id, spine, blocker) -> (
          let mapped =
            match spine with
            | Term.EApp arg
              :: Term.EApp cast
              :: Term.EApp _ :: Term.EApp _
              :: Term.EApp motive
              :: prefix
              when blocker = Term.rigid && id >= 0 && field = 0 -> (
                match observed st (force_operand st cast) with
                | Term.VDef
                    ( transport,
                      [
                        Term.EApp { Term.operand_raw = Term.VCon (con, []) };
                        Term.EApp face;
                        Term.EApp family;
                        Term.EApp _;
                      ] )
                  when let face = force_operand st face in
                       transport >= 0
                       && transport = st.faces.transport
                       && (match (Term.global st transport).Term.definition with
                          | Term.Primitive (Term.Kan (Term.Transport, names)) ->
                              path_transport_ready st names
                          | _ -> false)
                       && st.operand_capture = None
                       && (not (rewriting_active st))
                       && List.compare_length_with prefix 32 <= 0
                       && List.for_all
                            (function Term.EApp _ -> true | _ -> false)
                            prefix
                       && interval_endpoint st (force st face)
                          = Some Term.Interval_zero ->
                    let arg = force_operand st arg in
                    let family = force_operand st family in
                    let motive = force_operand st motive in
                    Term.enter st;
                    let result =
                      project_identity_cast st id (List.length prefix) con
                        family motive arg projection
                    in
                    st.depth <- st.depth - 1;
                    result
                | _ -> Null)
            | [ Term.EApp composition ] when blocker = Term.rigid && id >= 0
              -> (
                match observed st (force_operand st composition) with
                | Term.VDef
                    ( comp,
                      [
                        Term.EApp base;
                        Term.EApp sides;
                        Term.EApp face;
                        Term.EApp { Term.operand_raw = Term.VDef (data, _) };
                        Term.EApp _;
                      ] )
                  when comp >= 0 && data >= 0 && comp = st.faces.hcomp
                       && st.operand_capture = None ->
                    let base = force_operand st base in
                    let sides = force_operand st sides in
                    let face = force_operand st face in
                    Term.enter st;
                    let result =
                      split_composition st id data comp face sides base [] 0 []
                        (Some (field, projection))
                    in
                    st.depth <- st.depth - 1;
                    result
                | _ -> Null)
            | _ -> Null
          in
          match mapped with
          | This value -> value
          | Null -> (
              match
                if blocker = Term.rigid then project_copattern st id spine field
                else None
              with
              | Some value -> value
              | None ->
                  Term.VBlocked
                    (id, Term.EProj (field, projection) :: spine, blocker)))
      | reduced -> project st reduced field projection)
  | _ -> raise (Term.Internal "projected a value that is not a record")

(* Project a homogeneous composition at a universe-valued record field.
   A direct parameter supplies its level. Project the partial element
   at its original interval and face witness as well as the base. *)
and project_composition st id spine head parameters face sides base field
    projection =
  let stuck () = Term.VDef (id, Term.EProj (field, projection) :: spine) in
  let rec follow remaining type_ args =
    Term.tick st;
    match (force st type_, args) with
    | Term.VPi (_, domain, c), arg :: rest -> (
        if remaining > 0 then follow (remaining - 1) (instantiate st c arg) rest
        else
          match (force st domain, force st arg) with
          | Term.VSort (Term.VUniverse level), Term.VSort (Term.VUniverse _) ->
              let wall =
                Term.VLam
                  ( Term.explicit "i",
                    {
                      Term.env = [ { Term.operand_raw = sides } ];
                      Term.body =
                        Term.Lam
                          ( { (Term.explicit "o") with Term.irrelevant = true },
                            Term.Proj
                              ( Term.App
                                  (Term.App (Term.Var 2, Term.Var 1), Term.Var 0),
                                field,
                                projection ) );
                    } )
              in
              apply_global st id
                [ level; arg; face; wall; project st base field projection ]
          | _ -> stuck ())
    | _ -> stuck ()
  in
  match st.Term.globals.(head).Term.definition with
  | Term.Datatype info
    when info.Term.record && info.defined && info.eta
         && field < Array.length info.transport_parameters
         && info.projections.(field) = projection
         && List.compare_length_with parameters info.parameters = 0
         && List.for_all
              (function Term.EApp _ -> true | _ -> false)
              parameters -> (
      match info.transport_parameters.(field) with
      | Term.Type_parameter pos ->
          follow pos st.globals.(head).Term.type_value
            (arguments_of st parameters)
      | _ -> stuck ())
  | _ -> stuck ()

(* Within one evaluation the stuck transport and its projections often
   open the same record family. Reuse only the opened type. Each field
   must still pass the record, telescope and dependency checks below. *)
and remember_line st family size line =
  let cache = st.Term.scope in
  match line with
  | Term.VDef (head, _) when can_reuse_opening st -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype { Term.record = true; _ } ->
          let index = cache.Term.line_count mod Array.length cache.lines in
          cache.lines.(index) <- Some (family, size, line);
          cache.line_count <- cache.line_count + 1
      | _ -> ())
  | _ -> ()

and open_record_line st family =
  let open_line () =
    let size = transport_bound st family in
    let line = force st (apply st family (Term.VRigid (size, []))) in
    remember_line st family size line;
    #(size, line)
  in
  let cache = st.Term.scope in
  if can_reuse_opening st then
    let rec find i =
      if i < 0 then open_line ()
      else
        match cache.Term.lines.(i) with
        | Some (original, size, line) when original == family ->
            Term.tick st;
            #(size, line)
        | _ -> find (i - 1)
    in
    find (min (Array.length cache.lines) cache.line_count - 1)
  else open_line ()

(* Transport the second component of a dependent pair at empty extent.
   At i its type is B i (transp (λ j → A (i ∧ j)) (~ i) a).
   Close the three open lines before capturing the base. Its free
   variables need not be among those of the type family. *)
and transport_second st id (names : Term.kan_names) size face la a lb b first
    second =
  Term.charge st size;
  let env =
    List.init size (fun i ->
        { Term.operand_raw = Term.VRigid (size - 1 - i, []) })
  in
  let ordinary value =
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = quote_line st (size + 1) value } )
  in
  let line = close_transport_line st size ordinary in
  let point =
    Term.App
      (Term.App (Term.Def names.Term.endpoints.min, Term.Var 1), Term.Var 0)
  in
  let along index =
    Term.Lam (Term.explicit "j", Term.App (Term.Var index, point))
  in
  let filler =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def id)
      [
        along 2;
        along 3;
        Term.App (Term.Def names.negation, Term.Var 0);
        Term.Var 4;
      ]
  in
  let family =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env =
            [
              { Term.operand_raw = line la };
              { Term.operand_raw = line a };
              { Term.operand_raw = line b };
              { Term.operand_raw = first };
            ];
          Term.body = Term.App (Term.App (Term.Var 3, Term.Var 0), filler);
        } )
  in
  apply_global st id [ line lb; family; face; second ]

(* A field type can be a parameter or a family applied to an earlier
   projection. When both the family and its universe ignore that
   projection, transport needs no filler for the earlier field. *)
and project_transport st ~defer id spine family face base field projection =
  with_line_bounds st (fun () ->
      project_transport_line st ~defer id spine family face base field
        projection)

and project_transport_line st ~defer id spine family face base field projection
    =
  let parent =
    match spine with
    | Term.EProj (index, name) :: _ -> Some (index, name)
    | _ -> None
  in
  let stuck () = Term.VDef (id, Term.EProj (field, projection) :: spine) in
  let #(size, record) = open_record_line st family in
  let move type_ arg =
    match force st type_ with
    | Term.VSort (Term.VUniverse level) ->
        let base =
          match parent with
          | None -> base
          | Some (index, name) -> project st base index name
        in
        transport_field st id size face level arg
          { Term.operand_raw = project st base field projection }
    | _ -> stuck ()
  in
  let dependent first a codomain arg =
    match (first, st.Term.globals.(id).Term.definition) with
    | Some (fst, level, args), Term.Primitive (Term.Kan (Term.Transport, names))
      when names.Term.negation >= 0 && names.endpoints.min >= 0
           && st.operand_capture = None
           && (not (rewriting_active st))
           && interval_endpoint st (force st face) = Some Term.Interval_zero
      -> (
        match
          force st (instantiate st codomain (Term.VDef (Term.erased, [])))
        with
        | Term.VSort (Term.VUniverse lb) ->
            Term.charge st (List.length args);
            let la =
              eval st
                (List.rev_map (fun value -> { Term.operand_raw = value }) args)
                level
            in
            transport_second st id names size face la a lb arg
              (project st base 0 fst)
              (project st base field projection)
        | _ -> stuck ())
    | _ -> stuck ()
  in
  let rec follow first remaining type_ args =
    Term.tick st;
    match (force st type_, args) with
    | Term.VPi (_, domain, _), arg :: _ when remaining = 0 -> (
        match force st domain with
        | Term.VPi (_, a, codomain) when not (Term.free_in 0 codomain.Term.body)
          -> (
            match force st arg with
            | Term.VLam (_, body) when not (Term.free_in 0 body.Term.body) ->
                let unused = Term.VDef (Term.erased, []) in
                move
                  (instantiate st codomain unused)
                  (instantiate st body unused)
            | Term.VDef (head, args) when constant_family st head args ->
                let unused = Term.VDef (Term.erased, []) in
                move (instantiate st codomain unused) (apply st arg unused)
            | _ -> dependent first a codomain arg)
        | domain -> move domain arg)
    | Term.VPi (_, _, closure), arg :: rest ->
        follow first (remaining - 1) (instantiate st closure arg) rest
    | _ -> stuck ()
  in
  (* The second projection may discard the dependency of its parent.
     Open the parent on a fresh record. Neither the final field domain
     nor its universe may mention this record. *)
  let target =
    match (parent, record) with
    | None, _ -> record
    | Some (index, outer), Term.VDef (head, params)
      when not st.globals.(head).Term.sealed -> (
        match st.globals.(head).Term.definition with
        | Term.Datatype info
          when info.Term.record && info.eta && info.defined
               && index < Array.length info.transport_parameters
               && info.projections.(index) = outer
               && List.compare_length_with params info.parameters = 0
               && List.for_all
                    (function Term.EApp _ -> true | _ -> false)
                    params ->
            let rec instantiate_args t = function
              | [] -> force st t
              | a :: rest -> (
                  Term.tick st;
                  match force st t with
                  | Term.VPi (_, _, c) ->
                      instantiate_args (instantiate st c a) rest
                  | _ -> Term.VDef (Term.erased, []))
            in
            instantiate_args st.globals.(outer).Term.type_value
              (arguments_of st params @ [ Term.VRigid (size + 1, []) ])
        | _ -> Term.VDef (Term.erased, []))
    | _ -> Term.VDef (Term.erased, [])
  in
  match target with
  | Term.VDef (head, parameters) when not st.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype info
        when info.Term.record && info.defined
             && field < Array.length info.transport_parameters
             && (info.eta
                || parent = None
                   &&
                   match info.transport_parameters.(field) with
                   | Term.Function_field _ -> true
                   | _ -> false)
             && info.transport_parameters.(field) <> Term.Needs_filler
             && info.projections.(field) = projection
             && List.compare_length_with parameters info.parameters = 0
             && List.for_all
                  (function Term.EApp _ -> true | _ -> false)
                  parameters -> (
          match info.transport_parameters.(field) with
          | Term.Needs_filler -> stuck ()
          | (Term.Family_parameter _ | Term.Type_parameter _)
            when parent <> None ->
              stuck ()
          | Term.Family_parameter { position; first_level } ->
              let args = arguments_of st parameters in
              let first = Some (info.projections.(0), first_level, args) in
              follow first position st.globals.(head).Term.type_value args
          | Term.Type_parameter position ->
              follow None position st.globals.(head).Term.type_value
                (arguments_of st parameters)
          | Term.Function_field _
            when defer && parent = None
                 && st.call_inference = Term.Unique
                 && st.operand_capture = None
                 && not (rewriting_active st) ->
              Term.VField_transport (id, Term.EProj (field, projection) :: spine)
          | Term.Independent_field { level; domain }
          | Term.Function_field { level; domain } ->
              Term.charge st info.parameters;
              let env =
                { Term.operand_raw = Term.VDef (Term.erased, []) }
                :: List.map
                     (function
                       | Term.EApp arg -> arg
                       | _ -> raise (Term.Internal "record argument"))
                     parameters
              in

              let level, domain = (eval st env level, eval st env domain) in
              if
                parent <> None
                && (mentions_parent st (size + 1) level
                   || mentions_parent st (size + 1) domain)
              then stuck ()
              else move (Term.VSort (Term.VUniverse level)) domain)
      | _ -> stuck ())
  | _ -> stuck ()

(* A definition by copatterns applied to all of its arguments is stuck until
   it is projected; the projection runs the function of that field. *)
and project_copattern st id spine field =
  match st.Term.globals.(id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> (
      let rec reach tree = function
        | [] -> (
            match tree with
            | Term.Copattern { fields; _ } -> Some fields
            | _ -> None)
        | Term.EApp _ :: rest -> (
            match tree with Term.Bind tree -> reach tree rest | _ -> None)
        | Term.EProj _ :: _ -> None
      in
      match reach tree (List.rev spine) with
      | Some fields when field < Iarray.length fields ->
          Term.tick st;
          let auxiliary = Iarray.get fields field in
          if auxiliary = Term.erased then Some (Term.VDef (Term.erased, []))
          else Some (apply_global st auxiliary (arguments_of st spine))
      | _ -> None)
  | _ -> None

and apply_elim st value = function
  | Term.EApp argument ->
      let argument = force_operand st argument in
      apply st value argument
  | Term.EProj (field, projection) -> project st value field projection

and apply_spine st value spine =
  match spine with
  | [] -> value
  | elim :: rest -> apply_elim st (apply_spine st value rest) elim

and reapply st id spine =
  (* Run a stuck function again: leading applications, then the remainder. *)
  let rec split arguments = function
    | Term.EApp value :: rest ->
        let value = force_operand st value in
        split (value :: arguments) rest
    | rest -> (List.rev arguments, rest)
  in
  let arguments, rest = split [] (List.rev spine) in
  List.fold_left (apply_elim st) (apply_global st id arguments) rest

(* Only an observation needs the transported function. Keep its checked
   projection through application and readback. Replay the suffix in
   source order and disable deferral of this particular projection. *)
and force_field_transport st id spine =
  let rec replay rest = function
    | Term.EProj (field, projection)
      :: ([ Term.EApp base; Term.EApp face; Term.EApp family; Term.EApp _ ] as
          prefix) ->
        let base = force_operand st base in
        let face = force_operand st face in
        let family = force_operand st family in
        Term.enter st;
        let fn =
          project_transport st ~defer:false id prefix family face base field
            projection
        in
        let result = List.fold_left (apply_elim st) fn rest in
        st.Term.depth <- st.depth - 1;
        result
    | elim :: tail ->
        Term.tick st;
        replay (elim :: rest) tail
    | [] -> raise (Term.Internal "malformed transported field")
  in
  Term.tick st;
  replay [] spine

and force st value =
  match value with
  | Term.VField_transport (id, spine) ->
      force st (force_field_transport st id spine)
  | Term.VCall (_, _, result) -> force st result
  | Term.VDef (id, [ Term.EApp tail; Term.EApp count ]) when left_addition st id
    -> (
      match (force_operand st tail, force_operand st count) with
      | ( (Term.VRigid _ as tail),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as count) ) ->
          Term.tick st;
          if Term.natural_zero count then tail
          else
            Term.VCon
              ( st.Term.nat_suc,
                [
                  {
                    Term.operand_raw = offset id (Term.natural_pred count) tail;
                  };
                ] )
      | _ -> value)
  (* Agda's fast reducer handles zero and suc before constructor rewriting. *)
  | Term.VCon (id, fields)
    when st.rewriting.constructor_heads && id <> st.nat_suc && id <> st.nat_zero
    -> (
      match Term.rewrite_rules_for st id with
      | [] -> value
      (* Agda 2.8.0's matcher requires a complete substitution. The
         constructor's parameters are absent from its fields. *)
      | _ when (Term.constructor_info st id).Term.parameters <> 0 -> value
      | rules ->
          try_rewrite st (rev_values st fields []) (List.length fields) value
            Term.rigid rules)
  | Term.VSort Term.VLevel_universe when not st.level_universe -> Term.set_zero
  | Term.VFlex (meta, spine) -> (
      match st.metas.(meta).Term.solution with
      | Some solution -> force st (apply_spine st solution spine)
      | None -> value)
  | Term.VBlocked (id, spine, blocker) ->
      (* Run the match again only once what it waited for has arrived, so
         every repetition makes progress; each one also costs a step. *)
      if blocker >= 0 then
        if st.metas.(blocker).Term.solution = None then value
        else (
          Term.tick st;
          force st (reapply st id spine))
      else if Term.is_undefined blocker then
        match st.globals.(Term.undefined_function blocker).Term.definition with
        | Term.Function { Term.tree = Some _; _ } ->
            Term.tick st;
            force st (reapply st id spine)
        | _ -> value
      else value
  | Term.VLevel (constant, atoms) ->
      if List.for_all (fun (atom, _) -> force st atom == atom) atoms then value
      else
        List.fold_left
          (fun level (atom, offset) ->
            level_maximum st level (level_shift st (force st atom) offset))
          (Term.VLevel (constant, []))
          atoms
  | _ -> value

and level_view st value =
  let #(constant, atoms) = level_parts st value in
  (constant, atoms)

and level_parts st value =
  match force st value with
  | Term.VLevel (constant, atoms) -> #(constant, atoms)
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
  | _ -> Term.VLevel (constant, atoms)

and level_shift st value offset =
  if offset = 0 then value
  else
    match force st value with
    | Term.VLevel (constant, atoms) ->
        level_make (constant + offset)
          (List.map (fun (atom, existing) -> (atom, existing + offset)) atoms)
    (* The shifted atom already dominates the shifted zero constant. *)
    | atom -> Term.VLevel (0, [ (atom, offset) ])

and level_successor st value = level_shift st value 1

and level_maximum st left right =
  let #(left_constant, left_atoms) = level_parts st left in
  let #(right_constant, right_atoms) = level_parts st right in
  let rec insert atoms atom offset =
    match atoms with
    | [] -> [ (atom, offset) ]
    | ((other, existing) as entry) :: rest ->
        if same_atom st atom other then
          if existing >= offset then atoms else (other, offset) :: rest
        else
          let inserted = insert rest atom offset in
          if inserted == rest then atoms else entry :: inserted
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
  | Term.VRigid (left, []), Term.VRigid (right, [])
  | Term.VFlex (left, []), Term.VFlex (right, []) ->
      Term.tick st;
      left = right
  | (Term.VRigid (_, []) | Term.VFlex (_, [])), (Term.VRigid _ | Term.VFlex _)
  | (Term.VRigid _ | Term.VFlex _), (Term.VRigid (_, []) | Term.VFlex (_, []))
    ->
      Term.tick st;
      false
  | _ ->
      Term.equal_terms
        (quote st Term.unknown_level left)
        (quote st Term.unknown_level right)

(* A transported function alone can be read back from its source spine.
   A projection after its applications observes the returned record. Expose
   the field before quoting it even when more arguments follow it. *)
and field_result st = function
  | Term.EProj _ :: [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] ->
      false
  | Term.EProj _ :: _ -> true
  | Term.EApp _ :: rest ->
      Term.tick st;
      field_result st rest
  | [] -> raise (Term.Internal "malformed transported field")

(* Keep the unevaluated literal prefix for readback. Constructor
   consumers use [force] and expose one successor at a time. *)
and force_for_quote st = function
  | Term.VField_transport (_, spine) as value when field_result st spine ->
      force st value
  | (Term.VField_transport _ | Term.VDef _) as value -> value
  | value -> force st value

and quote st level value = quote_part st None level value

(* Test the same occurrence as [free_in 0 (quote st (parent + 1) value)].
   Quotation shifts the index under binders, but the parent's rigid
   level stays fixed. Include the terms on Pi binders as [free_in] does. *)
and mentions_parent st parent value =
  if st.Term.operand_capture = None && not (rewriting_active st) then
    let query = Parent parent in
    let rec visit level value = readback_occurs st query visit level value in
    visit (parent + 1) value
  else Term.free_in 0 (quote st (parent + 1) value)

and readback_occurs st query visit level value =
  Term.enter st;
  let occurs value = visit level value in
  let argument = function
    | Term.EApp arg ->
        let arg = force_operand st arg in
        occurs arg
    | Term.EProj _ -> false
  in
  let body closure =
    visit (level + 1) (instantiate st closure (Term.VRigid (level, [])))
  in
  let found =
    match force_for_quote st value with
    | Term.VCall _ -> assert false
    | Term.VRigid (i, spine) ->
        (match query with
        | Parent parent -> i = parent
        | Pending _ | Calls _ -> false)
        || List.exists argument spine
    | Term.VFlex (id, spine) ->
        (match query with
        | Pending p -> p id
        | Parent _ -> false
        | Calls _ -> true)
        || List.exists argument spine
    | Term.VDef (id, spine)
    | Term.VField_transport (id, spine)
    | Term.VBlocked (id, spine, _) ->
        (match query with Calls member -> member id | _ -> false)
        || List.exists argument spine
    | Term.VCon (_, fields) ->
        List.exists
          (fun field ->
            let field = force_operand st field in
            occurs field)
          fields
    | Term.VLam (_, closure) -> body closure
    | Term.VPi (binder, domain, closure) ->
        (match query with
        | Parent _ ->
            Term.binder_uses
              (fun term -> occurs (eval st closure.Term.env term))
              binder
        | Pending _ | Calls _ -> false)
        || occurs domain || body closure
    | Term.VSort (Term.VUniverse v | Term.VProposition v | Term.VStrict v) ->
        occurs v
    | Term.VLevel (_, atoms) -> List.exists (fun (atom, _) -> occurs atom) atoms
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          )
    | Term.VLit _ ->
        false
  in
  st.Term.depth <- st.depth - 1;
  found

(* A transport line quotes the image of every call. Do not construct
   inference spines for calls made while opening its binders. Keep lossy
   reduction rules active and isolate this read from reusable openings
   and split observations, which can outlive quotation. *)
and quote_line st level value =
  if st.Term.operand_capture <> None || rewriting_active st then
    quote st level value
  else
    let table = Some (Recent.create ()) in
    if st.call_inference <> Term.Lossy || st.scope.reading_line then
      quote_part st table level value
    else (
      st.scope.reading_line <- true;
      match quote_part st table level value with
      | result ->
          st.scope.reading_line <- false;
          result
      | exception error ->
          st.scope.reading_line <- false;
          raise error)

and quote_part st recent level value =
  Term.enter st;
  let term =
    match recent with
    | None -> quote_node st recent level value
    | Some table ->
        Recent.read table level value ~captures:Recent.Same_environment
          ~hit:(fun () -> ())
          (fun () -> quote_node st recent level value)
  in
  st.Term.depth <- st.depth - 1;
  term

and quote_node st recent level value =
  match force_for_quote st value with
  | Term.VCall _ -> assert false
  | Term.VRigid (variable, _)
    when (variable < 0 || variable >= level)
         &&
         match recent with
         | Some table -> table.Recent.solution >= 0
         | None -> false ->
      raise Exit
  | Term.VFlex (meta, _)
    when match recent with
         | Some table -> table.Recent.solution = meta
         | None -> false ->
      raise Exit
  | Term.VRigid (variable, spine) ->
      quote_spine st recent level (Term.var (level - variable - 1)) spine
  | Term.VFlex (meta, spine) ->
      quote_spine st recent level (Term.Meta meta) spine
  | Term.VDef (id, spine)
  | Term.VField_transport (id, spine)
  | Term.VBlocked (id, spine, _) ->
      quote_spine st recent level (Term.Def id) spine
  | Term.VCon (constructor, fields) ->
      List.fold_right
        (fun field head ->
          let field = force_operand st field in
          Term.App (head, quote_part st recent level field))
        fields (Term.Con constructor)
  | Term.VLam (binder, closure) ->
      Term.Lam
        ( binder,
          quote_part st recent (level + 1)
            (instantiate st closure (Term.VRigid (level, []))) )
  | Term.VPi (binder, type_, closure) ->
      Term.Pi
        ( Term.map_binder_terms
            (fun tactic ->
              quote_part st recent level (eval st closure.Term.env tactic))
            binder,
          quote_part st recent level type_,
          quote_part st recent (level + 1)
            (instantiate st closure (Term.VRigid (level, []))) )
  | Term.VSort (Term.VUniverse sort) ->
      Term.Sort (Term.Universe (quote_part st recent level sort))
  | Term.VSort (Term.VProposition sort) ->
      Term.Sort (Term.Proposition (quote_part st recent level sort))
  | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
  | Term.VSort (Term.VStrict sort) ->
      Term.Sort (Term.Strict (quote_part st recent level sort))
  | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
  | Term.VSort (Term.VProposition_omega sort) ->
      Term.Sort (Term.Proposition_omega sort)
  | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
  | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
  | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
  | Term.VLit literal -> Term.Lit literal
  | Term.VLevel (constant, atoms) ->
      level_term constant
        (List.map
           (fun (atom, offset) -> (quote_part st recent level atom, offset))
           atoms)

and quote_spine st recent level head spine =
  match spine with
  | [] -> head
  | Term.EApp argument :: rest ->
      let argument = force_operand st argument in
      let fn = quote_spine st recent level head rest in
      Term.App (fn, quote_part st recent level argument)
  | Term.EProj (field, projection) :: rest ->
      Term.Proj (quote_spine st recent level head rest, field, projection)

(* For the identity substitution, a well-scoped readback without the
   target meta is already the solution body. On either failed check let
   ordinary renaming distinguish a rigid cycle, a flexible occurrence and
   optional transport levels. Only this read owns any completed subterms. *)
let quote_full_solution st meta level value =
  match value with
  | (Term.VCon _ | Term.VDef (_, _ :: _))
    when st.Term.faces.path >= 0 && st.operand_capture = None
         && st.call_inference <> Term.Lossy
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
        mutable value : Term.value;
        mutable term : Term.term;
      }
    | Rotate of Recent.t

  type t = {
    overflow : overflow;
    (* -1 marks an empty slot. *)
    mutable levels : int array;
    mutable values : Term.value array;
    mutable terms : Term.term array;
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
      | Siblings ->
          Last { level = -1; value = Term.VLit (Term.Nat 0); term = Term.Var 0 }
      | Faces -> Rotate (Recent.create ())
    in
    {
      overflow;
      levels = Array.make initial_capacity (-1);
      values = Array.make initial_capacity (Term.VLit (Term.Nat 0));
      terms = Array.make initial_capacity (Term.Var 0);
      count = 0;
    }

  (* The structural hash reads a bounded prefix of the value. Equal hashes
     need not mean the same value: lookups compare identities. *)
  let hash_key value level = Hashtbl.hash value lxor (level * 0x9e37_79b9)

  (* A cubical line can reopen the same binder, code and environment in
     a new lambda wrapper. Use the identity test of the line reader for
     completed entries, keeping ordinary and captured reads unchanged. *)
  let[@inline] same table a b =
    match table.overflow with
    | Discard -> a == b
    | Last _ | Rotate _ -> Recent.same_value a b

  let find table ~hash value level =
    let mask = Array.length table.levels - 1 in
    let rec probe index remaining =
      if remaining = 0 then Null
      else
        let found = Array.unsafe_get table.levels index in
        if found < 0 then Null
        else if
          found = level
          && same table (Array.unsafe_get table.values index) value
        then This (Array.unsafe_get table.terms index)
        else probe ((index + 1) land mask) (remaining - 1)
    in
    match probe (hash land mask) max_probes with
    | This _ as found -> found
    | Null -> (
        match table.overflow with
        | Last x when x.level = level && Recent.same_value x.value value ->
            This x.term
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
      table.values <- Array.make (2 * capacity) (Term.VLit (Term.Nat 0));
      table.terms <- Array.make (2 * capacity) (Term.Var 0);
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
    | Term.VDef (id, []) -> (
        match query with Calls member -> member id | _ -> false)
    | Term.VRigid (_, [])
    | Term.VCon (_, [])
    | Term.VLit _
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          ) ->
        false
    | _ ->
        share_read quotation level value
          (fun () -> readback_occurs st query visit level value)
          (fun table hash found ->
            if not found then
              Quoted.add table ~hash value level (Term.Def Term.erased))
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
  Term.map_binder_terms
    (fun tactic -> quote st level (eval st closure.Term.env tactic))
    binder

exception Escaping_argument

let rec quote_shared st quotation level value =
  match value with
  | Term.VRigid (variable, _)
    when quotation.retain_calls && (variable < 0 || variable >= level) ->
      raise Escaping_argument
  | Term.VRigid (variable, []) -> Term.var (level - variable - 1)
  | Term.VCon (constructor, []) when not st.Term.rewriting.constructor_heads ->
      Term.Con constructor
  | Term.VDef (id, []) -> Term.Def id
  | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
  | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
  | Term.VSort (Term.VProposition_omega sort) ->
      Term.Sort (Term.Proposition_omega sort)
  | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
  | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
  | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
  | Term.VLit literal -> Term.Lit literal
  | _ ->
      share_read quotation level value
        (fun () -> read_back st quotation level value)
        (fun table hash term -> Quoted.add table ~hash value level term)
        Fun.id

and read_back st quotation level value =
  Term.enter st;
  let term =
    match
      match value with
      | Term.VCall _ when quotation.retain_calls -> value
      | _ -> force_for_quote st value
    with
    | Term.VCall (id, spine, _) ->
        Term.tick st;
        quote_elims st quotation level (Term.Def id) spine
    | Term.VRigid (variable, spine) ->
        if quotation.retain_calls && (variable < 0 || variable >= level) then
          raise Escaping_argument;
        quote_elims st quotation level (Term.var (level - variable - 1)) spine
    | Term.VFlex (meta, spine) ->
        quote_elims st quotation level (Term.Meta meta) spine
    | Term.VDef (id, spine)
    | Term.VField_transport (id, spine)
    | Term.VBlocked (id, spine, _) ->
        quote_elims st quotation level (Term.Def id) spine
    | Term.VCon (constructor, fields) ->
        List.fold_right
          (fun field head ->
            let field = force_operand st field in
            Term.App (head, quote_shared st quotation level field))
          fields (Term.Con constructor)
    | Term.VLam (binder, closure) ->
        Term.Lam
          ( binder,
            quote_shared st quotation (level + 1)
              (instantiate st closure (Term.VRigid (level, []))) )
    | Term.VPi (binder, type_, closure) ->
        Term.Pi
          ( Term.map_binder_terms
              (fun tactic ->
                quote_shared st quotation level
                  (eval st closure.Term.env tactic))
              binder,
            quote_shared st quotation level type_,
            quote_shared st quotation (level + 1)
              (instantiate st closure (Term.VRigid (level, []))) )
    | Term.VSort (Term.VUniverse sort) ->
        Term.Sort (Term.Universe (quote_shared st quotation level sort))
    | Term.VSort (Term.VProposition sort) ->
        Term.Sort (Term.Proposition (quote_shared st quotation level sort))
    | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
    | Term.VSort (Term.VStrict sort) ->
        Term.Sort (Term.Strict (quote_shared st quotation level sort))
    | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
    | Term.VSort (Term.VProposition_omega sort) ->
        Term.Sort (Term.Proposition_omega sort)
    | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
    | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
    | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
    | Term.VLit literal -> Term.Lit literal
    | Term.VLevel (constant, atoms) ->
        level_term constant
          (List.map
             (fun (atom, offset) ->
               (quote_shared st quotation level atom, offset))
             atoms)
  in
  st.Term.depth <- st.depth - 1;
  term

and quote_elims st quotation level head spine =
  match spine with
  | [] -> head
  | Term.EApp argument :: rest ->
      let argument = force_operand st argument in
      let fn = quote_elims st quotation level head rest in
      Term.App (fn, quote_shared st quotation level argument)
  | Term.EProj (field, projection) :: rest ->
      Term.Proj (quote_elims st quotation level head rest, field, projection)

let quote st level value =
  let table =
    if
      st.Term.faces.path >= 0 && st.operand_capture = None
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
    st.Term.call_inference = Term.Lossy
    && st.operand_capture = None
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
  match (st.Term.operand_capture, fn) with
  | Some capture, Term.VDef (id, (_ :: _ as spine)) -> (
      let alias head =
        match st.globals.(head).Term.definition with
        | Term.Function
            {
              Term.tree = Some (Term.Body (Term.Def target));
              Term.builtin = None;
              _;
            } ->
            target = id && Term.rewrite_rules_for st head = []
        | _ -> false
      in
      let rec aligned source spine tree =
        match (source, spine, tree) with
        | Term.App (head, _), Term.EApp _ :: rest, Term.Bind tree ->
            Term.tick st;
            aligned head rest tree
        | Term.Def head, [], Term.Bind (Term.Body body)
          when head = id || alias head ->
            Some body
        | _ -> None
      in
      let rec remember source cells =
        match (source, cells) with
        | Term.App (head, body), _ :: rest ->
            remember_operand st capture (Term.Bound_operand cells)
              { Term.env; Term.body };
            remember head rest
        | _ -> ()
      in
      match st.globals.(id).Term.definition with
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
        when Term.rewrite_rules_for st id = [] -> (
          match aligned source spine tree with
          | None -> ordinary ()
          | Some body ->
              let cells =
                List.map
                  (function Term.EApp x -> x | Term.EProj _ -> assert false)
                  spine
              in
              remember source cells;
              Term.enter st;
              let result =
                case_body st body ({ Term.operand_raw = hole } :: cells) []
              in

              st.depth <- st.depth - 1;
              result)
      | _ -> ordinary ())
  | _ -> ordinary ()
