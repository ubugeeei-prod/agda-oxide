module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Lines = Eval_lines
module Operands = Eval_operands
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* One use of [transp] on a saturated constructor of the datatype [head].
   [source] is the line of types and [parameters] is the datatype's spine
   where that line meets the fresh point [size]. *)
type move = {
  engine : Operands.engine;
  st : Term.t;
  transport : int;
  names : Term.kan_names;
  size : int;
  face : Term.value;
  source : Term.value;
  head : int;
  parameters : Term.spine;
  constructor : int;
  fields : Term.operand list;
  info : Term.constructor;
  entry : Term.global;
}

let relevant (b : Term.binder) = not (b.Term.erased || b.irrelevant)

(* Quoted operands and rewrite rules may observe the transport itself. *)
let unobserved st =
  st.Term.operand_capture = None && not (Operands.rewriting_active st)

let rebuild m fields = Term.VCon (m.constructor, fields)

let transport_field m level arg field =
  Lines.transport_field m.engine m.st m.transport m.size m.face level arg field

(* The type of the constructor below its datatype parameters. *)
let field_telescope m =
  let rec skip n type_ =
    match type_ with
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick m.st;
        skip (n - 1) body
    | _ -> type_
  in
  skip m.info.Term.parameters m.entry.Term.type_

(* Whether [term] applies the datatype to its own parameters in
   declaration order, seen from under [offset] extra binders. *)
let repeats_parameters m offset term =
  let rec original offset n = function
    | Term.App (fn, Term.Var index) when n > 0 && index = offset ->
        Term.tick m.st;
        original (offset + 1) (n - 1) fn
    | Term.Def target -> n = 0 && target = m.head
    | _ -> false
  in
  original offset m.info.Term.parameters term

(* A bare [λ i → D i] can eta-contract to [D], whose transport
   stays neutral. For nested fields, require a constant family,
   an explicit path elimination or a reversed coordinate. *)
let explicit_line m =
  match m.source with
  | Term.VLam
      (_, { Term.body = Term.App (_, Term.App (Term.Def inv, Term.Var 0)); _ })
    ->
      inv >= 0 && inv = m.names.Term.negation
  | Term.VLam (_, closure) -> (
      match Fields.captured_path m.st closure.env closure.body with
      | This (Term.VLam _) -> true
      | _ ->
          not
            (Readback.mentions_parent m.engine m.st m.size
               (Term.VDef (m.head, m.parameters))))
  | _ -> false

(* Read argument [n] of a signature together with the universe level of its
   domain. Recover that level from its own arrow, or from the datatype
   result for an unchanged recursive application. *)
let rec typed_argument m n type_ args =
  let engine = m.engine and st = m.st in
  Term.tick st;
  match (engine.force st type_, args) with
  | Term.VSort (Term.VUniverse level), [] when n = 0 ->
      Some (level, Term.VDef (m.head, m.parameters))
  | Term.VPi (_, sort, _), arg :: _ when n = 0 -> (
      match engine.force st sort with
      | Term.VSort (Term.VUniverse level) -> Some (level, arg)
      | _ -> None)
  | Term.VPi (_, _, body), arg :: rest when n > 0 ->
      typed_argument m (n - 1) (engine.instantiate st body arg) rest
  | _ -> None

(* A field typed by a datatype parameter, which the constructor's type names
   by its de Bruijn [index] below the parameters. *)
let parameter m index =
  if index < 0 || index >= m.info.Term.parameters then None
  else
    typed_argument m
      (m.info.parameters - index - 1)
      m.entry.Term.type_value
      (Operands.arguments_of m.st m.parameters)

(* The only field that moves. Its domain is a parameter or another datatype
   whose parameters move along the same line. *)
let move_single m domain field =
  let st = m.st in
  let moved level arg =
    Term.enter st;
    let moved = transport_field m level arg field in
    st.Term.depth <- st.depth - 1;
    `Moved (rebuild m [ { Term.operand_raw = moved } ])
  in
  match field_telescope m with
  | Term.Pi (_, Term.Var index, _) -> (
      match parameter m index with
      | Some (level, arg) -> moved level arg
      | None -> `Stuck domain)
  | Term.Pi _ when unobserved st && explicit_line m -> (
      (* Instantiate the nested datatype's own sort to obtain the level
         of this field, keeping the moving parameters in the line. *)
      match Function.transport_line m.engine st m.names m.size domain with
      | `Data (owner, spine) when owner <> m.head -> (
          let args = Operands.arguments_of st spine in
          match
            typed_argument m (List.length args)
              (Term.global st owner).Term.type_value args
          with
          | Some (level, _) -> moved level domain
          | None -> `Stuck domain)
      | _ -> `Stuck domain)
  | _ -> `Stuck domain

(* The first of two moving fields: a parameter, or a projected type of the
   enclosing module. *)
let first_of_pair m domain env x = function
  | Term.Var i -> parameter m i
  | Term.Proj (Term.Var _, _, _) when explicit_line m -> (
      (* The module parameter is fixed but transport of a value in
         its projected type need not be the identity. *)
      match domain with
      | Term.VRigid (slot, [ Term.EProj _ ]) when slot < m.size -> (
          match x.Term.transport_levels with
          | Term.Closed_levels (d, _) -> Some (Term.VLevel (d, []), domain)
          | Term.Open_levels (d, _) -> Some (m.engine.eval m.st env d, domain)
          | Term.Unknown_levels -> None)
      | _ -> None)
  | _ -> None

(* The second of two moving fields: a parameter or the datatype itself. *)
let second_of_pair m = function
  | Term.Var j when j > 0 -> parameter m (j - 1)
  | t when repeats_parameters m 1 t ->
      typed_argument m m.info.Term.parameters
        (Term.global m.st m.head).Term.type_value
        (Operands.arguments_of m.st m.parameters)
  | _ -> None

(* In a product the second domain skips the first field. In a list
   the tail must repeat every parameter in declaration order. The
   result skips both fields. Neither case needs a dependent filler. *)
let move_pair m domain env first second =
  let st = m.st in
  match field_telescope m with
  | Term.Pi (x, first_type, Term.Pi (y, next, target))
    when relevant x && relevant y && repeats_parameters m 2 target -> (
      match
        (first_of_pair m domain env x first_type, second_of_pair m next)
      with
      | Some (l, a), Some (n, b) ->
          Term.enter st;
          let first = transport_field m l a first in
          let second = transport_field m n b second in
          st.Term.depth <- st.depth - 1;
          `Moved
            (rebuild m
               [ { Term.operand_raw = second }; { Term.operand_raw = first } ])
      | _ -> `Stuck domain)
  | _ -> `Stuck domain

(* A pending definition can block a direct parameter just
   like a rigid index. Keep that blocker on the transported
   field. A live meta must still block the whole call. *)
let blocks_call m blocker =
  m.info.Term.fields <> 1
  || blocker <> Term.rigid
     && not
          (Term.is_undefined blocker
          &&
          match field_telescope m with
          | Term.Pi (_, Term.Var _, _) -> true
          | _ -> false)

(* Move the first field whose own transport is not the identity. All the
   fields before it stay as they are. *)
let move_fields m type_ =
  let engine = m.engine and st = m.st in
  let rec check level type_ remaining =
    Term.tick st;
    match engine.force st type_ with
    | Term.VPi (binder, domain, codomain) when remaining > 0 -> (
        let domain = engine.force st domain in
        match Function.transport_line engine st m.names level domain with
        | `Base ->
            check (level + 1)
              (engine.instantiate st codomain (Term.VRigid (level, [])))
              (remaining - 1)
        | _ -> (
            match (domain, m.fields) with
            | Term.VFlex _, _ -> `Stuck domain
            | Term.VBlocked (_, _, blocker), _ when blocks_call m blocker ->
                `Stuck domain
            | _, [ field ] when relevant binder -> (
                match
                  engine.force st
                    (engine.instantiate st codomain (Term.VRigid (level, [])))
                with
                | Term.VDef (target, _) when target = m.head ->
                    move_single m domain field
                | _ -> `Stuck domain)
            | _, [ second; first ] when unobserved st ->
                move_pair m domain codomain.env first second
            | _ -> `Stuck domain))
    | Term.VDef (target, _) when target = m.head && remaining = 0 -> `Base
    | other -> `Stuck other
  in
  check (m.size + 1) type_ m.info.Term.fields

(* Parameters that the line leaves alone: older variables and levels. *)
let rec fixed_parameters m = function
  | [] -> true
  | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
    when i >= 0 && i < m.size ->
      Term.tick m.st;
      fixed_parameters m rest
  | Term.EApp { Term.operand_raw = Term.VLevel (_, []) } :: rest ->
      Term.tick m.st;
      fixed_parameters m rest
  | _ -> false

(* Transport [payload] along the constant line at [domain]. Its context may
   be larger than the line's, so close over the values directly. *)
let move_constantly m level domain payload =
  let st = m.st in
  let constant v =
    Term.VLam
      ( Term.explicit "i",
        { Term.env = [ { Term.operand_raw = v } ]; Term.body = Term.Var 1 } )
  in
  Term.enter st;
  let value =
    m.engine.apply_global st m.transport
      [
        constant level;
        constant domain;
        m.face;
        Operands.force_operand st payload;
      ]
  in
  st.depth <- st.depth - 1;
  value

(* At a fixed family parameter, a natural first field transports
   constantly. Open the next domain at the actual number and move
   the payload at the universe recorded on that arrow. *)
let move_indexed_payload m signature payload index =
  let engine = m.engine and st = m.st in
  let move level domain =
    let value = move_constantly m level domain payload in
    Some (rebuild m [ { Term.operand_raw = value }; index ])
  in
  match signature with
  | Term.VPi (first, input, body)
    when st.nat_suc >= 0 && relevant first && unobserved st
         && fixed_parameters m (Operands.observed_spine st m.parameters) -> (
      match engine.force st input with
      | Term.VDef (nat, [])
        when nat = (Term.constructor_info st st.nat_suc).Term.datatype -> (
          match
            engine.force st
              (engine.instantiate st body (Operands.force_operand st index))
          with
          | Term.VPi
              ( binder,
                (Term.VRigid (_, [ Term.EApp _; Term.EProj _ ]) as domain),
                result )
            when relevant binder -> (
              match binder.transport_levels with
              | Term.Closed_levels (d, _) -> move (Term.VLevel (d, [])) domain
              | Term.Open_levels (d, _) ->
                  move (engine.eval st result.Term.env d) domain
              | Term.Unknown_levels -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Whether [term] applies the datatype to as many arguments as it has
   parameters, whatever they are. *)
let saturates_head m term =
  let rec point n = function
    | Term.App (fn, _) when n > 0 ->
        Term.tick m.st;
        point (n - 1) fn
    | Term.Def target -> n = 0 && target = m.head
    | _ -> false
  in
  point m.info.Term.parameters term

(* Whether [fn] takes one more argument to become a saturated indexed
   datatype. The transport of such a payload remains neutral. In particular,
   do not recurse into both branches of a shared binary tree. *)
let awaits_last_index st fn =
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
  indexed 1 fn

let global_parameters m =
  List.for_all
    (function
      | Term.EApp { Term.operand_raw = Term.VDef (_, []) } ->
          Term.tick m.st;
          true
      | _ -> false)
    (Operands.observed_spine m.st m.parameters)

(* Transport the middle field, then the final one over it. At extent zero,
   the middle field's filler at i transports at extent ~i. Feed that filler
   to the final domain [payload], which lives in [env] under one binder. *)
let move_over_filler m ~level ~last_level ~domain ~env ~payload ~proof ~tail =
  let engine = m.engine and st = m.st and id = m.transport in
  let b = Build.create () in
  let cap = Build.capture b in
  let level_value u = cap (Term.VLevel (u, [])) in
  let const v = Build.lambda "i" (fun _ -> v) in
  let family =
    cap (Term.VLam (Term.explicit "x", { Term.env; body = payload }))
  in
  let phi = cap m.face and tail = cap (Operands.force_operand st tail) in
  let move =
    Build.global id <@> const (level_value level) <@> const (cap domain)
  in
  let line =
    Build.lambda "i" (fun i ->
        let neg = Build.global m.names.negation <@> i in
        family <@> (move <@> neg <@> tail))
  in
  let move_payload =
    Build.global id <@> const (level_value last_level) <@> line <@> phi
  in
  let env = Build.environment b in
  Term.enter st;
  let tail = engine.eval st env ((move <@> phi <@> tail) 0) in
  let proof =
    engine.apply st
      (engine.eval st env (move_payload 0))
      (Operands.force_operand st proof)
  in
  st.depth <- st.depth - 1;
  #(proof, tail)

(* With fixed global parameters, the middle field has a constant
   domain but transport can still move it. The final domain depends on it. *)
let move_recursive_payload m signature proof tail index =
  let engine = m.engine and st = m.st in
  match signature with
  | Term.VPi (first, input, body)
    when relevant first && unobserved st && m.names.Term.negation >= 0
         && Interval.interval_endpoint st m.face = Some Term.Interval_zero
         && global_parameters m
         && Function.transport_line engine st m.names m.size
              (engine.force st input)
            = `Base -> (
      match
        engine.force st
          (engine.instantiate st body (Operands.force_operand st index))
      with
      | Term.VPi
          ( ({ Term.transport_levels = Term.Closed_levels (level, _); _ } as
             middle),
            (Term.VDef (recursive, _) as domain),
            {
              Term.env;
              body =
                Term.Pi
                  ( ({
                       Term.transport_levels = Term.Closed_levels (last_level, _);
                       _;
                     } as last),
                    (Term.App (fn, Term.Var 0) as payload),
                    target );
            } )
        when recursive = m.head && relevant middle && relevant last
             && saturates_head m target && awaits_last_index st fn ->
          let #(proof, tail) =
            move_over_filler m ~level ~last_level ~domain ~env ~payload ~proof
              ~tail
          in
          Some
            (rebuild m
               [
                 { Term.operand_raw = proof };
                 { Term.operand_raw = tail };
                 index;
               ])
      | _ -> None)
  | _ -> None

(* The two shapes whose last domain depends on an earlier field. *)
let move_payload m type_ =
  match (m.fields, m.engine.force m.st type_) with
  | [ proof; tail; index ], signature ->
      move_recursive_payload m signature proof tail index
  | [ payload; index ], signature ->
      move_indexed_payload m signature payload index
  | _ -> None

(* Upstream's [compData] transports a point constructor field by field.
   Instantiate only its parameters at the fresh point. Each field whose
   transport is the identity stays arbitrary when checking later domains. *)
let transport_constructor (engine : Operands.engine) st transport names size
    face source head parameters constructor fields =
  let info = Term.constructor_info st constructor in
  let entry = Term.global st constructor in
  let m =
    {
      engine;
      st;
      transport;
      names;
      size;
      face;
      source;
      head;
      parameters;
      constructor;
      fields;
      info;
      entry;
    }
  in
  let rec open_parameters type_ = function
    | [] -> (
        match move_payload m type_ with
        | Some value -> `Moved value
        | None -> move_fields m type_)
    | argument :: rest -> (
        Term.tick st;
        match engine.force st type_ with
        | Term.VPi (_, _, body) ->
            open_parameters (engine.instantiate st body argument) rest
        | other -> `Stuck other)
  in
  if
    info.Term.datatype = head
    && info.parameters = List.length parameters
    && info.fields = List.length fields
    && not entry.Term.sealed
  then open_parameters entry.type_value (Operands.arguments_of st parameters)
  else `Stuck (Term.VDef (head, parameters))
