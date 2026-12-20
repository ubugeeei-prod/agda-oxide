module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Quotation = Eval_quotation
module Readback = Eval_readback
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

(* Specialize only the environment of a universe side. A side may
   capture previous fillers which unfold into large terms when read
   back under fresh binders. Preserve its code and specialize calls
   only if one of their arguments actually changes. *)
let specialize (engine : Operands.engine) st size point system =
  let exception Unsupported in
  let fuel = ref 32768 in
  let cache = lazy (Array.make 2048 None) in
  let rec visit depth value =
    if depth > 128 || !fuel = 0 then raise Unsupported;
    decr fuel;
    Term.tick st;
    match value with
    | Term.VRigid (k, []) when k = size -> point
    | Term.VRigid (_, [])
    | Term.VLit _
    | Term.VLevel (_, [])
    | Term.VCon (_, [])
    | Term.VDef (_, []) ->
        value
    | _ when !fuel > 32704 -> node (depth + 1) value
    | _ -> (
        let table = Lazy.force cache in
        let slot = Hashtbl.hash value land 2047 in
        match table.(slot) with
        | Some (v, result) when v == value -> result
        | _ ->
            let result = node (depth + 1) value in
            table.(slot) <- Some (value, result);
            result)
  and node depth value =
    let changed = ref false in
    let cell x =
      let v = Operands.force_operand st x in
      let result = visit depth v in
      if result == v then x
      else (
        changed := true;
        { Term.operand_raw = result })
    in
    let rec map mask n cells =
      match cells with
      | [] -> []
      | _ when mask = 0 -> cells
      | x :: rest when n > 0 ->
          let x = if mask land 1 = 0 then x else cell x in
          x :: map (mask asr 1) (n - 1) rest
      | _ -> raise Unsupported
    in
    match value with
    | Term.VLam (p, c) ->
        let slots =
          match (p.tactic, p.transport_levels) with
          | None, (Term.Unknown_levels | Term.Closed_levels _) ->
              Limits.closure_slots c.body
          | _ -> -1
        in
        let env = map slots 512 c.env in
        if !changed then Term.VLam (p, { c with env }) else value
    | Term.VCon (id, fields) ->
        let fields = map (-1) 64 fields in
        if !changed then Term.VCon (id, fields) else value
    | Term.VDef (id, args)
    | Term.VBlocked (id, args, _)
    | Term.VCall (id, args, _)
      when id >= 0 ->
        let rec read n acc = function
          | [] -> acc
          | Term.EApp x :: xs when n > 0 ->
              read (n - 1) (Term.EApp (cell x) :: acc) xs
          | Term.EProj (i, p) :: xs when n > 0 ->
              read (n - 1) (Term.EProj (i, p) :: acc) xs
          | _ -> raise Unsupported
        in
        let args = read 64 [] args in
        if not !changed then value
        else
          let rec apply f = function
            | [] -> f
            | Term.EApp x :: xs ->
                apply (engine.apply st f (Operands.force_operand st x)) xs
            | Term.EProj (i, p) :: xs -> apply (engine.project st f i p) xs
          in
          let rec start acc = function
            | Term.EApp x :: xs -> start (Operands.force_operand st x :: acc) xs
            | rest -> apply (engine.apply_global st id (List.rev acc)) rest
          in
          Term.enter st;
          let result = start [] args in
          st.depth <- st.depth - 1;
          result
    | _ when Limits.component_fits engine st size value -> value
    | _ -> raise Unsupported
  in
  try Some (visit 0 system) with Unsupported -> None

(* The checked equivalence function can itself be a projection applied
   to its fifth binder. Its parameter terms may mention all five inputs,
   but a saturated field body reads only the record. *)
let glue_image_field st id =
  let global = Term.global st id in
  let rec binders n tree =
    match tree with
    | Term.Bind next when n > 0 -> binders (n - 1) next
    | Term.Body (Term.App (parameters, Term.Var 0)) when n = 0 ->
        Fields.pending_field st 0 parameters
    | _ -> Term.Ordinary_call
  in
  match global.Term.definition with
  | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
    when st.call_inference = Term.Unique
         && st.operand_capture = None && (not global.sealed)
         && not (Operands.rewriting_active st) ->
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
        Operands.read_cell st env (n - 1)
    | _ -> family
  in
  match source with
  | Term.VLam (_, closure) ->
      let live = Limits.closure_slots closure.body in
      let rec captured value mask limit = function
        | x :: xs when limit > 0 && mask <> 0 ->
            let x = Operands.force_operand st x in
            mask land 1 <> 0
            && (value == x
               ||
               match x with
               | Term.VCon (_, [ a; b ]) ->
                   let a = Operands.force_operand st a in
                   let b = Operands.force_operand st b in
                   value == a || value == b
               | Term.VDef (_, Term.EApp last :: _) ->
                   let last = Operands.force_operand st last in
                   value == last
               | _ -> false)
            || captured value (mask asr 1) (limit - 1) xs
        | _ -> false
      in
      let rec check limit = function
        | [] -> true
        | value :: rest ->
            let value = Operands.force_operand st value in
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
let glue_branches st (names : Term.kan_names) size family snd equiv =
  let branches system =
    match Operands.observed st system with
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
        match Operands.observed_spine st negated with
        | [ Term.EApp { Term.operand_raw = Term.VRigid (i, []) } ] when i = size
          -> (
            let union = Term.global st head
            and complement = Term.global st neg in
            match
              ( Operands.observed_fields st left.env,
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
      let system = Operands.force_operand st system in
      branches system
  | _ -> #(Null, Null, [])

(* In Agda's [doHCompUKanOp], the endpoint-only system has empty
   uniform extent. At zero transport extent, unglueU transports back
   down the left edge, gcomp follows the base and transpProof at zero
   transports forward up the right edge. *)
let rec transport_universe (engine : Operands.engine) st id
    (names : Term.kan_names) size la sides a base =
  let line =
    Function.close_transport_line engine st size
      (Function.abstract_line engine st size)
  in
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let one = Term.VDef (names.endpoints.one, []) in
  let levels = line la and system = lazy (line sides) in
  let use point =
    match
      if st.operand_capture = None && not (Operands.rewriting_active st) then
        specialize engine st size point sides
      else None
    with
    | Some v -> v
    | None -> engine.apply st (Lazy.force system) point
  in
  let source =
    Interval.transport_back engine st names id
      (engine.apply st levels zero)
      (use zero) base
  in
  (* A nested universe with the same two endpoint faces already
     lives under this fresh binder. Keep it open for the next step. *)
  let target =
    match a with
    | Term.VDef (op, [ _; _; _; _; _ ])
      when op = st.faces.hcomp && op >= 0 && st.operand_capture = None
           && (not (Operands.rewriting_active st))
           && not (Term.global st op).sealed -> (
        match Function.transport_line engine st names size a with
        | `Universe (la, sides, a) ->
            Term.enter st;
            Term.tick st;
            let result =
              transport_universe engine st id names size la sides a source
            in
            st.depth <- st.depth - 1;
            result
        | _ -> engine.apply_global st id [ levels; line a; zero; source ])
    | _ -> engine.apply_global st id [ levels; line a; zero; source ]
  in
  Interval.transport_side engine st names id ~reverse:false
    (engine.apply st levels one)
    (use one) target

(* For a total system at both ends of the line, unglueU at zero
   transports back down the initial side. A common face needs both
   the gcomp walls and the first projection of transpProof. *)
and uniform_universe (engine : Operands.engine) st id (names : Term.kan_names)
    size la face sides a base =
  let exception Unsupported in
  try
    let uniform =
      match Interval.uniform_face engine st names size face with
      | Some u when Interval.interval_endpoint st u = None -> u
      | _ -> raise Unsupported
    in
    let zero = Term.VDef (names.endpoints.zero, []) in
    let one = Term.VDef (names.endpoints.one, []) in
    let line =
      Function.close_transport_line engine st size
        (Function.abstract_line engine st size)
    in
    let phi = line face in
    let total point =
      Interval.interval_endpoint st
        (engine.force st (engine.apply st phi point))
      = Some Term.Interval_one
    in
    if not (total zero && total one) then raise Unsupported;
    let levels = line la and system = line sides and types = line a in
    let b = Build.create () in
    let cap = Build.capture b in
    let eval term =
      let body = term 0 in
      engine.eval st (Build.environment b) body
    in
    let l = cap levels and t = cap system and ty = cap types in
    let u = cap uniform and x = cap base in
    let z = cap zero
    and e = cap one
    and proof = cap (Term.VDef (Term.erased, [])) in
    let global, lam, call = Build.(global, lambda, applied) in
    let neg i = global names.negation <@> i in
    let join i j = global names.endpoints.max <@> i <@> j in
    let meet i j = global names.endpoints.min <@> i <@> j in
    let boundary = join u (neg u) in
    let partial term = lam ~irrelevant:true "o" (fun _ -> term) in
    let union level carrier left right =
      call (global st.faces.union)
        [ level; u; neg u; partial carrier; partial left; partial right ]
    in
    let move level family extent value =
      call (global id) [ lam "j" level; lam "j" family; extent; value ]
    in
    let compose level family walls start =
      let forward i value =
        move (fun j -> level (join j i)) (fun j -> family (join j i)) i value
      in
      let bottom = cap (eval (forward z start)) in
      call (global st.faces.hcomp)
        [ level e; family e; boundary; lam "i" (walls forward bottom); bottom ]
    in
    let at i j = t <@> i <@> j <@> proof in
    let fill i =
      move (fun j -> l <@> meet i j) (fun j -> at (meet i j) e) (neg i) x
    in
    let back i y = move (fun _ -> l <@> i) (fun j -> at i (neg j)) z y in
    let middle =
      compose
        (fun i -> l <@> i)
        (fun i -> ty <@> i)
        (fun forward bottom i ->
          union (l <@> e) (ty <@> e) (forward i (back i (fill i))) bottom)
        (back z x)
    in
    let target = cap (eval middle) in
    let last _ = l <@> e in
    let result =
      compose last (at e)
        (fun forward _ i ->
          let left = move last (fun j -> at e (join (neg j) i)) i (fill e) in
          let right = move last (fun j -> at e (meet j i)) (neg i) target in
          partial (forward i (union (last i) (at e i) left right <@> proof)))
        target
    in
    Some (eval result)
  with Unsupported -> None

(* A Glue system with a single common face across the transport
   direction and a total final face. Both base and final side must be
   closed datatypes. On the common face the equivalence stays fixed,
   so gcomp has two constant walls. Project the fibre extension's
   composition to its first field. *)
and transport_uniform_glue (engine : Operands.engine) st
    (names : Term.kan_names) size kit la lt a face side equiv extent base =
  let exception Unsupported in
  let require b = if not b then raise Unsupported in
  try
    require (size < 4096);
    let paths =
      match kit.Term.uniform_paths with
      | Some p -> p
      | None -> raise Unsupported
    in
    Term.charge st size;
    let zero = Term.VDef (names.Term.endpoints.zero, []) in
    let one = Term.VDef (names.endpoints.one, []) in
    let erased = Term.VDef (Term.erased, []) in
    let line = Function.abstract_line engine st size in
    let finish value = engine.force st (engine.apply st (line value) one) in
    let at value = engine.force st (engine.apply st value erased) in
    let uniform =
      match Interval.uniform_face engine st names size face with
      | Some u -> engine.force st u
      | None -> raise Unsupported
    in
    let literal v =
      match (Interval.interval_view st v, v) with
      | _, Term.VRigid (slot, []) -> (slot, true)
      | Interval.Interval_complement (Term.VRigid (slot, [])), _ -> (slot, false)
      | _ -> raise Unsupported
    in
    let slot, positive = literal uniform in
    require
      (slot >= 0 && slot < size
      && (Interval.interval_endpoint st extent = Some Term.Interval_zero
         || literal extent = (slot, positive)));
    require
      (Interval.interval_endpoint st (finish face) = Some Term.Interval_one);
    let image =
      match engine.force st base with
      | Term.VDef (head, [ Term.EApp image; _; _; _; _; _; _; _ ])
        when head >= 0
             &&
             match st.globals.(head).definition with
             | Term.Primitive (Term.Kan (Term.Glue f, other)) ->
                 f = kit.Term.equiv_fun && other = names
             | _ -> false ->
          let image = Operands.force_operand st image in
          image
      | _ -> raise Unsupported
    in
    let restrict v =
      let depth = max size (Limits.rigid_bound engine st v) in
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
      engine.force st (engine.eval st env (Readback.quote engine st depth v))
    in
    let data v =
      match engine.force st v with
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
    let a = engine.force st a in
    let initial = data a in
    let target = at (finish side) in
    let final = data target in
    let fixed = restrict (at equiv) in
    require
      (Limits.rigid_bound engine st fixed <= size
      && Limits.rigid_bound engine st la <= size
      && Limits.rigid_bound engine st lt <= size
      && fst (data (restrict (at side))) = fst final);
    let opp = engine.apply_global st names.negation [ uniform ] in
    let boundary =
      engine.apply_global st names.endpoints.max [ uniform; opp ]
    in
    let hcomp level ty sides value =
      engine.apply_global st st.faces.hcomp
        [ level; ty; boundary; sides; value ]
    in
    let point v =
      match engine.force st v with
      | Term.VCon (k, []) -> k
      | _ -> raise Unsupported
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
      else hcomp la a (Fields.constant_line partial) image
    in
    let final_equiv = at (finish equiv) in
    let pair =
      match final_equiv with
      | Term.VCon (c, [ _; _ ]) -> c
      | _ -> raise Unsupported
    in
    let contract value arg =
      engine.apply st
        (engine.project st (engine.project st value 1 kit.Term.snd) 0 kit.proof)
        arg
    in
    let centre =
      engine.project st
        (engine.project st (contract final_equiv moved) 0 kit.centre)
        0 kit.fst
    in
    (* On the common face, the transported side is the original element.
       Contract towards its fibre with reflexive image path. *)
    let fixed_image = restrict image in
    let contraction = engine.project st (contract fixed fixed_image) 1 paths in
    let path =
      engine.apply st contraction
        (Term.VCon
           ( pair,
             [
               { Term.operand_raw = Fields.constant_line fixed_image };
               { Term.operand_raw = restrict base };
             ] ))
    in
    let level = max (Limits.rigid_bound engine st path) size in
    require (level < 4096);
    let wall =
      match
        Interval.path_body engine st (engine.force st path)
          (Term.VRigid (level, []))
      with
      | This p -> engine.project st p 0 kit.fst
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
                branch (cap (Function.abstract_line engine st level wall) <@> k);
                branch (cap centre);
              ])
          0
      in
      Some (hcomp lt target (engine.eval st (Build.environment b) body) centre)
  with Unsupported -> None

(* A single endpoint family can contain many copies of the same
   application. Share only within one component, keeping its current
   point, captures and solutions fixed for the whole read. *)
and abstract_glue_line (engine : Operands.engine) st size =
  if st.Term.call_inference = Term.Unique && Quotation.cubical_read st then
    Function.abstract_line ~quote:Quotation.quote_faces engine st size
  else Function.abstract_line engine st size

(* On the two endpoint faces the uniform part of the system is empty.
   At extent zero, Agda's gcomp is ordinary transport and equivProof
   selects the centre of the fibre of the final equivalence. *)
and transport_glue (engine : Operands.engine) st id (names : Term.kan_names)
    size kit family la lt a side equiv base =
  let zero = Term.VDef (names.Term.endpoints.zero, []) in
  let one = Term.VDef (names.endpoints.one, []) in
  let base_lines () =
    let line = abstract_glue_line engine st size in
    let levels = line la and types = line a in
    #(levels, types, line)
  in
  let move levels types image =
    engine.apply_global st id [ levels; types; zero; image ]
  in
  let erased = Term.VDef (Term.erased, []) in
  let at line point = engine.apply st (engine.apply st line point) erased in
  let #(transported, final) =
    match glue_image_field st kit.Term.equiv_fun with
    | Term.Field_call plan -> (
        let forward levels types e =
          move levels types
            (glue_forward engine st plan.field plan.projection base e)
        in
        match glue_branches st names size family kit.snd equiv with
        | #(This left, This right, inputs) ->
            let select body point =
              glue_select engine st kit.snd inputs body point erased
            in
            (* The validated tail excludes the fresh point. A base type
               and level already in that tail are constant along the line. *)
            let #(levels, types) =
              let captured v =
                List.exists
                  (fun cell -> Operands.force_operand st cell == v)
                  inputs
              in
              if captured la && captured a then
                #(Fields.constant_line la, Fields.constant_line a)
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
          Interval.glue_image engine st kit.equiv_fun
            (engine.apply st levels zero)
            (engine.apply st (line lt) zero)
            (engine.apply st types zero)
            (engine.apply st (line side) zero)
            (engine.apply st equivalences zero)
            base
        in
        let transported = move levels types image in
        #(transported, at equivalences one)
  in
  glue_centre engine st kit transported final

(* A validated pair of branches can also be applied directly. Keep their
   evaluation order, field projections and resource checks in one place. *)
and glue_select (engine : Operands.engine) st snd inputs body point erased =
  Term.tick st;
  let pair =
    engine.apply_body st ({ Term.operand_raw = point } :: inputs) body erased []
  in
  engine.project st pair 1 snd

and glue_forward (engine : Operands.engine) st field projection base e =
  Term.enter st;
  Term.tick st;
  let f = Interval.project_field_call engine st e field projection in
  let image = engine.apply st f base in
  st.depth <- st.depth - 1;
  image

and glue_centre (engine : Operands.engine) st kit transported final =
  let proof =
    engine.project st (engine.project st final 1 kit.Term.snd) 0 kit.proof
  in
  let centre =
    engine.project st (engine.apply st proof transported) 0 kit.centre
  in
  engine.project st centre 0 kit.fst
