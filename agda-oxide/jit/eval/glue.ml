module GlueCentre = Glue_centre

(* Each opening records the inputs needed to repeat the same reduction
   and to reconstruct the residual program. Ignore retains no operand. *)
type requirement =
  | Ignore
  | Same of Term.operand
  | Identity
  | Project of int * Term.operand
  | Applied of int * Term.spine

type bindings = Slots of int list | Spine of int

(* Every retained operand is already guarded by the opening, either in a
   source slot or in the observed path spine. Never retain a moved value. *)
type record_transport = {
  field : int;
  forward : Term.operand;
  level_cell : Term.operand;
  type_cell : Term.operand;
  centre : GlueCentre.t;
}

type endpoints =
  | Ordinary
  | Centre of GlueCentre.t
  | Record of record_transport

type plan = {
  scope : Term.evaluation_scope;
  solved : int;
  faces : Term.faces;
  transp_proof : bool;
  demand_depth : int;
  level_universe : bool;
  depth_limit : int;
  cost : int;
  id : int;
  primitive : Term.definition;
  names : Term.kan_names;
  size : int;
  body : Term.term;
  required : requirement list;
  kit : Term.glue_names;
  endpoints : endpoints;
  left : Term.term;
  right : Term.term;
  arguments : bindings;
  level : int;
  type_ : int;
}

type t = {
  mutable direct : plan or_null;
  mutable last : plan or_null;
  mutable previous : plan or_null;
}

let create () = { direct = Null; last = Null; previous = Null }

let clear t =
  t.direct <- Null;
  t.last <- Null;
  t.previous <- Null

let endpoint_plans t =
  let count = function
    | This { endpoints = Centre _ | Record _; _ } -> 1
    | _ -> 0
  in
  count t.direct + count t.last + count t.previous

let max_slots = 16
let max_nodes = 48

let eligible (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } ->
      st.call_inference = Term.Unique && Eval.can_reuse_opening st
  | _ -> false

(* Bound a subsequent comparison by checking the recorded side once. Exclude
   the binary application whose cost depends on physical operand sharing. *)
let rec budget n term =
  if n <= 0 then -1
  else
    match term with
    | Term.Var _ | Term.Def _ -> n - 1
    | Term.Proj (x, _, _) | Term.Lam (_, (Term.Var _ as x)) -> budget (n - 1) x
    | Term.App (Term.App (Term.Def _, Term.App _), _) -> -1
    | Term.App (f, x) -> budget (budget (n - 1) f) x
    | _ -> -1

let rec same_body a b =
  a == b
  ||
  match (a, b) with
  | Term.Var i, Term.Var j | Term.Def i, Term.Def j -> i = j
  | Term.Proj (x, i, p), Term.Proj (y, j, q) -> i = j && p = q && same_body x y
  | Term.Lam (p, x), Term.Lam (q, y) -> p == q && same_body x y
  | Term.App (f, x), Term.App (g, y) -> same_body f g && same_body x y
  | _ -> false

let identity st x =
  match Eval.force_operand st x with
  | Term.VLam (_, { body = Term.Var 0; _ }) -> true
  | _ -> false

(* A direct path is applied once more by [path_body]. Its global receives
   the operands in a fresh argument list. The wrapper and the spine cells
   do not escape. The recorded spine contains at most eight applications. *)
let[@zero_alloc] rec same_spine xs ys =
  xs == ys
  ||
  match (xs, ys) with
  | Term.EApp a :: xs, Term.EApp b :: ys -> a == b && same_spine xs ys
  | _ -> false

let rec matches st required actual =
  match (required, actual) with
  | [], [] -> true
  | r :: rs, x :: xs ->
      (match r with
      | Ignore -> true
      | Same y -> x == y
      | Identity -> identity st x
      | Applied (head, spine) -> (
          match Eval.force_operand st x with
          | Term.VDef (id, actual) -> id = head && same_spine spine actual
          | _ -> false)
      | Project (owner, argument) -> (
          match Eval.force_operand st x with
          | Term.VBlocked (id, [ Term.EApp y ], blocker) ->
              id = owner && blocker = Term.rigid && y == argument
          | _ -> false))
      && matches st rs xs
  | _ -> false

let uses mask slot = mask land (1 lsl slot) <> 0

(* Follow the head of an application. A receiver can change wrappers if it
   occurs only in this projection. The other operands remain guarded. *)
let rec receiver used = function
  | Term.App (f, x) -> receiver (used lor Eval.closure_slots x) f
  | Term.Proj (Term.Var k, field, _)
    when k > 0 && k <= max_slots && not (uses used (k - 1)) ->
      #(k - 1, field)
  | Term.Proj (x, _, _) -> receiver used x
  | _ -> #(-1, -1)

(* In this case [project_copattern] calls the same auxiliary with the
   identical argument. A bare rigid cannot trigger mapped composition. *)
let projected st field cell =
  match Eval.force_operand st cell with
  | Term.VBlocked (head, [ Term.EApp argument ], blocker)
    when blocker = Term.rigid && head >= 0 && head < st.global_count -> (
      match (st.globals.(head).definition, Eval.force_operand st argument) with
      | ( Term.Function
            { tree = Some (Term.Bind (Term.Copattern { fields; _ })); _ },
          Term.VRigid (_, []) )
        when field >= 0 && field < Iarray.length fields ->
          Project (head, argument)
      | _ -> Same cell)
  | _ -> Same cell

(* Returning Glue through an identity requires [eval_path] to have reduced
   the path at the fresh point. Its fallback retains the eliminator, so the
   level, family and endpoints were never evaluated. The consumer must be
   a captured identity in the current environment. *)
let path_site (st : Term.t) (source : Term.closure) =
  match source.body with
  | Term.App (Term.Var k, Term.App (Term.App (prefix, path), Term.Var 0)) -> (
      match Term.spine4 prefix with
      | Term.Applied4 (Term.Def id, _, _, _, _)
        when k > 0
             && k <= List.length source.env
             && st.faces.path >= 0 && id >= 0 && id = st.faces.path_elim
             && id < st.global_count
             && (not st.globals.(id).sealed)
             && st.globals.(id).definition = Term.Primitive Term.Path_apply
             && identity st (Term.lookup source.env (k - 1)) ->
          #(k - 1, This path)
      | _ -> #(-1, Null))
  | _ -> #(-1, Null)

let rec slot cell i = function
  | [] -> raise Exit
  | x :: xs -> if x == cell then i else slot cell (i + 1) xs

let rec matches_inputs spine inputs =
  match (spine, inputs) with
  | [], [] -> true
  | Term.EApp a :: xs, b :: ys -> a == b && matches_inputs xs ys
  | _ -> false

let slot_mask slots = List.fold_left (fun mask i -> mask lor (1 lsl i)) 0 slots

(* Preserve the evidence used by [Eval.glue_inputs]. A syntactically live
   slot holding this very cell suffices, even when evaluating the path
   omitted that slot. Bare names passed the check independently. *)
let witnessed st env live i =
  uses live i
  ||
  match Eval.read_cell st env i with
  | Term.VRigid (_, []) | Term.VDef (_, []) -> true
  | _ -> false

(* Guard every slot that the inputs or the evaluated code read. *)
let slot_captures st (source : Term.closure) inputs ~live ~consumer ~path =
  let env = source.env in
  let arguments = List.map (fun x -> slot x 0 env) inputs in
  let retained = slot_mask arguments in
  let #(needed, consumer, project, field) =
    match path with
    | This (Term.App _ as path)
      when List.for_all (witnessed st env live) arguments ->
        let #(project, field) = receiver retained path in
        #(Eval.closure_slots path lor retained, consumer, project, field)
    | _ -> #(live lor retained, -1, -1, -1)
  in
  let required =
    List.mapi
      (fun i cell ->
        if i = project then projected st field cell
        else if uses needed i then Same cell
        else if i = consumer then Identity
        else Ignore)
      env
  in
  (required, Slots arguments)

(* The path in slot [at] is a global applied to the inputs. The first input
   is the last application, witnessed by the path itself. Recheck the
   witnesses for all the others. *)
let spine_captures st (source : Term.closure) others ~live ~consumer ~at applied
    =
  let env = source.env in
  let slots = List.map (fun x -> slot x 0 env) others in
  let pins = slot_mask slots in
  if (not (List.for_all (witnessed st env live) slots)) || uses pins at then
    None
  else
    let required =
      List.mapi
        (fun i cell ->
          if i = at then applied
          else if uses pins i then Same cell
          else if i = consumer then Identity
          else Ignore)
        env
    in
    Some (required, Spine at)

let captures st (source : Term.closure) inputs =
  let live = Eval.closure_slots source.body in
  let env = source.env in
  let #(consumer, path) = path_site st source in
  let from_slots () = slot_captures st source inputs ~live ~consumer ~path in
  match (path, inputs) with
  | This (Term.Var n), _ :: others when n > 1 && n <= List.length env -> (
      let at = n - 1 in
      match Eval.read_cell st env at with
      | Term.VDef (head, spine)
        when head >= 0 && head < st.global_count
             && Eval.awaits_arguments st head
             && matches_inputs spine inputs -> (
          let applied = Applied (head, spine) in
          match spine_captures st source others ~live ~consumer ~at applied with
          | Some captured -> captured
          | None -> from_slots ())
      | _ -> from_slots ())
  | _ -> from_slots ()

(* Only inspect literal endpoints. General endpoint recognition can force
   another reduction, which would need a separate observation. *)
let endpoints st size face =
  let point = function Term.VRigid (k, []) -> k = size | _ -> false in
  let negative = function
    | Term.VDef (_, [ _ ]) as value -> (
        match Eval.interval_view st value with
        | Eval.Interval_complement x -> point x
        | _ -> false)
    | _ -> false
  in
  match Eval.interval_view st face with
  | Eval.Interval_join (x, y) ->
      (point x && negative y) || (point y && negative x)
  | _ -> false

(* The left branch builds a pair of variables. Its second component
   supplies the checked forward projection. Both projections must be
   immediate. A constant line at an applied record then leaves transport
   neutral, without opening the family or reading the record cache. *)
let endpoints_plan (st : Term.t) (names : Term.kan_names) field inputs
    level_cell type_cell left right =
  match GlueCentre.prepare st inputs right with
  | Null -> Ordinary
  | This centre -> (
      let arity = List.length inputs + 2 in
      let zero = names.endpoints.zero in
      match left with
      | Term.App (Term.App (Term.Con id, Term.Var other), Term.Var i)
        when id >= 0 && id < st.global_count && id <> st.nat_zero
             && id <> st.nat_suc && other >= 0 && other < arity && i >= 2
             && i < arity
             && (field = 0 || field = 1)
             && zero >= 0 && zero < st.global_count
             && st.globals.(zero).definition = Term.Primitive Term.Interval_zero
        -> (
          match
            (st.globals.(id).definition, Eval.read_cell st inputs (i - 2))
          with
          | Term.Constructor { fields = 2; _ }, Term.VCon (_, [ snd; fst ])
            when Eval.applied_record_family st
                   (Eval.constant_line (Eval.force_operand st type_cell)) ->
              Record
                {
                  field;
                  forward = (if field = 0 then fst else snd);
                  level_cell;
                  type_cell;
                  centre;
                }
          | _ -> Centre centre)
      | _ -> Centre centre)

let transport_primitive (st : Term.t) id names =
  if id < 0 || id >= st.global_count then raise Exit;
  let { Term.definition; sealed; _ } = st.globals.(id) in
  match definition with
  | Term.Primitive (Term.Kan (Term.Transport, system))
    when system = names && not sealed ->
      definition
  | _ -> raise Exit

let glue_kit (st : Term.t) head names =
  if head < 0 || head >= st.global_count then raise Exit;
  match st.globals.(head).definition with
  | Term.Primitive (Term.Kan (Term.Glue_type kit, system)) when system = names
    ->
      kit
  | _ -> raise Exit

let prepare (st : Term.t) id names size family (source : Term.closure) cost
    depth_limit line =
  let primitive = transport_primitive st id names in
  match line with
  | Term.VDef
      ( head,
        [
          Term.EApp equiv;
          Term.EApp _;
          Term.EApp face;
          Term.EApp a;
          Term.EApp _;
          Term.EApp la;
        ] )
    when List.compare_length_with source.env max_slots <= 0 -> (
      let kit = glue_kit st head names in
      if not (endpoints st size (Eval.force_operand st face)) then raise Exit;
      let field =
        match Eval.glue_image_field st kit.equiv_fun with
        | Term.Field_call { field; _ } -> field
        | _ -> raise Exit
      in
      let equiv = Eval.force_operand st equiv in
      match Eval.glue_branches st names size family kit.snd equiv with
      | #(This left, This right, inputs) when budget max_nodes source.body >= 0
        ->
          let level = slot la 0 inputs and type_ = slot a 0 inputs in
          let required, arguments = captures st source inputs in
          {
            scope = st.scope;
            solved = st.solved;
            faces = st.faces;
            transp_proof = st.transp_proof;
            demand_depth = st.demand_depth;
            level_universe = st.level_universe;
            depth_limit;
            cost;
            id;
            primitive;
            names;
            size;
            body = source.body;
            required;
            kit;
            endpoints = endpoints_plan st names field inputs la a left right;
            left;
            right;
            arguments;
            level;
            type_;
          }
      | _ -> raise Exit)
  | _ -> raise Exit

(* Reserve one entry for a path passed in a variable. Two alternating
   computed paths can then stay resident, with no third comparison. *)
let[@inline] [@zero_alloc] path_argument = function
  | Term.App (_, Term.App (Term.App (_, path), Term.Var 0)) -> This path
  | _ -> Null

let direct_path body =
  match path_argument body with This (Term.Var _) -> true | _ -> false

let observe ?peak_depth t (st : Term.t) ~transport ~names ~size ~family
    ~(stable @ local) =
  let start = st.fuel in
  let line = Eval.force st (Eval.apply st family (Term.VRigid (size, []))) in
  let cost = start - st.fuel in
  let installed =
    match family with
    | Term.VLam (_, source) when cost > 0 && stable () && eligible st -> (
        let depth_limit =
          match peak_depth with
          | None -> st.depth
          | Some peak_depth ->
              let peak = peak_depth () in
              if peak <= st.depth || peak > st.max_depth then st.depth
              else st.max_depth - (peak - st.depth)
        in
        match
          prepare st transport names size family source cost depth_limit line
        with
        | plan ->
            if direct_path plan.body then t.direct <- This plan
            else (
              (match t.last with
              | This last
                when same_body last.body plan.body
                     && List.compare_lengths last.required plan.required = 0 ->
                  ()
              | _ -> t.previous <- t.last);
              t.last <- This plan);
            true
        | exception Exit -> false)
    | _ -> false
  in
  #(installed, line)

let inputs p st env =
  match p.arguments with
  | Slots args -> List.map (Term.lookup env) args
  | Spine slot -> (
      match Eval.read_cell st env slot with
      | Term.VDef (_, spine) ->
          List.map (function Term.EApp a -> a | _ -> assert false) spine
      | _ -> assert false)

let finish st p inputs moved erased =
  let one = Term.VDef (p.names.endpoints.one, []) in
  let right = Eval.glue_select st p.kit.snd inputs p.right one erased in
  Eval.glue_centre st p.kit moved right

(* Rebuild both constant lines and the neutral application with fresh
   spines. The current base can block, fail or be arbitrarily expensive. *)
let fused st p env base zero e =
  (* Selection ticks once. [glue_forward] and its field call each tick
     once. Leave only the forward call's frame live across application. *)
  Term.charge st 3;
  Term.enter st;
  let image = Eval.apply st (Eval.force_operand st e.forward) base in
  st.depth <- st.depth - 1;
  Term.tick st;
  let levels = Eval.constant_line (Eval.force_operand st e.level_cell) in
  let types = Eval.constant_line (Eval.force_operand st e.type_cell) in
  let app operand_raw = Term.EApp { Term.operand_raw } in
  let moved =
    Term.VDef (p.id, [ app image; app zero; app types; app levels ])
  in
  if st.fuel < e.centre.ticks then
    finish st p (inputs p st env) moved (Term.VDef (Term.erased, []))
  else (
    Term.charge st e.centre.ticks;
    moved)

(* After the opening charge never restart the opening. After applying the
   forward map an insufficient budget resumes just the right endpoint. *)
let resume st p env base field projection =
  Term.charge st p.cost;
  (* [endpoints] accepts exactly one join. [Eval.transport_line] charges
     its visit after opening the family and before entering transport. *)
  Term.tick st;
  Term.enter st;
  let zero = Term.VDef (p.names.endpoints.zero, []) in
  let result =
    match p.endpoints with
    | Record e
      when e.field = field && st.fuel >= 3
           && st.max_depth - st.depth >= max 2 e.centre.entries ->
        fused st p env base zero e
    | _ -> (
        let args = inputs p st env in
        let erased = Term.VDef (Term.erased, []) in
        let levels = Eval.constant_line (Eval.read_cell st args p.level) in
        let types = Eval.constant_line (Eval.read_cell st args p.type_) in
        let left = Eval.glue_select st p.kit.snd args p.left zero erased in
        let image = Eval.glue_forward st field projection base left in
        let moved = Eval.apply_global st p.id [ levels; types; zero; image ] in
        match p.endpoints with
        | Centre c
          when st.fuel >= c.ticks && st.max_depth - st.depth >= c.entries ->
            Term.charge st c.ticks;
            moved
        | _ -> finish st p args moved erased)
  in
  st.depth <- st.depth - 1;
  result

let try_plan opt (st : Term.t) ~transport ~names ~size ~family ~base =
  match (opt, family) with
  | This p, Term.VLam (_, c)
    when p.scope == st.scope && p.solved = st.solved && eligible st
         && p.size = size && p.id = transport && p.names = names
         && transport < st.global_count
         && st.globals.(transport).definition == p.primitive
         && (not st.globals.(transport).sealed)
         && p.faces == st.faces
         && p.transp_proof = st.transp_proof
         && p.demand_depth = st.demand_depth
         && p.level_universe = st.level_universe
         && st.depth <= p.depth_limit && st.fuel >= p.cost
         && matches st p.required c.env
         && same_body p.body c.body -> (
      match Eval.glue_image_field st p.kit.equiv_fun with
      | Term.Field_call f -> This (resume st p c.env base f.field f.projection)
      | _ -> Null)
  | _ -> Null

(* Reuse the argument inspected for the direct slot. Forward it only on
   a computed-path miss. A hint does not certify the primitive or any slot. *)
let[@inline] dispatch t st ~transport ~names ~size ~family ~base =
  let path =
    match family with Term.VLam (_, c) -> path_argument c.body | _ -> Null
  in
  let probe entry = try_plan entry st ~transport ~names ~size ~family ~base in
  match path with
  | This (Term.Var _) -> #(probe t.direct, Null)
  | _ -> (
      let moved =
        match probe t.last with
        | This _ as hit -> hit
        | Null -> probe t.previous
      in
      match moved with This _ -> #(moved, Null) | Null -> #(Null, path))

let run t st ~transport ~names ~size ~family ~base =
  let #(moved, _) = dispatch t st ~transport ~names ~size ~family ~base in
  moved
