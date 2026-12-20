include Term_occurrences

exception Unbounded_reads

(* The cells [term] reads under [depth] binders, as a mask by de Bruijn
   index. A tactic, an index past the mask or exhausting the shared node
   budget [remaining] reads every cell. *)
let term_reads remaining depth term =
  let rec visit depth mask term =
    decr remaining;
    if !remaining < 0 then raise Unbounded_reads;
    match term with
    | Var index when index >= depth ->
        let slot = index - depth in
        if slot >= Sys.int_size - 2 then raise Unbounded_reads
        else mask lor (1 lsl slot)
    | Var _ | Def _ | Con _ | Meta _ | Lit _ -> mask
    | Lam (binder, body) -> visit (depth + 1) (bound depth mask binder) body
    | Pi (binder, domain, body) ->
        visit (depth + 1) (visit depth (bound depth mask binder) domain) body
    | App (fn, argument) -> visit depth (visit depth mask fn) argument
    | Proj (record, _, _) -> visit depth mask record
    | Sort (Universe level | Proposition level | Strict level) ->
        visit depth mask level
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        mask
  and bound depth mask binder =
    match (binder.tactic, binder.transport_levels) with
    | Some _, _ -> raise Unbounded_reads
    | None, Open_levels (domain, codomain) ->
        visit depth (visit depth mask domain) codomain
    | None, (Unknown_levels | Closed_levels _) -> mask
  in
  match visit depth 0 term with mask -> mask | exception Unbounded_reads -> -1

(* [origins] gives, for each cell by de Bruijn index, the call position of
   the argument it holds, or [-1] for a constructor field. [observed] marks
   the positions split on along this path. *)
let demand_plan source =
  let budget = ref 65_536 in
  let reads term = term_reads budget 0 term in
  let rec origin index = function
    | o :: rest -> if index = 0 then o else origin (index - 1) rest
    | [] -> -1
  in
  let rec unread_args mask observed index acc = function
    | [] -> acc
    | o :: rest ->
        let read =
          mask = -1 || (index < Sys.int_size - 2 && mask land (1 lsl index) <> 0)
        in
        let acc =
          if o >= 0 && (not read) && observed land (1 lsl o) = 0 then
            acc lor (1 lsl o)
          else acc
        in
        unread_args mask observed (index + 1) acc rest
  in
  let rec visit origins size next observed tree =
    decr budget;
    if !budget <= 0 then #(Demand_stop, 0)
    else
      match tree with
      | Body body ->
          let reads = reads body in
          #(Demand_body { body; reads }, unread_args reads observed 0 0 origins)
      | Bind rest ->
          if next >= Sys.int_size - 2 then #(Demand_stop, 0)
          else
            let #(rest, discards) =
              visit (next :: origins) (size + 1) (next + 1) observed rest
            in
            #(Demand_bind rest, discards)
      | Bound (Var index, rest) when index < size ->
          let #(rest, discards) =
            visit
              (origin index origins :: origins)
              (size + 1) next observed rest
          in
          #(Demand_alias { index; rest }, discards)
      | Split { slot; branches; _ } when slot >= 0 && slot < size ->
          let o = origin (size - 1 - slot) origins in
          let observed = if o >= 0 then observed lor (1 lsl o) else observed in
          let discards = ref 0 in
          let branches =
            Iarray.map
              (function
                | None -> None
                | Some (count, subtree) ->
                    let rec fields count origins =
                      if count = 0 then origins
                      else fields (count - 1) (-1 :: origins)
                    in
                    let #(demand, d) =
                      visit (fields count origins) (size + count) next observed
                        subtree
                    in
                    discards := !discards lor d;
                    Some (count, demand))
              branches
          in
          #(Demand_split { slot; branches }, !discards)
      | Bound _ | Split _ | Split_literal _ | Unreachable | Copattern _ ->
          #(Demand_stop, 0)
  in
  let #(demand, discards) = visit [] 0 0 0 source in
  let rec arity count = function
    | Bind rest -> arity (count + 1) rest
    | _ -> count
  in
  if discards = 0 then Ordinary_call
  else Demand_call { source; demand; discards; arity = arity 0 source }

let compile_call = function
  | Bind
      (Split
        {
          slot = 0;
          data;
          branches = [: Some (0, Body (Def no)); Some (0, Body (Def yes)) :];
          _;
        }) as source ->
      Family_call { source; data; no; yes }
  | Bind after_first as source ->
      let rec scan remaining_binders = function
        | Bind next when remaining_binders < 31 ->
            scan (remaining_binders + 1) next
        | Body (Proj (Var 0, field, projection)) ->
            Field_call { after_first; remaining_binders; field; projection }
        | _ -> demand_plan source
      in
      scan 0 after_first
  | _ -> Ordinary_call

exception Mismatch
exception Invalid_function_sort
exception Resource_exhausted of resource
exception Internal of string

let level_type = 0
let level_zero = 1
let level_suc = 2
let level_max = 3
let erased = 4
let zero_level = VLevel (0, [])
let set_zero = VSort (VUniverse zero_level)

let explicit name =
  {
    name;
    visibility = Explicit;
    irrelevant = false;
    erased = false;
    tactic = None;
    transport_levels = Unknown_levels;
  }

let add_global st ~name ~type_ ~type_value definition =
  if st.global_count = st.max_globals then raise (Resource_exhausted Globals);
  if st.global_count = Array.length st.globals then (
    let capacity = max 64 (2 * Array.length st.globals) in
    let globals = Array.make (min capacity st.max_globals) (dummy_global ()) in
    Array.blit st.globals 0 globals 0 st.global_count;
    st.globals <- globals);
  let id = st.global_count in
  st.globals.(id) <-
    {
      name;
      declared_fixity = None;
      call_plan = Ordinary_call;
      projection_status = No_projection;
      absurd_lambda = false;
      type_;
      type_value;
      definition;
      sealed = false;
      demand_sites = Sites_unknown;
      canonical = Unchecked;
    };
  st.global_count <- id + 1;
  id

(* Upstream's default for [--inversion-max-depth]. *)
let default_max_inversion_depth = 50

let create ?(eval_mode = Reference) ?(max_steps = 100_000_000)
    ?(max_depth = 20_000) ?(max_globals = 4_000_000) ?(max_metas = 16_000_000)
    () =
  if max_steps < 0 || max_depth < 0 || max_globals < 5 || max_metas < 0 then
    invalid_arg "Core.create: invalid resource limit";
  let st =
    {
      evaluation = evaluation_cache eval_mode;
      scope = evaluation_scope ();
      globals = [||];
      global_count = 0;
      max_globals;
      metas = [||];
      meta_count = 0;
      max_metas;
      postponed = [];
      solved = 0;
      solution_trail = None;
      retractions = 0;
      instanced = [];
      preserved_meta_scopes = [];
      signature_mark = 0;
      operand_capture = None;
      fuel = max_steps;
      max_steps;
      depth = 0;
      max_depth;
      origin = 0;
      nat_zero = -1;
      nat_suc = -1;
      size_suc = -1;
      size_inf = -1;
      bool_true = -1;
      bool_false = -1;
      level_universe = false;
      omega_in_omega = false;
      call_inference = Unique;
      retain_calls = false;
      faces = no_faces;
      transp_proof = false;
      universe_kit = None;
      rewrite_rules = [||];
      rewrite_rule_count = 0;
      rewriting = no_rewriting;
      inversion_depth = 0;
      argument_depth = 0;
      max_inversion_depth = default_max_inversion_depth;
      demand_depth = 0;
    }
  in
  let level = Def level_type in
  let set = Sort (Universe (Def level_zero)) in
  let arrow domain codomain = Pi (explicit "_", domain, codomain) in
  let level_value = VDef (level_type, []) in
  let closure body = { env = []; body } in
  let add name type_ type_value primitive =
    ignore (add_global st ~name ~type_ ~type_value (Primitive primitive))
  in
  add "Level" (Sort Level_universe) (VSort VLevel_universe) Level_type;
  add "lzero" level level_value Level_zero;
  add "lsuc" (arrow level level)
    (VPi (explicit "_", level_value, closure level))
    Level_suc;
  add "_⊔_"
    (arrow level (arrow level level))
    (VPi (explicit "_", level_value, closure (arrow level level)))
    Level_max;
  (* The canonical stand-in for every irrelevant argument. It is never
     inspected, so its recorded type is unused. *)
  ignore
    (add_global st ~name:"_" ~type_:set
       ~type_value:(VSort (VUniverse zero_level)) Axiom);
  st

(* A new owner gets fresh writable entries. Terms, values, and checked case
   trees are immutable and keep their sharing. *)
let fork st ~fuel =
  let copy_definition = function
    | Function { tree; constant; builtin } ->
        Function { tree; constant; builtin }
    | Datatype data ->
        Datatype
          {
            parameters = data.parameters;
            indices = data.indices;
            constructors = Array.copy data.constructors;
            record = data.record;
            eta = data.eta;
            projections = Array.copy data.projections;
            transport_parameters = Array.copy data.transport_parameters;
            irrelevant = Array.copy data.irrelevant;
            positive = Array.copy data.positive;
            defined = data.defined;
          }
    | Constructor constructor ->
        Constructor
          {
            datatype = constructor.datatype;
            ordinal = constructor.ordinal;
            parameters = constructor.parameters;
            fields = constructor.fields;
            index_fields = Option.map Array.copy constructor.index_fields;
          }
    | (Axiom | Primitive _) as definition -> definition
  in
  let globals = Array.copy st.globals in
  for id = 0 to st.global_count - 1 do
    let original = globals.(id) in
    globals.(id) <-
      { original with definition = copy_definition original.definition }
  done;
  let metas = Array.copy st.metas in
  for id = 0 to st.meta_count - 1 do
    let meta = metas.(id) in
    metas.(id) <- { meta with solution = meta.solution }
  done;
  (* The evaluation scope is scratch for one conversion, except for the
     deepest stack a cached read has needed so far. That bound decides which
     cached reads later conversions may reuse, so the copy keeps it. *)
  let scope = evaluation_scope () in
  scope.depth_bound <- st.scope.depth_bound;
  {
    evaluation = fresh_evaluation_cache st.evaluation;
    scope;
    globals;
    global_count = st.global_count;
    max_globals = st.max_globals;
    metas;
    meta_count = st.meta_count;
    max_metas = st.max_metas;
    postponed = st.postponed;
    solved = st.solved;
    solution_trail = st.solution_trail;
    retractions = st.retractions;
    instanced = st.instanced;
    preserved_meta_scopes = st.preserved_meta_scopes;
    signature_mark = st.signature_mark;
    operand_capture = None;
    fuel;
    max_steps = st.max_steps;
    depth = st.depth;
    max_depth = st.max_depth;
    origin = st.origin;
    nat_zero = st.nat_zero;
    nat_suc = st.nat_suc;
    size_suc = st.size_suc;
    size_inf = st.size_inf;
    bool_true = st.bool_true;
    bool_false = st.bool_false;
    level_universe = st.level_universe;
    omega_in_omega = st.omega_in_omega;
    call_inference = st.call_inference;
    retain_calls = st.retain_calls;
    faces = st.faces;
    transp_proof = st.transp_proof;
    universe_kit = st.universe_kit;
    rewrite_rules = Array.copy st.rewrite_rules;
    rewrite_rule_count = st.rewrite_rule_count;
    rewriting = st.rewriting;
    inversion_depth = st.inversion_depth;
    argument_depth = st.argument_depth;
    max_inversion_depth = st.max_inversion_depth;
    demand_depth = 0;
  }

let add_rewrite_rule st rule =
  let count = st.rewrite_rule_count in
  if count = Array.length st.rewrite_rules then (
    let rules = Array.make (max 8 (2 * count)) rule in
    Array.blit st.rewrite_rules 0 rules 0 count;
    st.rewrite_rules <- rules);
  st.rewrite_rules.(count) <- rule;
  st.rewrite_rule_count <- count + 1;
  count

let rewrite_rule st number =
  if number < 0 || number >= st.rewrite_rule_count then
    raise (Internal "unknown rewrite rule");
  st.rewrite_rules.(number)

(* Take the newest-first list in scope. Insert oldest first so the rules of
   each head are tried newest first. *)
let activate_rewrite_rules st numbers =
  let rules = List.rev_map (rewrite_rule st) numbers in
  let heads =
    List.sort_uniq Int.compare (List.map (fun rule -> rule.head) rules)
    |> Array.of_list
  in
  let table = Array.make (Array.length heads) [] in
  let rec position id lower upper =
    let middle = lower + ((upper - lower) / 2) in
    if heads.(middle) = id then middle
    else if heads.(middle) < id then position id (middle + 1) upper
    else position id lower middle
  in
  List.iter
    (fun rule ->
      let index = position rule.head 0 (Array.length heads) in
      table.(index) <- rule :: table.(index))
    rules;
  st.rewriting <-
    {
      heads = Iarray.init (Array.length heads) (Array.get heads);
      rules = Iarray.init (Array.length table) (Array.get table);
      constructor_heads =
        Array.exists
          (fun id ->
            match st.globals.(id).definition with
            | Constructor _ -> true
            | _ -> false)
          heads;
    }

(* The current table represents [previous]. A single added rule for its only
   head can share the whole old rule list. The table remains immutable for
   any saved views that reduce with the old list. *)
let extend_rewrite_rules st ~previous numbers =
  let current = st.rewriting in
  match numbers with
  | number :: tail when tail == previous && Iarray.length current.heads = 1 ->
      let rule = rewrite_rule st number in
      if rule.head = Iarray.unsafe_get current.heads 0 then
        let rules =
          Iarray.of_list [ rule :: Iarray.unsafe_get current.rules 0 ]
        in
        st.rewriting <- { current with rules }
      else activate_rewrite_rules st numbers
  | _ -> activate_rewrite_rules st numbers

(* The rules of a head, newest first. Without rules this is one load and
   one comparison. *)
let[@inline] rewrite_rules_for st id =
  let { heads; rules; _ } = st.rewriting in
  if Iarray.length heads = 0 then []
  else
    let rec find lower upper =
      if lower >= upper then []
      else
        let middle = lower + ((upper - lower) / 2) in
        let head = Iarray.unsafe_get heads middle in
        if head = id then Iarray.unsafe_get rules middle
        else if head < id then find (middle + 1) upper
        else find lower middle
    in
    find 0 (Iarray.length heads)

(* Whether conversion may no longer invert a function, as Agda's
   [setNotInjective] decides. *)
let rewrite_uninvertible st id =
  List.exists (fun rule -> rule.uninvertible) (rewrite_rules_for st id)

let global st id =
  if id < 0 || id >= st.global_count then raise (Internal "unknown global");
  st.globals.(id)

let global_count st = st.global_count
let remaining_steps st = st.fuel

let projection_hits st =
  match st.evaluation with
  | Projections cache -> cache.reductions
  | Uncached | Families _ -> 0

let depth st = st.depth
let restore_depth st depth = st.depth <- depth

let tick st =
  if st.fuel = 0 then raise (Resource_exhausted Steps);
  st.fuel <- st.fuel - 1

let charge st steps =
  if steps > st.fuel then (
    st.fuel <- 0;
    raise (Resource_exhausted Steps));
  st.fuel <- st.fuel - steps

let enter st =
  if st.depth >= st.max_depth then raise (Resource_exhausted Depth);
  st.depth <- st.depth + 1;
  (* Entering a new block bounds the next 255 frames. Ordinary calls
     need no extra load. The hard limit above applies to every frame. *)
  if st.depth land 255 = 0 then
    st.scope.depth_bound <- max st.scope.depth_bound (st.depth lor 255)

let fresh_meta_born ?(default_level_arity = -1) st birth =
  if st.meta_count = st.max_metas then raise (Resource_exhausted Metas);
  if st.meta_count = Array.length st.metas then (
    let capacity = max 64 (2 * Array.length st.metas) in
    let metas = Array.make (min capacity st.max_metas) (dummy_meta ()) in
    Array.blit st.metas 0 metas 0 st.meta_count;
    st.metas <- metas);
  let id = st.meta_count in
  st.metas.(id) <-
    {
      solution = None;
      instance = None;
      origin = st.origin;
      birth = (if birth < 0 then st.meta_count else birth);
      frozen = false;
      kept = false;
      irrelevant_goal = false;
      literal_predecessor = false;
      default_level_arity;
    };
  st.meta_count <- id + 1;
  id

let fresh_meta st = fresh_meta_born st (-1)
let meta_count st = st.meta_count
let meta_origin st id = st.metas.(id).origin
let meta_birth st id = st.metas.(id).birth

(* The metavariables from [first] on stand in for parts of [meta]. *)
let adopt_metas st ~first meta =
  let birth = st.metas.(meta).birth in
  for id = first to st.meta_count - 1 do
    if st.metas.(id).birth > birth then st.metas.(id).birth <- birth
  done

let meta_solved st id = st.metas.(id).solution <> None
let meta_frozen st id = st.metas.(id).frozen
let mark_default_level st id arity = st.metas.(id).default_level_arity <- arity
let freeze_meta st id = st.metas.(id).frozen <- true
let keep_meta st id = st.metas.(id).kept <- true
let mark_irrelevant_goal st id = st.metas.(id).irrelevant_goal <- true
let set_origin st origin = st.origin <- origin
let origin st = st.origin
let postponed st = st.postponed
let solved_count st = st.solved

(* Keep a placeholder in the scope where its written term will be checked. *)
let preserve_meta_scope st id (check @ local) =
  let scopes = st.preserved_meta_scopes in
  st.preserved_meta_scopes <- id :: scopes;
  match check () with
  | result ->
      st.preserved_meta_scopes <- scopes;
      result
  | exception error ->
      st.preserved_meta_scopes <- scopes;
      raise error

(* Environments of record-heavy signatures are deep. Skip four cells per
   iteration and finish within the last four. *)
let[@zero_alloc] rec lookup env index =
  match env with
  | _ :: _ :: _ :: _ :: rest when index >= 4 -> lookup rest (index - 4)
  | value :: rest -> (
      if index = 0 then value
      else
        match rest with
        | value :: rest -> (
            if index = 1 then value
            else
              match rest with
              | value :: rest -> (
                  if index = 2 then value
                  else
                    match rest with
                    | value :: _ when index = 3 -> value
                    | _ -> raise (Internal "unbound variable"))
              | [] -> raise (Internal "unbound variable"))
        | [] -> raise (Internal "unbound variable"))
  | [] -> raise (Internal "unbound variable")

let spine_of arguments =
  List.rev_map (fun value -> EApp { operand_raw = value }) arguments

let constructor_info st id =
  match st.globals.(id).definition with
  | Constructor info -> info
  | _ -> raise (Internal "expected a constructor")

let datatype_info st id =
  match st.globals.(id).definition with
  | Datatype info -> info
  | _ -> raise (Internal "expected a datatype")

let irrelevant_field (info : datatype) field =
  field < Array.length info.irrelevant && info.irrelevant.(field)

let eta_record st data =
  match st.globals.(data).definition with
  | Datatype { record = true; eta = true; _ } -> true
  | _ -> false

(* Always narrow a result that fits. Literal equality and ordering can then
   distinguish the two representations by their tags alone. *)
let natural_of_wide n =
  match Wide.to_int n with Some n -> Nat n | None -> Wide_nat n

let widen = function
  | Nat n when n >= 0 -> Wide.of_int n
  | Wide_nat n -> n
  | _ -> raise (Internal "expected a natural literal")

let natural_result = function
  | Some n -> natural_of_wide n
  | None -> raise (Resource_exhausted Literal)

let natural_zero = function Nat 0 -> true | _ -> false
let one = Wide.of_int 1

let natural_pred = function
  | Nat n when n > 0 -> Nat (n - 1)
  | Wide_nat n -> natural_of_wide (Wide.sub n one)
  | _ -> raise (Internal "expected a positive natural literal")

let natural_add a b =
  match (a, b) with
  | Nat x, Nat y when x <= max_int - y -> Nat (x + y)
  | _ -> natural_result (Wide.add (widen a) (widen b))

let natural_sub a b =
  match (a, b) with
  | Nat x, Nat y -> Nat (max 0 (x - y))
  | _ -> natural_of_wide (Wide.sub (widen a) (widen b))

let natural_mul a b =
  match (a, b) with
  | Nat x, Nat y when x = 0 || y <= max_int / x -> Nat (x * y)
  | _ -> natural_result (Wide.mul (widen a) (widen b))

let natural_div_mod n m =
  (* The divisor is suc m. Avoid constructing it when it exceeds n. *)
  if compare_literals n m <= 0 then (Nat 0, n)
  else
    match (n, m) with
    | Nat n, Nat m -> (Nat (n / (m + 1)), Nat (n mod (m + 1)))
    | _ -> (
        match Wide.div_mod (widen n) (widen (natural_add m (Nat 1))) with
        | Some (q, r) -> (natural_of_wide q, natural_of_wide r)
        | None -> raise (Internal "zero successor"))

let checked_add left right =
  if left > max_int - right then raise (Resource_exhausted Literal);
  left + right

let checked_mul left right =
  if left <> 0 && right > max_int / left then raise (Resource_exhausted Literal);
  left * right

let rec field_at fields index =
  (* Constructor fields are stored newest first. *)
  match fields with
  | value :: rest -> if index = 0 then value else field_at rest (index - 1)
  | [] -> raise (Internal "missing constructor field")

(* In the codomain [B x], checking the operand can solve B to a constant
   family. Inspect only the current solution and its supplied applications.
   A projection or a missing lambda leaves the dependency unknown. *)
let codomain_needs_argument ?uses st (closure : closure) =
  (* Spend one unit per node. A negative result also covers syntax outside
     the binder-free fragment, which uses ordinary evaluation. *)
  let rec remaining budget = function
    | _ when budget <= 0 -> -1
    | Var 0 | Lam _ | Pi _ | Sort _ -> -1
    | Var _ | Def _ | Con _ | Lit _ | Meta _ -> budget - 1
    | Proj (record, _, _) -> remaining (budget - 1) record
    | App (fn, arg) -> remaining (remaining (budget - 1) fn) arg
  in
  let rec ignores_last binders body spine =
    match (body, spine) with
    | _, [] -> remaining 256 body >= 0
    | Lam (_, inner), EApp _ :: rest when binders > 0 ->
        ignores_last (binders - 1) inner rest
    | _ -> false
  in
  match closure.body with
  | App (Var i, Var 0) when i > 0 && i <= 32 && st.operand_capture = None -> (
      (* Conservative: an unrecognised cell counts as used. *)
      match (lookup closure.env (i - 1)).operand_raw with
      | VFlex (id, spine) -> (
          match st.metas.(id).solution with
          | Some (VLam (_, family)) -> not (ignores_last 32 family.body spine)
          | _ -> true)
      | VLam (_, family) -> not (ignores_last 0 family.body [])
      | _ -> true)
  | body -> uses_argument uses body
