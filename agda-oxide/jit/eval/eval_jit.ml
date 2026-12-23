module Rules = Rules
module Admission = Admission
module Residual = Residual
module Residual_sample = Residual_sample
module Demand = Demand
module Projection_inputs = Projection_inputs
module Glue = Glue
module Glue_opening = Glue_opening
module Glue_readback = Glue_readback
module Transport_bound = Transport_bound
module Transport_prefix = Transport_prefix
module Projected_family = Projected_family
module Path_calls = Path_calls
module Path_sources = Path_sources
module Partial_spines = Partial_spines
module Rigid_level = Rigid_level
module Rigid_maximum = Rigid_maximum

type input = Variable of int | Evaluate of int

(* A slot call depends only on the observed solution. Global actions
   additionally depend on the current definition of the head. *)
type action =
  | Neutral of Term.definition
  | Transport of Term.definition
  | Apply
  | Forward
  | Discard

type t = {
  meta : int;
  solution : Term.value option;
  arity : int;
  head : int;
  action : action;
  inputs : input iarray;
  operands : Term.term iarray;
}

let operands p = p.operands

let rule p =
  match p.action with
  | Neutral _ -> Rules.Neutral
  | Transport _ -> Rules.Transport
  | Apply | Forward | Discard -> Rules.Apply

let[@inline] native (st : Term.t) =
  match st.evaluation with
  | Term.Families { mode = Term.Native; _ } -> true
  | _ -> false

let[@zero_alloc] valid p (st : Term.t) ~arity =
  p.arity = arity && native st
  && st.call_inference = Term.Unique
  && Eval.can_reuse_opening st && p.meta < st.meta_count
  && st.metas.(p.meta).solution == p.solution
  &&
  match p.action with
  | Apply | Forward | Discard -> true
  | Neutral definition | Transport definition ->
      p.head < st.global_count
      &&
      let g = st.globals.(p.head) in
      (not g.sealed) && g.definition == definition

(* The generic application collector is strict and visits operands from
   right to left. Decline cases with a separate evaluation order. *)
let rec application n args = function
  | Term.App (fn, x) when n < Rules.max_arguments ->
      application (n + 1) (x :: args) fn
  | Term.Def id when n > 0 -> (id, n, args)
  | _ -> raise Exit

let compile rules (st : Term.t) meta solution arity leaf =
  let head, arguments, args = application 0 [] leaf in
  let rule =
    match Rules.find rules ~head ~arguments with
    | Some rule -> rule
    | None -> raise Exit
  in
  if head >= st.global_count then raise Exit;
  let g = st.globals.(head) in
  if g.sealed then raise Exit;
  let action =
    match (rule, g.definition) with
    | Rules.Neutral, (Term.Axiom | Term.Datatype _) -> Neutral g.definition
    | Rules.Transport, Term.Primitive (Term.Kan (Term.Transport, _)) ->
        Transport g.definition
    | _ -> raise Exit
  in
  (match args with
  | [ (Term.App _ as a); b ] when a == b -> raise Exit
  | [ _; _; Term.App _ ] -> raise Exit
  | _ -> ());
  let residual = ref [] and next = ref 0 in
  let input = function
    | Term.Var k -> if k < 0 || k >= arity then raise Exit else Variable k
    | term ->
        let i = !next in
        incr next;
        residual := term :: !residual;
        Evaluate i
  in
  let inputs = Iarray.of_list (List.map input args) in
  {
    meta;
    solution;
    arity;
    head;
    action;
    inputs;
    operands = Iarray.of_list (List.rev !residual);
  }

(* For f (g x), the shared code reads x, calls g, then calls f. Only
   variables may occur in this grammar, so no closure can capture the
   freshly bound slice. The outer function's slot is a site parameter. *)
let compile_slots meta solution arity head operand =
  let slot k = if k < 0 || k >= arity then raise Exit else k in
  let rec inputs n = function
    | Term.Var k -> [ Variable (slot k) ]
    | Term.App (Term.Var k, x) when n < Rules.max_arguments ->
        Variable (slot k) :: inputs (n + 1) x
    | _ -> raise Exit
  in
  {
    meta;
    solution;
    arity;
    head = slot head;
    action = Apply;
    inputs = Iarray.of_list (inputs 1 operand);
    operands = [::];
  }

let prepare ?(slot_calls = false) rules (st : Term.t) ~meta ~observed ~arity =
  if
    (not (native st))
    || meta < 0 || meta >= st.meta_count || arity < 2 || arity > 32
    || st.metas.(meta).solution != observed
  then None
  else
    match observed with
    | Some (Term.VLam (_, { env = []; body })) -> (
        match Eval.applied_leaf body (arity - 1) with
        | Null -> None
        | This leaf -> (
            try
              match leaf with
              | Term.App (Term.Var k, x) when slot_calls ->
                  Some (compile_slots meta observed arity k x)
              | _ -> Some (compile rules st meta observed arity leaf)
            with Exit -> None))
    | _ -> None

let[@inline] accepts p st env =
  List.compare_length_with env p.arity = 0 && valid p st ~arity:p.arity

let[@inline] slot p i =
  match Iarray.get p.inputs i with
  | Variable k -> k
  | Evaluate _ -> assert false

(* [accepts] has excluded rewriting. These two apply branches only
   extend a spine. In particular, never force a flexible head here. *)
let[@inline] extends (st : Term.t) = function
  | Term.VRigid _ -> true
  | Term.VDef (id, _) when id >= 0 && id < st.global_count -> (
      match st.globals.(id).definition with
      | Term.Axiom | Term.Datatype _ -> true
      | _ -> false)
  | _ -> false

module Edge = struct
  type producer = Read | Extend | Call
  type consumer = Identity | Capture | Other

  type profile = {
    plan : t;
    limit : int;
    counts : int array;
    mutable visits : int;
    mutable misses : int;
    mutable repeated : int;
  }

  let max_visits = 65536

  let create ~limit plan =
    match plan.action with
    | Apply
      when limit > 0 && limit <= max_visits && Iarray.length plan.inputs <= 2 ->
        Some
          {
            plan;
            limit;
            counts = Array.make 9 0;
            visits = 0;
            misses = 0;
            repeated = 0;
          }
    | _ -> None

  let[@inline] index producer consumer =
    (match producer with Read -> 0 | Extend -> 3 | Call -> 6)
    + match consumer with Identity -> 0 | Capture -> 1 | Other -> 2

  let count p producer consumer = p.counts.(index producer consumer)
  let misses p = p.misses
  let repeated p = p.repeated

  let[@zero_alloc] record p st env =
    if p.visits = p.limit then false
    else (
      p.visits <- p.visits + 1;
      let plan = p.plan in
      (if not (accepts plan st env) then p.misses <- p.misses + 1
       else
         let outer = Eval.read_cell st env plan.head in
         let consumer =
           match outer with
           | Term.VLam (_, { body = Term.Var 0; _ }) -> Identity
           | Term.VLam (_, { body = Term.Var k; _ }) when k > 0 -> Capture
           | _ -> Other
         in
         let producer =
           if Iarray.length plan.inputs = 1 then Read
           else
             let inner = Eval.read_cell st env (slot plan 0) in
             if inner == outer then p.repeated <- p.repeated + 1;
             if extends st inner then Extend else Call
         in
         let i = index producer consumer in
         p.counts.(i) <- p.counts.(i) + 1);
      p.visits = p.limit)

  let select p ~windows ~saving_per_hit ~extra_per_miss ~setup =
    if p.visits <> p.limit then None
    else
      let forward =
        count p Read Identity + count p Extend Identity + count p Call Identity
      and discard = count p Read Capture + count p Extend Capture in
      let hits, action =
        if forward > discard then (forward, Forward) else (discard, Discard)
      in
      if hits <= p.limit / 2 then None
      else
        match
          Admission.estimate ~hits ~misses:(p.limit - hits) ~windows
            ~saving_per_hit ~extra_per_miss ~setup
        with
        | None -> None
        | Some offer -> Some ({ p.plan with action }, offer)
end

(* Read only immutable cells before the producer. A capture can bypass
   a slot read or a pure spine extension. An identity still needs the
   producer's exact outcome. On a guard miss run both operations once. *)
let edge p st env =
  let f = Eval.read_cell st env p.head in
  let last = Iarray.length p.inputs - 1 in
  let produce () =
    let x = Eval.read_cell st env (slot p last) in
    if last = 0 then x else Eval.apply st (Eval.read_cell st env (slot p 0)) x
  in
  match (p.action, f) with
  | Forward, Term.VLam (_, { body = Term.Var 0; _ }) ->
      let value = produce () in
      Term.enter st;
      st.depth <- st.depth - 1;
      value
  | Discard, Term.VLam (_, { body = Term.Var k; env = captured })
    when k > 0 && (last = 0 || extends st (Eval.read_cell st env (slot p 0))) ->
      Term.enter st;
      let value = Eval.read_cell st captured (k - 1) in
      st.depth <- st.depth - 1;
      value
  | _ -> Eval.apply st f (produce ())

(* Preserve fresh binding cells whenever a residual expression might
   capture its environment. Evaluate each input on every invocation. *)
let interpret p st env =
  if not (accepts p st env) then Null
  else (
    Term.enter st;
    let bound =
      if Iarray.length p.operands = 0 then env else Eval.bind_slice env [] []
    in
    let rec collect i rest =
      if i < 0 then rest
      else
        let arg =
          match Iarray.get p.inputs i with
          | Variable slot -> Eval.read_cell st env slot
          | Evaluate k -> Eval.eval st bound (Iarray.get p.operands k)
        in
        collect (i - 1) (arg :: rest)
    in
    let last = Iarray.length p.inputs - 1 in
    let result =
      match p.action with
      | Neutral _ -> Term.VDef (p.head, Term.spine_of (collect last []))
      | Transport definition ->
          Eval.apply_definition st p.head definition (collect last [])
      | Forward | Discard -> edge p st env
      | Apply ->
          let read i =
            match Iarray.get p.inputs i with
            | Variable k -> Eval.read_cell st env k
            | Evaluate _ -> assert false
          in
          let rec call i x =
            if i < 0 then Eval.apply st (Eval.read_cell st env p.head) x
            else call (i - 1) (Eval.apply st (read i) x)
          in
          call (last - 1) (read last)
    in
    st.depth <- st.depth - 1;
    This result)

(* The source of [extends] for the value [g]. *)
let extends_source =
  "(match g with Term.VRigid _ -> true | Term.VDef (i, _) when i>=0 && \
   i<st.Term.global_count -> (match st.Term.globals.(i).definition with \
   Term.Axiom | Term.Datatype _ -> true | _ -> false) | _ -> false)"

(* The source of [edge], with its answer in [answer]. *)
let emit_edge source p ~head =
  let out fmt = Printf.bprintf source fmt in
  let last = Iarray.length p.inputs - 1 in
  out "let f=Eval.read_cell st env %s in\n" head;
  if last = 1 then out "let g=Eval.read_cell st env %d in\n" (slot p 0);
  let x = Printf.sprintf "(Eval.read_cell st env %d)" (slot p last) in
  let producer = if last = 0 then x else "(Eval.apply st g " ^ x ^ ")" in
  out "let answer=match f with\n";
  (match p.action with
  | Forward ->
      out "| Term.VLam (_, {body=Term.Var 0; _}) ->\n";
      out "let v=%s in Term.enter st; st.Term.depth <- st.Term.depth - 1; v\n"
        producer
  | _ ->
      out "| Term.VLam (_, {body=Term.Var k; env=c}) when k>0";
      if last = 1 then out " && %s" extends_source;
      out
        " -> Term.enter st; let v=Eval.read_cell st c (k-1) in st.Term.depth \
         <- st.Term.depth - 1; v\n");
  out "| _ -> Eval.apply st f %s in\n" producer

(* Bind each input, from the last to the first, and return their names. A
   call of slots applies each to the answer of the next. *)
let emit_inputs source p =
  let out fmt = Printf.bprintf source fmt in
  let n = Iarray.length p.inputs in
  for i = n - 1 downto 0 do
    out "let a%d=" i;
    (match Iarray.get p.inputs i with
    | Variable k when p.action = Apply && i < n - 1 ->
        out "Eval.apply st (Eval.read_cell st env %d) a%d" k (i + 1)
    | Variable k -> out "Eval.read_cell st env %d" k
    | Evaluate k -> out "Eval.eval st bound (Iarray.get _operands %d)" k);
    out " in\n"
  done;
  List.init n (Printf.sprintf "a%d")

let emit_answer source p ~head =
  let out fmt = Printf.bprintf source fmt in
  match p.action with
  | Forward | Discard -> emit_edge source p ~head
  | Neutral _ ->
      let app name = "Term.EApp {Term.operand_raw=" ^ name ^ "}" in
      let spine = List.rev_map app (emit_inputs source p) in
      out "let answer=Term.VDef (%s,[%s]) in\n" head (String.concat ";" spine)
  | Apply ->
      ignore (emit_inputs source p);
      out "let answer=Eval.apply st (Eval.read_cell st env %s) a0 in\n" head
  | Transport _ ->
      let arguments = emit_inputs source p in
      out
        "let answer=Eval.apply_definition st %s \
         st.Term.globals.(%s).definition [%s] in\n"
        head head
        (String.concat ";" arguments)

(* Only bounded indices and fixed templates enter the generated function.
   Use explicit bindings to make order independent of OCaml argument order. *)
let emit_function source p ~shared =
  let out fmt = Printf.bprintf source fmt in
  if shared then out "(fun st env head _operands -> Term.enter st;\n"
  else out "(fun st env _operands -> Term.enter st;\n";
  if Iarray.length p.operands > 0 then
    out "let bound=Eval.bind_slice env [] [] in\n";
  emit_answer source p ~head:(if shared then "head" else string_of_int p.head);
  out "st.Term.depth <- st.Term.depth - 1; answer)"

let emit p =
  let source = Buffer.create 512 in
  emit_function source p ~shared:false;
  Buffer.contents source

module Batch = struct
  type code =
    Term.t -> Term.operand list -> int -> Term.term iarray -> Term.value

  let run p code st env =
    if not (accepts p st env) then Null
    else This (code st env p.head p.operands)

  let max_sites = Admission.max_sites

  (* Sort bounded instructions once. Compare no syntax or evaluator values.
     Each site then gets a direct code slot in the original order. *)
  let compare_shape p q =
    let kind p =
      match p.action with
      | Neutral _ -> 0
      | Transport _ -> 1
      | Apply -> 2
      | Forward -> 3
      | Discard -> 4
    in
    let by_action = Int.compare (kind p) (kind q) in
    if by_action <> 0 then by_action
    else
      let n = Iarray.length p.inputs in
      let by_length = Int.compare n (Iarray.length q.inputs) in
      let rec loop i =
        if i = n then 0
        else
          match (Iarray.get p.inputs i, Iarray.get q.inputs i) with
          | Variable a, Variable b | Evaluate a, Evaluate b ->
              if a = b then loop (i + 1) else Int.compare a b
          | Variable _, Evaluate _ -> -1
          | Evaluate _, Variable _ -> 1
      in
      if by_length <> 0 then by_length else loop 0

  let render plan order ids =
    let source = Buffer.create 512 in
    let id = ref (-1) and previous = ref (-1) in
    Array.iter
      (fun i ->
        if ids.(i) >= 0 then (
          if !previous < 0 || compare_shape (plan i) (plan !previous) <> 0 then (
            incr id;
            Printf.bprintf source "let f%d = " !id;
            emit_function source (plan i) ~shared:true;
            Buffer.add_string source " in\n");
          ids.(i) <- !id;
          previous := i))
      order;
    Buffer.add_string source "[:";
    Array.iter (fun id -> if id >= 0 then Printf.bprintf source " f%d;" id) ids;
    Buffer.add_string source " :]";
    Buffer.contents source

  let emit plans =
    let count = Iarray.length plans in
    if count = 0 || count > max_sites then None
    else
      let order = Array.init count Fun.id in
      let plan i = Iarray.get plans i in
      Array.stable_sort (fun i j -> compare_shape (plan i) (plan j)) order;
      Some (render plan order (Array.make count 0))

  let priced ~limit ~fixed ~(schedule_cost @ local) candidates =
    let n = Iarray.length candidates in
    let plan i = fst (Iarray.get candidates i) in
    let count = ref 0 in
    let gains =
      Array.init n (fun i ->
          match snd (Iarray.get candidates i) with
          | None -> 0
          | Some (offer : Admission.offer) ->
              incr count;
              offer.net)
    in
    if !count = 0 then None
    else
      let next = ref 0 in
      let order =
        Array.init !count (fun _ ->
            while gains.(!next) = 0 do
              incr next
            done;
            let i = !next in
            incr next;
            i)
      in
      let compare i j = compare_shape (plan i) (plan j) in
      Array.stable_sort compare order;
      let price i =
        let p = plan i in
        schedule_cost (rule p) p.inputs
      in
      match
        Schedule.select ~limit ~fixed ~order ~gains
          ~same:(fun i j -> compare i j = 0)
          ~price
      with
      | None -> None
      | Some selected ->
          (* Reuse the schedule order. The source and the installation table
             both skip unselected sites in original input order. *)
          let indices = ref [] in
          for i = n - 1 downto 0 do
            if selected.(i) then indices := i :: !indices else gains.(i) <- -1
          done;
          Some (Iarray.of_list !indices, render plan order gains)

  let emit_selected ?schedule_cost ~limit ~fixed candidates =
    if
      Iarray.length candidates > max_sites
      || limit <= 0 || limit > max_sites || fixed < 0
    then None
    else
      match schedule_cost with
      | Some schedule_cost -> priced ~limit ~fixed ~schedule_cost candidates
      | None -> (
          match Admission.select ~limit ~fixed (Iarray.map snd candidates) with
          | None -> None
          | Some sites ->
              let plans =
                Iarray.map (fun i -> fst (Iarray.get candidates i)) sites
              in
              Option.map (fun source -> (sites, source)) (emit plans))
end
