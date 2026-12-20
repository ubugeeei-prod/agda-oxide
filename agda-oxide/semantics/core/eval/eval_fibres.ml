module Function = Eval_function
module Interval = Eval_interval
module Operands = Eval_operands
module Build = Operands.Build

let ( <@> ) = Operands.( <@> )

type system = Universe | Glue of Term.glue_names * Term.value * Term.value

(* Adjacent transports share a coordinate. The inner Glue transport
   may also start at empty extent.
   Inspect only the immediate source, leaving arbitrary nested Glue
   computations neutral until their constructor is available. *)
let adjacent ?(empty_inner = false) ?engine st id extent base eliminate =
  let expose value =
    match engine with
    | None -> value
    | Some (e : Operands.engine) -> e.force st value
  in
  let slot = function
    | Term.VRigid (k, []) -> k
    | v -> (
        match Interval.interval_view st v with
        | Interval_complement (Term.VRigid (k, [])) -> k
        | _ -> -1)
  in
  let point = function Term.VCon _ | Term.VLit _ -> true | _ -> false in
  let k = slot (expose extent) in
  k >= 0
  &&
  if eliminate then point (expose base)
  else
    match expose base with
    | Term.VDef (h, [ Term.EApp v; Term.EApp r; _; _ ]) when h = id ->
        let inner = expose (Operands.force_operand st r) in
        (slot inner = k
        || empty_inner
           && Interval.interval_endpoint st inner = Some Term.Interval_zero)
        && point (expose (Operands.force_operand st v))
    | _ -> false

(* Agda's two transport rules have the same generalized composition
   over the base and the same final correction along the fibre path.
   The map back to the base and the extension proof depend on the
   system. Keep all three coordinate binders distinct. *)
let transport (engine : Operands.engine) st id (names : Term.kan_names) size la
    face sides a extent base ~system ~eliminate =
  let exception Unsupported in
  let require b = if not b then raise Unsupported in
  try
    let kit =
      match st.Term.universe_kit with None -> raise Unsupported | Some k -> k
    in
    require (st.faces.path_elim >= 0 && st.faces.union >= 0);
    let constant_data a =
      match engine.force st a with
      | Term.VDef (head, []) when head >= 0 && not st.globals.(head).sealed -> (
          match st.globals.(head).definition with
          | Term.Datatype d ->
              d.defined && (not d.record) && d.parameters = 0 && d.indices = 0
          | _ -> false)
      | _ -> false
    in
    let literal = function
      | Term.VRigid (_, []) -> true
      | x -> (
          match Interval.interval_view st x with
          | Interval_complement (Term.VRigid (_, [])) -> true
          | _ -> false)
    in
    let stationary =
      eliminate
      && (match system with Glue _ -> true | Universe -> false)
      && Interval.interval_endpoint st extent = Some Term.Interval_zero
      && constant_data a
      && (match Interval.interval_view st face with
         | Interval_join (l, r) -> literal l && literal r
         | _ -> false)
      && Eval_limits.rigid_bound engine st face <= size
    in
    let extension =
      match system with
      | Universe ->
          require
            (eliminate
            || Interval.adjacent_transport engine st id extent base
            || (match engine.force st a with
               | Term.VDef (_, [ _; _; _; Term.EApp source; _; _ ]) as dom
                 when Function.glue_domain st dom
                      && constant_data (Operands.force_operand st source) -> (
                   adjacent st id extent base false
                   ||
                   match engine.force st base with
                   | Term.VDef (op, [ _; _; _; _; _ ]) ->
                       literal extent && op = st.faces.hcomp
                   | Term.VDef (h, [ Term.EApp v; Term.EApp r; _; _ ])
                     when h = id ->
                       Interval.interval_endpoint st extent
                       = Some Term.Interval_zero
                       && adjacent st id
                            (Operands.force_operand st r)
                            (Operands.force_operand st v)
                            true
                   | _ -> false)
               | _ -> false)
            || constant_data a
               && (literal extent
                  ||
                  match engine.force st base with
                  | Term.VDef (op, [ _; _; _; _; _ ]) -> op = st.faces.hcomp
                  | _ -> false));
          None
      | Glue (g, lt, equiv) ->
          require
            (adjacent ~engine ~empty_inner:true st id extent base eliminate
            || stationary
            || Interval.interval_endpoint st extent = Some Term.Interval_zero
               &&
               match engine.force st base with
               | Term.VCon _ | Term.VLit _ -> eliminate
               | Term.VDef (h, [ _; _; _; _; _ ]) -> h = st.faces.hcomp
               | Term.VDef (h, [ Term.EApp v; Term.EApp r; _; _ ])
                 when h = id && constant_data a ->
                   adjacent st id
                     (Operands.force_operand st r)
                     (Operands.force_operand st v)
                     true
               | _ -> false);
          (* Keep dependent base families neutral. Reopening their
             fillers here can expand a hierarchy of transported proofs. *)
          require
            (match engine.force st a with
            | Term.VDef (head, args)
              when head >= 0 && not st.globals.(head).sealed -> (
                match st.globals.(head).definition with
                | Term.Datatype data ->
                    data.defined && (not data.record) && data.indices = 0
                    && data.parameters <= 8
                    && List.compare_length_with args data.parameters = 0
                    && Eval_limits.rigid_bound engine st a <= size
                | _ -> false)
            | _ -> false);
          let ext =
            match kit.extension with None -> raise Unsupported | Some v -> v
          in
          require
            (size > 0 && size < 4096 && g.uniform_paths = Some kit.fibre_path);
          Some (g, ext, lt, equiv)
    in
    let uniform =
      match Interval.uniform_face engine st names size face with
      | Some u -> u
      | None -> raise Unsupported
    in
    let zero = Term.VDef (names.endpoints.zero, []) in
    let one = Term.VDef (names.endpoints.one, []) in
    let line =
      let quote =
        match system with
        | Universe -> Eval_readback.quote
        | Glue _ -> Eval_quotation.quote_faces
      in
      Function.close_transport_line engine st size
        (Function.abstract_line ~quote engine st size)
    in
    let phi = line face in
    let total i =
      Interval.interval_endpoint st (engine.force st (engine.apply st phi i))
      = Some Term.Interval_one
    in
    require (total one <> eliminate && (stationary || total zero = eliminate));
    let b = Build.create () in
    let cap = Build.capture b in
    let eval term =
      let body = term 0 in
      engine.eval st (Build.environment b) body
    in
    let l = cap (line la) and ty = cap (line a) and t = cap (line sides) in
    let u = cap uniform and p = cap phi and psi = cap extent and x = cap base in
    let z = cap zero
    and e = cap one
    and o = cap (Term.VDef (Term.erased, [])) in
    let global, lam, call = Build.(global, lambda, applied) in
    let neg i = global names.negation <@> i in
    let join i j = global names.endpoints.max <@> i <@> j in
    let meet i j = global names.endpoints.min <@> i <@> j in
    let partial v = lam ~irrelevant:true "o" (fun _ -> v) in
    let union level carrier left right v w =
      call (global st.faces.union)
        [ level; left; right; partial carrier; partial v; partial w ]
    in
    let move level family r v =
      call (global id) [ lam "j" level; lam "j" family; r; v ]
    in
    let sub level carrier r v =
      call (global kit.sub_in) [ level; carrier; r; v ]
    in
    let extra =
      Option.map
        (fun (g, ext, lt, eq) -> (g, ext, cap (line lt), cap (line eq)))
        extension
    in
    let unglue i =
      match extra with
      | Some (_, ext, k, eq) ->
          call (global ext.unglue)
            [ l <@> i; k <@> i; ty <@> i; p <@> i; t <@> i; eq <@> i; x ]
      | None ->
          let level = l <@> i in
          let universe d = Term.Sort (Term.Universe (level d)) in
          let src =
            sub (global Term.level_suc <@> level) universe (p <@> i) (ty <@> i)
          in
          call (global kit.unglue_u) [ level; p <@> i; t <@> i; src; x ]
    in
    let at i j = t <@> i <@> j <@> o in
    let at_side i =
      match extra with
      | Some (_, _, k, _) -> (k <@> i, t <@> i <@> o)
      | None -> (l <@> i, at i e)
    in
    let fill i =
      move
        (fun j -> fst (at_side (meet i j)))
        (fun j -> snd (at_side (meet i j)))
        (join psi (neg i))
        x
    in
    let back i y =
      match extra with
      | Some (g, _, k, eq) ->
          call (global g.equiv_fun)
            [ k <@> i; l <@> i; t <@> i <@> o; ty <@> i; eq <@> i <@> o; y ]
      | None -> move (fun _ -> l <@> i) (fun j -> at i (neg j)) z y
    in
    let forward i y =
      move (fun j -> l <@> join j i) (fun j -> ty <@> join j i) i y
    in
    let r = join psi u in
    let last = l <@> e and carrier = ty <@> e in
    let bottom = cap (eval (forward z (unglue z))) in
    let walls i =
      let wall =
        union (l <@> i) (ty <@> i) psi u (unglue i) (back i (fill i))
      in
      union last carrier r (neg r) (forward i (wall <@> o)) bottom
    in
    let target =
      cap
        (eval
           (call (global st.faces.hcomp)
              [ last; carrier; join r (neg r); lam "i" walls; bottom ]))
    in
    let fibre =
      match extra with
      | Some (_, ext, k, eq) ->
          let level = k <@> e and dest = t <@> e <@> o in
          let max_level = global Term.level_max <@> level <@> last in
          let family y =
            call (global st.faces.path)
              [ last; lam "i" (fun _ -> carrier); back e y; target ]
          in
          let fibre_type =
            call (global ext.sigma) [ level; last; dest; lam "y" family ]
          in
          let pair y =
            call (fun _ -> Term.Con ext.pair) [ y; lam "i" (fun _ -> target) ]
          in
          let partial =
            union max_level fibre_type psi u (pair x) (pair (fill e))
          in
          let witness =
            call (global ext.equiv_proof)
              [ level; last; dest; carrier; eq <@> e <@> o; target; r; partial ]
          in
          call (global ext.sub_out)
            [ max_level; fibre_type; r; partial; witness ]
      | None ->
          let pt = union last (at e e) psi u x (fill e) in
          call (global kit.witness)
            [
              last;
              lam "i" (fun i -> at e (neg i));
              r;
              pt;
              sub last carrier r target;
            ]
    in
    let point d = Term.Proj (fibre d, 0, kit.fibre_point) in
    let path d = Term.Proj (fibre d, 1, kit.fibre_path) in
    if not eliminate then Some (eval point)
    else
      let side j =
        let alpha =
          call
            (global st.faces.path_elim)
            [ last; lam "i" (fun _ -> carrier); back e point; target; path; j ]
        in
        union last carrier (p <@> e) psi alpha target
      in
      Some
        (eval
           (call (global st.faces.hcomp)
              [ last; carrier; join (p <@> e) psi; lam "j" side; target ]))
  with Unsupported -> None

type box_map =
  | Reversed of int * Term.value
  | Equivalence of int * Term.value * Term.value

(* The outer box contributes the unglued walls. On the inner face
   fill the outer box up to i and map the result to the base. *)
let unglue_box (engine : Operands.engine) st id (names : Term.kan_names) map
    level face family carrier extent sides base =
  let b = Build.create () in
  let cap = Build.capture b in
  let l = cap level and p = cap face and t = cap family in
  let ty = cap carrier and r = cap extent and u = cap sides and x = cap base in
  let global, lam, call = Build.(global, lambda, applied) in
  let neg i = global names.negation <@> i in
  let join i j = global names.endpoints.max <@> i <@> j in
  let meet i j = global names.endpoints.min <@> i <@> j in
  let proof = global Term.erased in
  let partial v = lam ~irrelevant:true "o" (fun _ -> v) in
  let union level ty left right v w =
    call
      (global st.Term.faces.union)
      [ level; left; right; partial ty; partial v; partial w ]
  in
  let compose level ty f walls start =
    call (global st.faces.hcomp) [ level; ty; f; lam "i" walls; start ]
  in
  let wall i = u <@> i <@> proof in
  let fill k target i =
    compose k target
      (join r (neg i))
      (fun j -> union k target r (neg i) (wall (meet i j)) x)
      x
  in
  let unglue, back =
    match map with
    | Reversed (transport, sub) ->
        let a = cap sub in
        let side i = t <@> i <@> proof in
        let unglue y = call (global id) [ l; p; t; a; y ] in
        let back i =
          call (global transport)
            [
              lam "j" (fun _ -> l);
              lam "j" (fun j -> side (neg j));
              global names.endpoints.zero;
              fill l (side (global names.endpoints.one)) i;
            ]
        in
        (unglue, back)
    | Equivalence (fn, lt, equiv) ->
        let k = cap lt and eq = cap equiv and target = t <@> proof in
        let unglue y = call (global id) [ l; k; ty; p; t; eq; y ] in
        let back i =
          call (global fn) [ k; l; target; ty; eq <@> proof; fill k target i ]
        in
        (unglue, back)
  in
  let walls i = union l ty r p (unglue (wall i)) (back i) in
  Term.enter st;
  let body = compose l ty (join r p) walls (unglue x) 0 in
  let result = engine.eval st (Build.environment b) body in
  st.depth <- st.depth - 1;
  result
