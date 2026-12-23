module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Readback = Eval_readback
module Tags = Eval_tags

(* Check the head on neutral inputs. A result family computing
   by case analysis on the transported value is not sufficient. *)
let require_result (engine : Operands.engine) st fn arity result =
  let rec codomain i n value =
    Term.tick st;
    match engine.force st value with
    | Term.VPi (_, _, c) when n > 0 ->
        codomain (i + 1) (n - 1) (engine.instantiate st c (Term.VRigid (i, [])))
    | Term.VDef (d, _) when n = 0 && d = result -> ()
    | _ -> raise Tags.Unknown
  in
  codomain 0 arity (Term.global st fn).Term.type_value

(* The constructor of [data] that [value] computes to. A constructor counts
   only once a transport has [moved] it: anywhere else the case tree would
   have seen it. *)
let rec tag (engine : Operands.engine) st depth moved data value =
  if depth = 0 then raise Tags.Unknown;
  Term.tick st;
  match engine.force st value with
  | Term.VCon (c, xs)
    when moved
         && (Term.constructor_info st c).Term.datatype = data
         && List.compare_length_with xs (Term.constructor_info st c).Term.fields
            = 0 ->
      c
  | Term.VDef
      (f, [ Term.EApp base; Term.EApp face; Term.EApp line; Term.EApp _ ])
    when f = st.Term.faces.transport ->
      let base = Operands.force_operand st base in
      let face = Operands.force_operand st face in
      let line = Operands.force_operand st line in
      Tags.require
        (Interval.interval_endpoint st (engine.force st face)
        = Some Term.Interval_zero);
      transported_tag engine st depth data base line
  | Term.VBlocked (f, spine, k) when k = Term.rigid && f >= 0 ->
      split_tag engine st depth moved data f spine
  | _ -> raise Tags.Unknown

(* Transport keeps the constructor when only the two indices of the family
   depend on the point. *)
and transported_tag engine st depth data base line =
  (* A neutral base has no observable tag. Look for the point
     before opening any families or codomains along the way. *)
  let c = tag engine st (depth - 1) true data base in
  Tags.indexed st data;
  let size = Limits.transport_bound engine st line in
  match engine.force st (engine.apply st line (Term.VRigid (size, []))) with
  | Term.VDef (head, Term.EApp _ :: Term.EApp _ :: params) when head = data ->
      let fixed = function
        | Term.EApp v ->
            let v = Operands.force_operand st v in
            not (Readback.mentions_parent engine st size v)
        | _ -> false
      in
      Tags.require (List.for_all fixed params);
      c
  | _ -> raise Tags.Unknown

(* A stuck function whose last split selects a clause by the constructor of
   its own argument. At most one argument may follow the split. *)
and split_tag engine st depth moved data fn spine =
  let count, source, branches = Tags.split st 0 (Tags.root st fn) in
  Tags.require
    ((Tags.ordinary st source).Term.indices = 2
    && List.compare_length_with spine 65 <= 0
    && List.for_all (function Term.EApp _ -> true | _ -> false) spine);
  let n = List.length spine in
  Tags.require (n = count || n = count + 1);
  (* Spines store the latest argument first. *)
  let argument =
    match List.nth spine (n - count) with
    | Term.EApp v -> Operands.force_operand st v
    | _ -> raise Tags.Unknown
  in
  let c = tag engine st (depth - 1) moved source argument in
  Tags.indexed st source;
  require_result engine st fn n data;
  Tags.select st source branches c (n - count) data

(* A plain enumeration in a universe: every constructor is a point. *)
let require_points st result =
  let info = Tags.ordinary st result in
  Tags.require
    (info.Term.parameters = 0 && info.indices = 0
    && Array.length info.constructors <= 32
    && Array.for_all
         (fun c -> (Term.constructor_info st c).Term.fields = 0)
         info.constructors
    &&
    match (Term.global st result).Term.type_value with
    | Term.VSort (Term.VUniverse _) -> true
    | _ -> false);
  info

(* Indexed transport does not expose its payload. A final case split
   returning a closed point can still observe the constructor selected
   by Agda's index transport clauses. Follow just that ordinal through
   constructor-producing splits. Never construct intermediate values. *)
let observed_tag (engine : Operands.engine) st id data slot scrutinee =
  try
    let n, source, branches = Tags.split st 0 (Tags.root st id) in
    Tags.require (n = slot + 1 && source = data);
    match Tags.target st n (Term.global st id).Term.type_ with
    | Term.Def result ->
        let info = require_points st result in
        let c = tag engine st 32 false data scrutinee in
        Tags.points st result info;
        let source = Tags.ordinary st data in
        if source.Term.indices = 0 then Tags.points st data source;
        let point = Tags.select st data branches c 0 result in
        This (engine.eval st [] (Term.Con point))
    | _ -> Null
  with Tags.Unknown -> Null
