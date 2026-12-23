(* A tactic can ask for the type of a pattern lambda whose branches are
   still unknown, only to read the goals of the branches:
   [λ { (c x₁ … xₙ) → unknown ; _ → unknown }]. *)

module Values = Reflection_values

(* The lambda or its type has another form, and takes the ordinary path. *)
exception Unsupported

let refuse () = raise Unsupported
let require condition = if not condition then refuse ()

let is_ordinary (binder : Term.binder) =
  binder.visibility = Term.Explicit
  && (not binder.irrelevant) && not binder.erased

(* The fields of a reflected value with the constructor [tag]. *)
let fields (r : Values.run) tag value =
  Term.tick r.e.core;
  match Values.view r value with
  | Term.VCon (id, args) when id = tag ->
      List.map (Eval.force_operand r.e.core) args
  | _ -> refuse ()

let rec items (r : Values.run) limit value =
  Term.tick r.e.core;
  let force = Eval.force_operand r.e.core in
  match Values.view r value with
  | Term.VCon (nil, []) when nil = r.kit.nil -> []
  | Term.VCon (cons, [ head; tail ]) when cons = r.kit.cons && limit > 0 ->
      let head = force head in
      head :: items r (limit - 1) (force tail)
  | _ -> refuse ()

let argument (r : Values.run) value =
  match fields r r.kit.arg value with
  | [ info; value ] when Values.argument_info r info = Term.Explicit -> value
  | _ -> refuse ()

let require_unknown (r : Values.run) value =
  require (fields r r.kit.unknown value = [])

let require_variable (r : Values.run) value index =
  match fields r (Values.need r.e r.token "AGDAPATVAR") value with
  | [ found ] -> require (Values.natural r found = index)
  | _ -> refuse ()

(* The names of the telescope and the pattern of [tel ⊢ p → unknown]. *)
let read_clause (r : Values.run) value =
  match fields r (Values.need r.e r.token "AGDACLAUSECLAUSE") value with
  | [ telescope; patterns; body ] -> (
      require_unknown r body;
      let name entry =
        match fields r (Reflection_declarations.sigma_pair r) entry with
        | [ name; type_ ] ->
            require_unknown r (argument r type_);
            Values.text_of r name
        | _ -> refuse ()
      in
      let names = List.map name (items r 8 telescope) in
      match items r 1 patterns with
      | [ pattern ] -> (names, argument r pattern)
      | _ -> refuse ())
  | _ -> refuse ()

(* The names of the fields, the constructor and its patterns in a lambda
   whose second clause is a variable. *)
let read_split (r : Values.run) lambda =
  match fields r (Lazy.force r.pattern_lambda) lambda with
  | [ clauses; arguments ] -> (
      require (fields r r.kit.nil arguments = []);
      match items r 2 clauses with
      | [ first; second ] -> (
          let names, pattern = read_clause r first in
          (match read_clause r second with
          | [ "_" ], variable -> require_variable r variable 0
          | _ -> refuse ());
          match fields r (Values.need r.e r.token "AGDAPATCON") pattern with
          | [ constructor; patterns ] ->
              (names, Values.name r constructor, items r 8 patterns)
          | _ -> refuse ())
      | _ -> refuse ())
  | _ -> refuse ()

(* Whether the run is a single attempt in the original context, without
   anything that changes how terms are read or compared. *)
let is_plain_attempt (r : Values.run) (ctx : Context.t) =
  r.speculating && !(r.catching) = 1 && (not r.strict) && (not r.handled)
  && (not !(r.normalising))
  && (not (Options.two_level r.e.options))
  && Options.cubical r.e.options = `None
  && r.excluded = Values.No_exclusions
  && r.clause = None && r.inserted = [] && r.kit.order = None
  && ctx.env == r.origin.env
  && not (Eval.rewriting_active r.e.core)

(* A constructor with fields of a finished, transparent and inductive
   datatype without indices, which can be split without eta or K. *)
let splittable_constructor (e : Session.state) id =
  let core = e.core in
  require
    (id >= 0
    && id < core.scope.completed_globals
    && Term.rewrite_rules_for core id = []);
  let constructor =
    match (Term.global core id).definition with
    | Term.Constructor constructor -> constructor
    | _ -> refuse ()
  in
  let datatype = constructor.datatype in
  require
    (datatype < core.scope.completed_globals
    && (not (Term.global core datatype).sealed)
    && Term.rewrite_rules_for core datatype = []);
  let data = Term.datatype_info core datatype in
  let excluded table id = Session.Ids.mem table id in
  require
    (constructor.ordinal >= 0
    && constructor.ordinal < Array.length data.constructors
    && data.constructors.(constructor.ordinal) = id
    && (not (excluded e.session.higher_inductive datatype))
    && (not (excluded e.session.coinductive datatype))
    && (not (excluded e.session.unmatchable datatype))
    && (not (excluded e.session.irrelevant id))
    && Indices.datatype_sort_is e datatype (function
         | Term.VUniverse _ -> true
         | _ -> false)
    && data.defined && data.indices = 0
    && data.parameters = constructor.parameters
    && constructor.fields > 0 && constructor.fields <= 8
    && constructor.parameters <= 16
    && not (Term.global core id).sealed);
  constructor

(* The type of the constructor's fields at the parameters of [domain]. *)
let field_telescope (r : Values.run) (ctx : Context.t) id
    (constructor : Term.constructor) domain =
  let core = r.e.core in
  let parameters =
    match Eval.force core domain with
    | Term.VDef (data, spine) when data = constructor.datatype ->
        Values.arguments r spine
    | _ -> refuse ()
  in
  require
    (List.length parameters = constructor.parameters
    && not
         (Instances.exists_meta
            (fun meta -> not (Term.meta_solved core meta))
            (Eval.quote core ctx.level domain)));
  List.fold_left
    (fun type_ parameter ->
      match Eval.force core type_ with
      | Term.VPi (_, _, closure) -> Eval.instantiate core closure parameter
      | _ -> refuse ())
    (Term.global core id).type_value parameters

(* [value] in [scope], when it is a variable of the smaller context [ctx]. *)
let outer_variable (r : Values.run) (ctx : Context.t) (scope : Context.t) value
    =
  match Eval.force r.e.core value with
  | Term.VRigid (level, []) when level >= 0 && level < ctx.level ->
      Term.var (scope.level - level - 1)
  | _ -> refuse ()

type branch = {
  scope : Session.ctx;  (** The context that ends in the fields. *)
  values : Term.operand list;  (** The fields, the last one first. *)
  entries : Term.term list;
      (** The reflected telescope of the fields, the last one first. *)
}

(* Bind [names] to the fields of a constructor, and require that its result
   is [domain]. *)
let rec open_fields (r : Values.run) (ctx : Session.ctx) ~domain branch type_
    names =
  let e = r.e and kit = r.kit in
  let scope = branch.scope in
  match names with
  | [] ->
      require (Unify.convertible e.core scope.level type_ domain);
      branch
  | text :: rest -> (
      match Eval.force e.core type_ with
      | Term.VPi (binder, field, closure) when is_ordinary binder ->
          let value = Term.VRigid (scope.level, []) in
          let source = outer_variable r ctx scope field in
          let reflected =
            Quotation.reflect e kit scope.level scope.env
              (List.map Option.some scope.types)
              source None
          in
          let entry =
            Quotation.construct
              (Reflection_declarations.sigma_pair r)
              [ Term.Lit (Term.text text); Quotation.arg kit binder reflected ]
          in
          open_fields r ctx ~domain
            {
              scope = Session.bind e scope text binder field;
              values = { Term.operand_raw = value } :: branch.values;
              entries = entry :: branch.entries;
            }
            (Eval.instantiate e.core closure value)
            rest
      | _ -> refuse ())

(* Create the goals of both branches and remember that they belong to the
   same split. The result is the reflected goal of the first one. *)
let open_goals (r : Values.run) first ~scope ~target ~source ~other ~fallback =
  let e = r.e in
  let earlier = e.obligations and next = Term.meta_count e.core in
  let hole = Metas.typed_meta e scope r.token target in
  let reflected =
    Reflection_holes.local_hole r scope hole target (Some source)
  in
  ignore (Metas.typed_meta e other r.token fallback);
  (match e.obligations with
  | one :: two :: tail
    when tail == earlier
         && Term.meta_count e.core = next + 2
         && one.obligation_ctx.env == other.Context.env
         && two.obligation_ctx.env == scope.Context.env ->
      r.local_domains :=
        Session.Generated.add first
          (Values.Pattern (one, two))
          !(r.local_domains)
  | _ -> Session.unsupported e r.token "changed speculative branch obligations");
  reflected

(* The reflected lambda of which only the telescope and the goal of the
   first clause can be read. *)
let withheld_lambda (r : Values.run) (ctx : Session.ctx) branch goal =
  let hidden = Term.Def Term.erased in
  r.withheld := true;
  let clause =
    Quotation.construct
      (Values.need r.e r.token "AGDACLAUSECLAUSE")
      [
        Quotation.list r.kit (List.rev branch.entries);
        hidden;
        Session.quote r.e branch.scope goal;
      ]
  in
  let clauses = Quotation.construct r.kit.cons [ clause; hidden ] in
  Session.eval r.e ctx
    (Quotation.construct
       (Lazy.force r.pattern_lambda)
       [ clauses; Term.Con r.kit.nil ])

(* Check a standalone constructor split and its total variable alternative.
   The terms in both branches are holes, so no auxiliary definition is
   needed or available. Keep only the checked telescope and the first hole
   for an observation in the same reversible action. *)
let check (r : Values.run) (ctx : Session.ctx) first lambda type_ =
  let e = r.e in
  let core = e.core in
  try
    require (is_plain_attempt r ctx);
    let names, id, patterns = read_split r lambda in
    let constructor = splittable_constructor e id in
    let count = constructor.fields in
    require (List.length patterns = count && List.length names = count);
    List.iteri
      (fun index pattern ->
        require_variable r (argument r pattern) (count - 1 - index))
      patterns;
    let binder, domain, body =
      match Eval.force core type_ with
      | Term.VPi (binder, domain, body) when is_ordinary binder ->
          (binder, domain, body)
      | _ -> refuse ()
    in
    let telescope = field_telescope r ctx id constructor domain in
    let branch =
      open_fields r ctx ~domain
        { scope = ctx; values = []; entries = [] }
        telescope names
    in
    let scope = branch.scope in
    let target = Eval.instantiate core body (Term.VCon (id, branch.values)) in
    let source = outer_variable r ctx scope target in
    let other = Session.bind e ctx "_" binder domain in
    let fallback = Eval.instantiate core body (Term.VRigid (ctx.level, [])) in
    ignore (outer_variable r ctx other fallback);
    let next = Term.meta_count core in
    require
      (next > first
      && next <= first + 16
      && Term.meta_solved core first
      && core.postponed = []);
    let goal = open_goals r first ~scope ~target ~source ~other ~fallback in
    Some (withheld_lambda r ctx branch goal)
  with Unsupported -> None
