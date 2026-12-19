(* A failure of the computation: Agda's [typeError], a failed [unify], or a
   type error while checking an unquoted term. [catchTC] recovers from it. *)
exception Failed of string

(* An unquote error, outside the failures handled by catchTC. *)
exception Commit_after_definition

let commit_error = "Cannot use commitTC after declaring new definitions"

(* Definitions owned by one invocation of the TC interpreter. *)
type generation = {
  (* Names that [unquoteDecl] or [freshName] made and that are not declared
     yet, with the token that names each in the declaration, if any. *)
  reserved : (int, int option) Hashtbl.t;
  (* The functions that [defineFun] may define: the names of [unquoteDef]
     and the functions declared here. *)
  definable : (int, unit) Hashtbl.t;
  (* The names the declaration must leave defined, newest first. *)
  mutable told : int list;
  (* Reserving a name alone does not declare it. *)
  mutable dirty : bool;
  (* The names the declaration brings into scope, with their tokens. *)
  mutable scoped : (int * int) list;
  mutable next_key : int;
  tactic : bool;
  (* The datatype of [unquoteDecl data] and the constructors it names. *)
  mutable data : (int * int list) option;
}

(* Where the variables of a generated clause are: Agda numbers the
   variables bound in the term first, then the clause telescope, then the
   context of the definition. [slots] are the slots of the telescope's
   variables by Agda's index, found by name in the context [base] long where
   the term starts. *)
type clause_scope = {
  slots : int option array;
  base : int;
  outer : Session.ctx;
}

type quotation_origin =
  | Other_context
  | Original_context
  | Inferred_hole
  | Restricted_application of int * Term.term

type exclusions =
  | No_exclusions
  | One_exclusion of int
  | Several_exclusions
  | Functions of int list

type run = {
  excluded : exclusions;
  strict : bool;
  e : Session.state;
  token : int;
  kit : Quotation.kit;
  (* The holes that this run gave the computation, by metavariable: their
     term, their type, and the environment they belong to. *)
  holes : (Term.term * Term.value * Term.operand list) Session.Generated.t ref;
  queried : (int * int option) ref;
  local_domains : int Session.Generated.t ref;
  unit : int;
  operations : (int * string) list;
  pattern_lambda : int Lazy.t;
  (* Whether the computation was given a value that agx withholds, such as
     a type from [getContext]. *)
  withheld : bool ref;
  (* The withheld terms, by key: term, type, context size and origin. *)
  stand_ins :
    (int, Term.term * Term.term Lazy.t * int * quotation_origin) Hashtbl.t;
  (* [withNormalisation]'s setting for operations that process their result. *)
  normalising : bool ref;
  (* The context the computation started in: [inContext] extends it. *)
  origin : Session.ctx;
  (* The slots of the hidden lambdas that unquoting a lambda inserted.
     Agda resolves a reflected variable before it inserts them, so they
     have no number. *)
  inserted : int list;
  (* Most tactics never declare a name. *)
  generation : generation Lazy.t;
  (* A surrounding unification trial could undo a successful TC action
     without restoring its evidence table. *)
  owns_trials : bool;
  (* How many reversible TC computations are running, whose effects a failure
     undoes. *)
  catching : int ref;
  handled : bool;
  (* Within a generated clause: where its variables are. *)
  clause : clause_scope option;
}

(* [catchTC] and [runSpeculative] nest inside the core's solution
   trail. The trail handles assignments, fresh metas and equations.
   Keep the elaborator queues and the interpreter's reflection keys at
   the same rollback point. Fuel spent in a discarded branch stays spent. *)
let checkpoint r =
  let e = r.e in
  let core = e.Session.core in
  let first = Term.meta_count core in
  let limit = ref first in
  let holes = !(r.holes)
  and queried = !(r.queried)
  and local_domains = !(r.local_domains)
  and withheld = !(r.withheld)
  and stand_ins = Hashtbl.length r.stand_ins
  and obligations = e.obligations
  and constructors = e.constructor_obligations
  and instances = e.instance_obligations
  and sizes = !(e.size_constraints)
  and domains = !(e.size_domain_checks)
  and unquoted = e.unquoted
  and warnings = e.warnings
  and usages = e.deferred_usages
  and sites = e.user_warning_sites
  and trace = e.session.debug_trace
  and captured = core.operand_capture in
  let restore () =
    r.holes := holes;
    r.queried := queried;
    r.local_domains := local_domains;
    r.withheld := withheld;
    for key = Hashtbl.length r.stand_ins - 1 downto stand_ins do
      Hashtbl.remove r.stand_ins key
    done;
    (* A later fresh meta may reuse a discarded sort's index. *)
    for i = first to !limit - 1 do
      Session.Ids.remove e.session.open_sorts i;
      Session.Ids.remove e.session.instance_terms i
    done;
    e.obligations <- obligations;
    e.constructor_obligations <- constructors;
    e.instance_obligations <- instances;
    e.size_constraints := sizes;
    e.size_domain_checks := domains;
    e.unquoted <- unquoted;
    e.warnings <- warnings;
    e.deferred_usages <- usages;
    e.user_warning_sites <- sites;
    e.session.debug_trace <- trace;
    core.operand_capture <- captured
  in
  let within action =
    let depth = Term.depth core in
    Term.enter core;
    incr r.catching;
    Fun.protect ~finally:(fun () ->
        limit := Term.meta_count core;
        decr r.catching;
        Term.restore_depth core depth)
    @@ fun () ->
    (* Input positions carry prior operands across a nested action. *)
    core.operand_capture <-
      Option.map
        (fun (capture : Term.operand_capture) ->
          { capture with operands = Array.copy capture.operands })
        captured;
    e.user_warning_sites <-
      Option.map
        (fun table ->
          Term.charge core (Session.Ids.length table);
          Session.Ids.copy table)
        sites;
    action ()
  in
  (within, restore)

(* A withheld term: the reflection of [value], of type [type_], which Agda
   would build from the unreduced term it holds and agx cannot. It is an
   application of the erased stand-in to a key, which no computation can
   take apart. Unquoted, it is the value it stands for. *)
let withhold_as origin r (ctx : Session.ctx) value type_ =
  let key = Hashtbl.length r.stand_ins in
  let core = r.e.core in
  Hashtbl.replace r.stand_ins key
    ( Eval.quote core ctx.Context.level value,
      lazy (Eval.quote core ctx.level (Lazy.force type_)),
      ctx.level,
      if ctx.env != r.origin.env then Other_context else origin );
  r.withheld := true;
  Term.VDef
    ( Term.erased,
      [ Term.EApp { Term.operand_raw = Term.VLit (Term.Metavariable key) } ] )

let withhold ?(inferred_hole = false) r ctx value type_ =
  withhold_as
    (if inferred_hole then Inferred_hole else Original_context)
    r ctx value type_

(* A withheld value that is never unquoted, such as a function's clauses. *)
let withheld_value r =
  r.withheld := true;
  Term.VDef (Term.erased, [])

let caught r = { r with handled = true }

let restricts_functions r =
  match r.excluded with Functions _ -> true | _ -> false

let need e token name =
  match Session.builtin e name with
  | Some id -> id
  | None ->
      Session.fail e token
        ("unquote needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")

(* A value with the fields of a constructor in order: the core keeps them
   last first. *)
let view r value =
  match Eval.force r.e.core value with
  | Term.VCon (id, fields) -> Term.VCon (id, List.rev fields)
  | value -> value

(* A catchTC handler never receives the error message. Still require a
   canonical reflected definition before omitting its rendering. *)
let discarded_term r value =
  r.handled && !(r.withheld)
  &&
  match view r value with
  | Term.VCon (id, [ op ])
    when Some id = Session.builtin r.e "AGDAERRORPARTTERM" -> (
      match view r (Eval.force_operand r.e.core op) with
      | Term.VCon (tag, [ _; _ ]) -> tag = r.kit.def
      | _ -> false)
  | _ -> false

(* A value that is not canonical. One that waits for a metavariable is a
   computation Agda postpones until the metavariable is solved; agx refuses
   it. *)
let non_canonical r ?value what =
  if !(r.withheld) then
    Session.unsupported r.e r.token
      "a metaprogram that inspects a withheld reflection";
  (match value with
  | Some (Term.VFlex _) ->
      Session.unsupported r.e r.token
        "a metaprogram that waits for a metavariable"
  | Some (Term.VBlocked (_, _, blocker)) when blocker >= 0 ->
      Session.unsupported r.e r.token
        "a metaprogram that waits for a metavariable"
  | _ -> ());
  Session.fail r.e r.token ("Cannot unquote non-canonical " ^ what)

let rec reverse_arguments r values = function
  | [] -> values
  | Term.EApp value :: spine ->
      reverse_arguments r
        (Eval.force_operand r.e.Session.core value :: values)
        spine
  | Term.EProj _ :: _ -> non_canonical r "type checking computation"

let arguments r spine = reverse_arguments r [] spine

(* The items of a reflected list. *)
let rec items r value =
  Term.tick r.e.core;
  match view r value with
  | Term.VCon (nil, []) when nil = r.kit.nil -> []
  | Term.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
      let item = Eval.force_operand r.e.Session.core item in
      let rest = Eval.force_operand r.e.Session.core rest in
      item :: items r rest
  | value -> non_canonical r ~value "list"

let natural r value =
  match view r value with
  | Term.VLit (Term.Nat number) -> number
  | Term.VLit (Term.Wide_nat _) -> raise (Term.Resource_exhausted Term.Literal)
  | value -> non_canonical r ~value "natural number"

(* A name literal's definition, which need not be declared yet. *)
let declared_or_reserved r value =
  match view r value with
  | Term.VLit (Term.Name name) -> Term.name_target name
  | value -> non_canonical r ~value "name"

let name r value =
  match view r value with
  | Term.VLit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
    when match (Term.global r.e.core id).Term.type_ with
         | Term.Def head -> head = Term.erased
         | _ -> false ->
      (* Only operations with a defined missing-name case can recover. *)
      Session.unsupported r.e r.token "a name that is not declared yet"
  | Term.VLit (Term.Name name) ->
      let e = r.e in
      (match name with
      | Term.Copied_name { erased = true; spelling; _ }
        when e.Session.compile_time = 0 ->
          Session.fail e r.token
            ("[DefinitionIsErased] Identifier " ^ spelling
           ^ " is declared erased, so it cannot be used here")
      | _ -> ());
      let id = Term.name_target name in
      Heads.erased_use e r.token id;
      id
  | value -> non_canonical r ~value "name"

let visibility r value =
  match view r value with
  | Term.VCon (id, []) when id = r.kit.visible -> Term.Explicit
  | Term.VCon (id, []) when id = r.kit.hidden -> Term.Implicit
  | Term.VCon (id, []) when id = r.kit.instance -> Term.Instance
  | value -> non_canonical r ~value "visibility"

(* Keep quantity on binders. For an application the checked function
   type determines whether the operand is checked at compile time. *)
let argument_mode r value =
  match view r value with
  | Term.VCon (_, [ visibility_value; modality ]) -> (
      let visibility_value =
        Eval.force_operand r.e.Session.core visibility_value
      in
      let modality = Eval.force_operand r.e.Session.core modality in
      match view r modality with
      | Term.VCon (_, [ relevance; quantity ]) -> (
          let relevance = Eval.force_operand r.e.Session.core relevance in
          let quantity = Eval.force_operand r.e.Session.core quantity in
          match (view r relevance, view r quantity) with
          | Term.VCon (relevant, []), Term.VCon (omega, [])
            when relevant = r.kit.relevant && omega = r.kit.quantity ->
              (visibility r visibility_value, false)
          | Term.VCon (relevant, []), Term.VCon (zero, [])
            when relevant = r.kit.relevant && zero = r.kit.quantity_zero
                 && Options.erasure r.e.options ->
              (visibility r visibility_value, true)
          | _ ->
              Session.unsupported r.e r.token
                "unquoting an irrelevant or erased argument")
      | _ -> non_canonical r "modality")
  | _ -> non_canonical r "argument information"

let argument_info r value =
  match argument_mode r value with
  | visibility, false -> visibility
  | _, true ->
      Session.unsupported r.e r.token
        "unquoting an irrelevant or erased argument"

(* The index in [ctx] of the variable that Agda numbers [index]. Agda
   numbers the variables of the context only, and not the hidden lambdas
   that unquoting a lambda inserted. In a generated clause, the variables
   bound in its term come first, then those of its telescope, then those of
   the definition's context. *)
let variable r (ctx : Session.ctx) index =
  (* Among the first [limit] positions of [ctx]: [Left] the position of
     the variable numbered [remaining], or [Right] how many are numbered. *)
  let rec find limit remaining position count = function
    | value :: rest when position < limit -> (
        let value = Eval.force_operand r.e.Session.core value in
        match value with
        | Term.VRigid (slot, [])
          when slot = ctx.Context.level - 1 - position
               && not (List.mem slot r.inserted) ->
            if remaining = 0 then Either.Left position
            else find limit (remaining - 1) (position + 1) (count + 1) rest
        | _ -> find limit remaining (position + 1) count rest)
    | _ -> Either.Right count
  in
  match (r.clause, r.kit.order) with
  | None, Some order -> (
      let extra = ctx.level - Array.length order.ranks in
      if extra < 0 then None
      else
        match find extra index 0 0 ctx.env with
        | Either.Left position -> Some position
        | Either.Right count ->
            let rank = order.prefix - 1 - (index - count) in
            if rank < 0 then None else Some (ctx.level - 1 - order.slots.(rank))
      )
  | Some _, Some _ -> None
  | None, None -> (
      match find ctx.level index 0 0 ctx.env with
      | Either.Left position -> Some position
      | Either.Right _ -> None)
  | Some scope, None -> (
      match find (ctx.level - scope.base) index 0 0 ctx.env with
      | Either.Left position -> Some position
      | Either.Right count ->
          let index = index - count in
          let telescope = Array.length scope.slots in
          if index < telescope then
            Option.map (fun slot -> ctx.level - 1 - slot) scope.slots.(index)
          else
            Option.map
              (fun position -> ctx.level - scope.outer.level + position)
              (Quotation.agx_index r.e.Session.core scope.outer.level
                 scope.outer.env (index - telescope)))

let context_entries (r : run) (ctx : Session.ctx) entry =
  let rec entries slot binders telescope env =
    match (binders, telescope, env) with
    | binder :: bs, type_ :: ts, value :: vs -> (
        let rest () = entries (slot - 1) bs ts vs in
        match Eval.force_operand r.e.core value with
        | Term.VRigid (found, []) when found = slot ->
            entry slot binder type_ :: rest ()
        | _ -> rest ())
    | _ -> []
  in
  match r.kit.order with
  | Some order ->
      if ctx.env != r.origin.env then
        Session.unsupported r.e r.token "extending a reordered context";
      Array.fold_left
        (fun rest slot ->
          let i = ctx.level - 1 - slot in
          entry slot (List.nth ctx.binders i) (List.nth ctx.telescope i) :: rest)
        [] order.slots
  | None -> entries (ctx.level - 1) ctx.binders ctx.telescope ctx.env

let short_name name =
  List.nth
    (String.split_on_char '.' name)
    (List.length (String.split_on_char '.' name) - 1)

let placeholder token =
  { Parse.first = token; last = token; form = Parse.Underscore }

let projection r pattern_proj value =
  let e = r.e in
  match view r value with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg -> (
      let info = Eval.force_operand r.e.Session.core info in
      let item = Eval.force_operand r.e.Session.core item in
      match view r item with
      | Term.VCon (tag, [ field ]) when tag = pattern_proj ->
          let field = Eval.force_operand r.e.Session.core field in
          if argument_info r info <> Term.Explicit then
            Session.unsupported e r.token "a hidden generated projection";
          let field = name r field in
          if not (Session.Ids.mem e.Session.session.fields field) then
            raise (Failed "proj applied to a name that is not a field");
          Some field
      | _ -> None)
  | _ -> None

let define_projected r ctx id spelling clauses =
  let e = r.e in
  let clause ((before, fields), rhs) =
    if fields = [] then
      Session.unsupported e r.token
        "generated clauses with and without projections";
    let rec project lhs = function
      | [] -> lhs
      | (field, after) :: rest ->
          Term.tick e.Session.core;
          let depth = Term.depth e.core in
          Term.enter e.core;
          let lhs =
            let atom =
              { Parse.first = r.token; last = r.token; form = Parse.Ident }
            in
            project (Patterns.Lhs_field (lhs, [ field ], atom, after)) rest
          in
          Term.restore_depth e.core depth;
          lhs
    in
    let lhs = project (Patterns.Lhs_name (spelling, r.token, before)) fields in
    let clause : Parse.clause =
      {
        lhs = placeholder r.token;
        catchall = None;
        with_patterns = [];
        rewrites = [];
        using_ = [];
        withs = [];
        rhs;
        where_ = None;
      }
    in
    (r.token, clause, lhs)
  in
  Definitions.define_group ~allow_named:false e ctx id spelling r.token
    (List.map clause clauses)

let text_of r value =
  match view r value with
  | Term.VLit (Term.Text (bytes, start)) -> Term.text_contents bytes start
  | value -> non_canonical r ~value "string"

(* A pattern lambda can capture the enclosing context and split
   one more argument without introducing any fields. Its result
   remains below exactly the original telescope. *)
let single_pattern (p : Session.problem) =
  p.flexible > 0
  && p.flexible + 1 = p.ctx.level
  &&
  match p.exposed with [ slot ] -> slot.exposed_slot = p.flexible | _ -> false

(* Splitting a parameter can add fields and pattern aliases to the
   context. Use the original generated result only when the exposed
   slots describe a complete permutation of the telescope. *)
let generated_result e (p : Session.problem) =
  let core = e.Session.core in
  if
    p.owner < 0 || p.flexible <> 0 || p.boundaries <> []
    || not (Session.Ids.mem e.with_parents p.owner)
  then None
  else
    let count = List.length p.exposed in
    Term.charge core count;
    let seen = Array.make count false in
    let covers (parameter : Session.exposed) =
      let slot = parameter.exposed_slot in
      if slot < 0 || slot >= count || seen.(slot) then false
      else (
        seen.(slot) <- true;
        true)
    in
    let rec result n term =
      Term.tick core;
      match term with
      | Term.Pi (_, _, body) when n > 0 -> result (n - 1) body
      | _ when n = 0 -> Some term
      | _ -> None
    in
    if count <= p.ctx.level && List.for_all covers p.exposed then
      result count (Term.global core p.owner).type_
    else None

(* A field whose domain is a parameter of the enclosing datatype
   inherits the syntax of that argument. Check that the actual domain
   is the same value supplied by the clause target. *)
let generated_parameter ?written e (p : Session.problem)
    (info : Term.constructor) target signature =
  let core = e.Session.core in
  let rec field n term =
    Term.tick core;
    match term with
    | Term.Pi (_, _, body) when n > 0 -> field (n - 1) body
    | Term.Pi (b, Term.Var i, _)
      when n = 0 && i >= 0 && i < info.parameters
           && b.visibility = Term.Explicit -> (
        let pos = info.parameters - 1 - i in
        match Eval.force core p.target with
        | Term.VDef (d, spine) when d = info.datatype -> (
            match List.nth_opt (Session.arguments_of_spine e spine) pos with
            | Some value when value == target ->
                let result =
                  match written with
                  | Some _ -> written
                  | None -> generated_result e p
                in
                Option.bind result (fun written ->
                    match Term.spine_view [] written with
                    | Term.Def id, args when id = d -> List.nth_opt args pos
                    | _ -> None)
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  field info.parameters signature

(* A projection-like definition can forward a field while permuting
   its arguments. The raw application includes inferred record parameters
   that the general independence check cannot discard. Require a direct
   forwarding of the parameter prefix and a bare record variable. *)
let forwarded_projection e id args =
  let core = e.Session.core in
  let rec principal width position signature =
    Term.tick core;
    match signature with
    | Term.Pi (_, domain, _) when position = width -> (
        match Term.spine_view [] domain with
        | Term.Def record, params when record >= 0 -> (
            match Session.datatype_of e record with
            | Some { Term.record = true; _ } ->
                let rec prefix n = function
                  | [] -> n = 0
                  | Term.Var i :: rest when i = n - 1 ->
                      Term.tick core;
                      prefix i rest
                  | _ -> false
                in
                prefix width params
            | _ -> false)
        | _ -> false)
    | Term.Pi (_, _, body) -> principal width (position + 1) body
    | _ -> false
  in
  let rec forwarded depth args tree =
    Term.tick core;
    match (args, tree) with
    | _ :: rest, Term.Bind body -> forwarded (depth + 1) rest body
    | [], Term.Body term -> (
        let body = Unify.instantiate_solved core depth term in
        match Term.spine_view [] body with
        | Term.Def field, arguments when field >= 0 -> (
            match Session.projection_site e field with
            | Some (origin, width)
              when width > 0 && width < depth
                   && principal width 0 (Term.global core id).type_ ->
                let rec same_prefix n = function
                  | Term.Var i :: rest when i = depth - 1 - n ->
                      if n < width then same_prefix (n + 1) rest
                      else if
                        List.for_all
                          (function
                            | Term.Var i -> i >= 0 && i < depth - 1 - width
                            | _ -> false)
                          rest
                      then Some origin
                      else None
                  | _ -> None
                in
                same_prefix 0 arguments
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match Term.global core id with
  | {
   Term.definition = Term.Function { tree = Some tree; _ };
   projection_status = Term.Projection_candidate;
   sealed = false;
   _;
  }
    when not (Session.Ids.mem e.session.not_projection_like id) ->
      forwarded 0 args tree
  | _ -> None

(* An interval lambda must wait for the relation in a reversal.
   Use the result path to constrain its instance before reading the
   argument as an ordinary function. *)
let prepare_path (r : run) (ctx : Context.t) term ty expected items =
  let e, core = (r.e, r.e.core) in
  let explicit_lambda arg =
    match view r arg with
    | Term.VCon (id, [ info; item ])
      when id = r.kit.arg
           && fst (argument_mode r (Eval.force_operand core info))
              = Term.Explicit -> (
        match view r (Eval.force_operand core item) with
        | Term.VCon (id, _) -> id = r.kit.lam
        | _ -> false)
    | _ -> false
  in
  match items with
  | [ arg ]
    when Option.is_some (Session.path_type e expected) && explicit_lambda arg ->
      Instances.postponing e @@ fun () ->
      Term.set_origin core r.token;
      let term, ty = Heads.insert_implicit e ctx term ty in
      (match ty with
      | Term.VPi (binder, domain, body) -> (
          match Eval.force core domain with
          | Term.VFlex (m, Term.EApp _ :: Term.EApp _ :: _) -> (
              let result =
                Eval.instantiate core body (Term.VRigid (ctx.level, []))
              in
              match Eval.force core result with
              | Term.VFlex (n, _)
                when m = n
                     && not
                          (Session.mentions e
                             (Session.bind e ctx "" binder domain)
                             ctx.level result) ->
                  Session.unify e ctx r.token result expected;
                  ignore (Instances.resolve_index e term m)
              | _ -> ())
          | _ -> ())
      | _ -> ());
      (term, ty)
  | _ -> (term, ty)
