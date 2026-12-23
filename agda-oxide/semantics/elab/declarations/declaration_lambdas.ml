(* A pattern-matching lambda is an auxiliary function over the context. *)

(* A clause lambda in a signature can mention generalizable variables
   in the branches even when its type mentions none. Insert their
   binders after the enclosing section and apply them at the use. *)
let generalize_helper (e : Session.state) (ctx : Session.ctx) id generalization
    (fn : Term.function_) tree =
  let global = Term.global e.core id in
  let rec strip n type_ tree =
    if n = 0 then (type_, tree)
    else
      match (type_, tree) with
      | Term.Pi (_, _, body), Term.Bind rest -> strip (n - 1) body rest
      | _ -> raise (Term.Internal "lambda context")
  in
  let type_, tree = strip ctx.level global.type_ tree in
  let rename_clause, close_type, arguments =
    Generalization.signature_scope e ctx generalization
  in
  let count = List.length arguments in
  if count = 0 then Lambda_captures.reference e ctx id
  else
    let prefix = generalization.Session.outer.level in
    let slot i = if i < prefix then i else i + count in
    let offset ~inner i =
      if i < ctx.level - prefix + inner then i else i + count
    in
    let type_ = close_type type_ in
    let tree =
      Lambda_trees.rename
        ~visit:(fun () -> Term.tick e.core)
        ~slot ~offset ~rename_clause 0 tree
    in
    let type_value = Eval.eval e.core [] type_ in
    global.type_ <- type_;
    global.type_value <- type_value;
    fn.tree <- Some (Definitions.wrap (ctx.level + count) tree);
    Session.signature_reference e ctx id prefix arguments

let signature_reference (e : Session.state) (ctx : Session.ctx) id
    (generalization : Session.generalization) =
  match Lambda_trees.checked (Term.global e.core id) with
  | Some (fn, tree)
    when Term.global_count e.core = id + 1
         && ctx.level >= generalization.outer.level ->
      generalize_helper e ctx id generalization fn tree
  | _ -> Lambda_captures.reference e ctx id

(* In [apply (step x) (case y of λ where …)], the application result
   can select [step]. Its input type is the result type of the branches.
   Let the enclosing declaration check those choices once the case
   function is available for conversion. *)
let feeds_constructor (e : Session.state) (ctx : Session.ctx) expected =
  let consumes meta (choice : Session.constructor_obligation) =
    Term.tick e.core;
    match choice.constructor_candidates with
    | _ :: _ :: _ -> (
        match Eval.force e.core choice.constructor_type with
        | Term.VPi (_, input, _) -> (
            match Eval.force e.core input with
            | Term.VFlex (other, _) -> meta = other
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  e.constructor_obligations <> []
  &&
  match Eval.force e.core expected with
  | Term.VPi (_, _, body) -> (
      let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
      match Eval.force e.core result with
      | Term.VFlex (meta, _) ->
          List.exists (consumes meta) e.constructor_obligations
      | _ -> false)
  | _ -> false

(* A private pattern lambda can capture a record rebuilt by an enclosing
   split as well as its individual fields. Preserve the shape only when
   the complete telescope is passed unchanged. As for local definitions,
   the reconstructed slot contributes no row or column of its own. *)
let remember_records (e : Session.state) (ctx : Session.ctx) id reference =
  let rec complete count = function
    | Term.App (fn, Term.Var index) when index = count ->
        Term.tick e.core;
        complete (count + 1) fn
    | Term.Def head -> head = id && count = ctx.level
    | _ -> false
  in
  let earlier slot field =
    Term.tick e.core;
    match field.Term.operand_raw with
    | Term.VRigid (level, ([] | [ Term.EProj _ ])) -> level >= 0 && level < slot
    | _ -> false
  in
  let captured slot = function
    | Term.VCon (constructor, fields) ->
        let data = (Term.constructor_info e.core constructor).Term.datatype in
        Session.Ids.mem e.session.inductive_records data
        && (not (Term.eta_record e.core data))
        && List.for_all (earlier slot) fields
    | _ -> false
  in
  if
    e.nesting > 0 && e.where_prefix = 0 && List.exists not ctx.bound
    && complete 0 reference
  then (
    let captures =
      lazy
        (Term.charge e.core ctx.level;
         Array.make ctx.level None)
    in
    let slot = ref ctx.level in
    List.iter2
      (fun accessible cell ->
        Term.tick e.core;
        decr slot;
        if (not accessible) && captured !slot cell.Term.operand_raw then
          (Lazy.force captures).(!slot) <- Some cell.operand_raw)
      ctx.bound ctx.env;
    if Lazy.is_val captures then
      e.termination_captures <-
        (id, Iarray.of_array (Lazy.force captures)) :: e.termination_captures);
  reference

(* Clauses that project the result define a record value by copatterns, as
   the clauses of a function do. *)

let copattern_clause e ctx (expr : Parse.expr) name (clause : Parse.lam_clause)
    =
  let token =
    match clause.patterns with atom :: _ -> atom.first | [] -> expr.first
  in
  let lhs =
    Patterns.applied e ctx
      (Patterns.Lhs_name (name, expr.first, []))
      (Operators.resolve_pattern_arguments e ctx clause.patterns)
  in
  let where_ =
    Option.map
      (fun declarations -> Parse.Local_where declarations)
      clause.local_where
  in
  ( token,
    {
      Parse.lhs = expr;
      catchall = None;
      with_patterns = [];
      rewrites = [];
      using_ = [];
      withs = [];
      rhs = clause.body;
      where_;
    },
    lhs )

(* A size bound on a copattern can still depend on the enclosing
   application's result. Its declaration owns the helper's metas. *)
let has_open_size (e : Session.state) expected =
  let is_open = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VFlex (meta, _) -> Sizes.constrained e meta
        | _ -> false)
    | Term.EProj _ -> false
  in
  !(e.size_constraints) <> []
  &&
  match Eval.force e.core expected with
  | Term.VDef (_, spine) -> List.exists is_open spine
  | _ -> false

let define_by_copatterns e ctx (expr : Parse.expr) expected id name clauses =
  let clauses = List.map (copattern_clause e ctx expr name) clauses in
  Definitions.define_group ~allow_named:false
    ~defer_metas:(has_open_size e expected) e ctx id name expr.first clauses;
  fst (Session.global_reference e ctx id ctx.Context.level)

(* Other clauses only match arguments. *)

let node token patterns body =
  {
    Session.token;
    Session.catchall = Session.Unmarked;
    Session.patterns;
    Session.with_patterns = [];
    Session.rewrites = [];
    Session.using_ = [];
    Session.withs = [];
    Session.body;
    Session.where_ = None;
    Session.children = [];
    Session.used = false;
  }

let clause_nodes e ctx (expr : Parse.expr) =
  let token = expr.first in
  let node_of (clause : Parse.lam_clause) =
    if Option.is_some clause.local_where then
      Session.unsupported e token "a local block outside a copattern lambda";
    let arguments = Operators.resolve_pattern_arguments e ctx clause.patterns in
    node token
      (List.map (Patterns.argument_pattern e ctx) arguments)
      clause.body
  in
  match expr.form with
  | Parse.Absurd_lambda visibility ->
      let absurd =
        {
          Session.visibility = Operators.visibility_of visibility;
          Session.argument = None;
          Session.pattern = Session.P_absurd token;
          Session.origin = token;
        }
      in
      [ node token [ absurd ] None ]
  | Parse.Ext_lambda (_, clauses) -> List.map node_of clauses
  | _ -> raise (Term.Internal "not a pattern-matching lambda")

(* A branch placeholder can get its type from a later dependent
   field. Check coverage now and leave its obligation to the enclosing
   definition, whose metavariable range includes this helper. *)
let rec awaits_result (e : Session.state) ~signature level type_ =
  Term.tick e.core;
  match Eval.force e.core type_ with
  | Term.VPi (_, _, body) ->
      awaits_result e ~signature (level + 1)
        (Eval.instantiate e.core body (Term.VRigid (level, [])))
  | Term.VFlex _ -> not signature
  (* Comparing a type family with the other endpoint of an
     equality can determine levels in its branches. The helper
     has to be available before conversion can open them. *)
  | Term.VSort (Term.VUniverse _) -> true
  (* A record law can be replayed before the operation it mentions.
     The enclosing definition retries the equations after installing
     the operation and still checks every remaining hole. *)
  | result -> (not signature) && Metas.solution_has_meta e level result

let has_placeholder_body (node : Session.node) =
  match node.body with
  | Some { Parse.form = Parse.Underscore; _ } -> true
  | _ -> false

(* Whether the enclosing declaration settles the metavariables in the
   branches. *)
let defers_metas (e : Session.state) (ctx : Session.ctx) expected nodes =
  (* With a known domain the family is checked in the signature
     itself. Its levels are still in the signature's pending range. *)
  let within_signature () =
    match e.generalizing with
    | Some { created = []; _ } when Option.is_none e.quoted_patterns ->
        awaits_result e ~signature:true ctx.level expected
    | _ -> false
  in
  (* A later operand or the expected result can still select
     a branch's instance. Its obligations remain due in the
     enclosing declaration. *)
  let within_body () =
    (Term.postponed e.core <> [] && feeds_constructor e ctx expected)
    || Option.is_none e.generalizing
       && awaits_result e ~signature:false ctx.level expected
    || List.exists has_placeholder_body nodes
  in
  within_signature () || (e.nesting > 0 && within_body ())

(* The private helper belongs to the enclosing nonterminating
   function. Withhold its checked tree before returning a reference,
   leaving uncompiled and unrelated group members alone. *)
let withhold_non_terminating (e : Session.state) id =
  if
    e.non_terminating_body && e.nesting > 0 && (not e.shadowing)
    && e.sealing = Session.Transparent
    && Option.is_none e.generalizing
    && Option.is_none e.quoted_patterns
    && Option.is_some (Lambda_trees.checked (Term.global e.core id))
  then
    Session.withhold e id
      { Session.owner = Session.Non_terminating; withheld = None; eta = false }

let define_by_matching (e : Session.state) (ctx : Session.ctx)
    (expr : Parse.expr) expected id =
  let nodes = clause_nodes e ctx expr in
  let equations = Term.postponed e.core in
  let defer_metas = defers_metas e ctx expected nodes in
  Definitions.define_function ~defer_metas e ctx id expr.first nodes;
  withhold_non_terminating e id;
  Option.iter
    (fun quoted ->
      Session.Ids.replace quoted id
        (List.map (fun (node : Session.node) -> node.patterns) nodes))
    e.quoted_patterns;
  (match expr.form with
  | Parse.Absurd_lambda _ -> (Term.global e.core id).absurd_lambda <- true
  | _ -> ());
  match e.generalizing with
  | Some ({ created = _ :: _; _ } as generalization) ->
      signature_reference e ctx id generalization
  (* A path boundary can already have saved a call to the helper
     with every capture. Keep its arity until those equations run. *)
  | _ when Term.postponed e.core != equations ->
      remember_records e ctx id
        (fst (Heads.global_reference e ctx id ctx.level))
  | _ -> remember_records e ctx id (Lambda_captures.reference e ctx id)

(* The helper's signature keeps the family calls of the expected type for
   lossy inference, as a split's signature does. *)
let extended_lambda (e : Session.state) (ctx : Session.ctx) (expr : Parse.expr)
    expected =
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "λ-%d" e.auxiliaries in
  let id =
    Session.add_function e ctx name
      (Eval.quote_signature e.core ctx.level expected)
  in
  match expr.form with
  | Parse.Ext_lambda (_, clauses)
    when List.exists (Patterns.clause_projects e ctx) clauses ->
      define_by_copatterns e ctx expr expected id name clauses
  | _ -> define_by_matching e ctx expr expected id
