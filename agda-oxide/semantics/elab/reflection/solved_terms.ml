(* The syntax that a checked term stands for: let definitions are unfolded
   and solved metavariables are replaced by their solutions. An unsolved one
   has no reflection yet: Agda waits for it, and agx refuses the quotation. *)

module Terms = Written_terms

(* Only let definitions have substitution semantics. A user definition,
   including an INLINE one, remains observable by its own name. *)
let let_body e token id arguments =
  let core = e.Session.core in
  let rec beta body arguments =
    match (body, arguments) with
    | Term.Lam (_, body), argument :: rest ->
        Term.tick core;
        beta (Terms.substitute core [ argument ] body) rest
    | _ -> Terms.apply body arguments
  in
  let rec apply given tree arguments =
    Term.tick core;
    match (tree, arguments) with
    | Term.Bind rest, argument :: arguments ->
        apply (argument :: given) rest arguments
    | Term.Body body, _ -> beta (Terms.substitute core given body) arguments
    | Term.Bind _, [] ->
        Session.unsupported e token
          "quotation of a partially applied let function"
    | _ ->
        Session.unsupported e token "quotation of a let with pattern matching"
  in
  match (Term.global core id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> apply [] tree arguments
  | _ -> Session.unsupported e token "quotation of an unavailable let"

(* What to do with a solution whose syntax was not recorded: refuse it, read
   it back from its value, or read it back and report, in the reference, that
   the form of a number was lost. *)
type readback = Saved_only | Read_back | Macro_argument of bool ref
type reading = { e : Session.state; token : int; read_back : readback }

let refuse r reason = Session.unsupported r.e r.token reason

(* The term that unquote gave the hole [term], as Agda solves it. *)
let unquoted_solution r level env term meta value =
  match List.assoc_opt meta r.e.Session.unquoted with
  | Some (hole, solution, size)
    when size = level && Term.equal_terms hole term
         && Unify.convertible r.e.core level value
              (Eval.eval r.e.core env solution) ->
      Some solution
  | _ -> None

(* The syntax recorded for a metavariable that instance search solved. *)
let instance_solution r level env meta arguments value =
  let e = r.e in
  let agrees term =
    Unify.convertible e.Session.core level value (Eval.eval e.core env term)
  in
  let applies_let term =
    match Term.spine_view [] term with
    | Term.Def id, _ -> Session.Ids.mem e.session.let_values id
    | _ -> false
  in
  match Session.Ids.find_opt e.session.instance_terms meta with
  | Some (count, found) when List.length arguments = count -> (
      match found with
      | Term.Def _ when agrees found -> Some found
      | Term.App _ when (not (Terms.mentions_number found)) && applies_let found
        ->
          let body = Terms.substitute e.core (List.rev arguments) found in
          if agrees body then Some body
          else refuse r "quoteTerm of a moved local instance"
      | _ -> None)
  | _ -> None

(* agx's value of [suc zero] is the literal [1]: the form of a number cannot
   be read back, except from the predecessor of a literal. *)
let check_numbers r meta solution =
  let literal_predecessor =
    match solution with
    | Term.Lit (Term.Nat _ | Term.Wide_nat _) ->
        r.e.Session.core.metas.(meta).syntax = Term.Literal_predecessor
    | _ -> false
  in
  if Terms.mentions_number solution && not literal_predecessor then
    match r.read_back with
    | Macro_argument unavailable -> unavailable := true
    | Saved_only | Read_back ->
        refuse r
          "quoteTerm of a solved metavariable whose solution holds a natural \
           number"

(* The index of the variable that slot [index] is an alias of. A later
   pattern can alias a field already introduced by a split. Constructor
   values do not preserve syntax such as zero versus 0. *)
let aliased_variable r level env index =
  let core = r.e.Session.core in
  match Eval.force_operand core (List.nth env index) with
  | Term.VRigid (slot, [])
    when slot >= 0 && slot < level
         && Quotation_variables.variable_slot core level env (level - 1 - slot)
    ->
      level - 1 - slot
  | _ -> refuse r "quoteTerm of a variable that a pattern defines"

let rec instantiate r level env term =
  let e = r.e in
  let core = e.Session.core in
  Term.tick core;
  let head, arguments = Term.spine_view [] term in
  match head with
  | Term.Def id when Session.Ids.mem e.session.let_values id ->
      let depth = Term.depth core in
      Term.enter core;
      Fun.protect
        ~finally:(fun () -> Term.restore_depth core depth)
        (fun () -> instantiate r level env (let_body e r.token id arguments))
  | Term.Var index
    when not (Quotation_variables.variable_slot core level env index) ->
      apply r level env
        (Term.Var (aliased_variable r level env index))
        arguments
  | Term.Meta meta ->
      instantiate r level env (solution r level env term meta arguments)
  | Term.Def id
    when r.read_back = Saved_only && Session.Ids.mem e.session.fields id ->
      (* The reflector leaves out the parameters of a projection. Their
         solutions have no observable syntax in this quotation. *)
      let record, _ = Session.Ids.find e.session.fields id in
      let parameters = (Term.datatype_info core record).Term.parameters in
      Terms.apply head
        (List.mapi
           (fun index argument ->
             if index < parameters then argument
             else instantiate r level env argument)
           arguments)
  | _ when arguments <> [] ->
      apply r level env (instantiate r level env head) arguments
  | Term.Lam (binder, body) -> Term.Lam (binder, under r level env body)
  | Term.Pi (binder, domain, codomain) ->
      Term.Pi
        ( Term.map_binder_terms (instantiate r level env) binder,
          instantiate r level env domain,
          under r level env codomain )
  | Term.Proj (record, field, projection) ->
      Term.Proj (instantiate r level env record, field, projection)
  (* A sort is reflected from the value of its level. *)
  | _ -> term

and apply r level env head arguments =
  List.fold_left
    (fun head argument -> Term.App (head, instantiate r level env argument))
    head arguments

and under r level env body =
  instantiate r (level + 1) (Quotation_kit.fresh level :: env) body

(* The syntax of the solution of [meta], applied to [arguments] in [term]. *)
and solution r level env term meta arguments =
  let core = r.e.Session.core in
  match Eval.force core (Eval.eval core env term) with
  | Term.VFlex _ -> refuse r "quoteTerm of a term with unsolved metavariables"
  | value -> (
      match unquoted_solution r level env term meta value with
      | Some solution -> solution
      | None when r.read_back = Saved_only ->
          refuse r "quoteTC of a solution without recorded syntax"
      | None -> (
          match instance_solution r level env meta arguments value with
          | Some solution -> solution
          | None ->
              let solution = Eval.quote core level value in
              check_numbers r meta solution;
              solution))

(* Finish visiting the whole argument even when its syntax must be
   withheld. A later unsolved hole still blocks the quotation. *)
let instance_source e token level env term =
  let unavailable = ref false in
  let source =
    instantiate
      { e; token; read_back = Macro_argument unavailable }
      level env term
  in
  (source, !unavailable)

let macro_source e token level env term =
  let source, unavailable = instance_source e token level env term in
  if unavailable then None else Some source

let instantiate ~read_back e token level env term =
  let read_back = if read_back then Read_back else Saved_only in
  instantiate { e; token; read_back } level env term
