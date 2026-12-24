(* Running metaprograms: Agda's [unquote] and its interpreter of the TC
   monad, [Agda.TypeChecking.Unquote]. A TC computation is a value whose
   head is one of the operations that Agda.Builtin.Reflection binds; the
   interpreter reduces it to that head and performs the operation. Every
   term it builds from a reflected term is checked by the ordinary
   elaborator, so unquoting never bypasses the checker. Each step is charged
   to the core's step budget, which bounds the work, and an exhausted budget
   stays a resource failure. An operation that agx does not implement is
   refused as unsupported. *)

module Declarations = Reflection_declarations
module Runs = Hole_runs
module Values = Reflection_values

let run_tactic, macro = (Runs.run_tactic, Macros.macro)

(* [unquote tactic] against [expected]: the tactic, of type [Term → TC ⊤], is
   run on a new hole of type [expected], which is the result. *)
let unquote e ctx token tactic expected =
  let tactic =
    Expression.check_tree e ctx tactic
      (Session.eval e ctx (Quotation.tactic_type e token))
  in
  let r = Runs.start e ctx token in
  let hole = Metas.typed_meta e ctx token expected in
  Runs.run_on_hole r ctx
    (Eval.apply_tactic e.Session.core ctx.Context.env tactic)
    hole expected;
  hole

(* [TC ⊤]. *)
let tc_unit e token =
  Term.App
    ( Term.App
        (Term.Def (Values.need e token "AGDATCM"), Term.Def Term.level_zero),
      Term.Def (Values.need e token "UNIT") )

(* A function whose signature is waiting for its clauses. *)
let awaiting_clauses e name_token =
  let is_undefined id =
    match (Term.global e.Session.core id).Term.definition with
    | Term.Function { Term.tree = None; _ } -> true
    | _ -> false
  in
  let spelling = Session.text e name_token in
  match Definitions.function_of e spelling with
  | Some id when is_undefined id -> id
  | _ ->
      Session.fail e name_token
        ("Missing type signatures for unquoteDef " ^ spelling)

(* A new name, which the computation has to declare. *)
let reserve_name (e : Session.state) (generation : Tc_run.generation) name_token
    =
  let spelling = Session.text e name_token in
  Session.fresh e name_token spelling Session.Definition;
  let id = Declarations.reserve e spelling in
  if e.session.terminating_scope then
    Session.Ids.replace e.session.assumed_terminating id ();
  Hashtbl.replace generation.reserved id (Some name_token);
  generation.scoped <- (id, name_token) :: generation.scoped;
  id

(* The names that a computation generates, and their definitions. *)
let generated_names e (generation : Tc_run.generation) (kind : Parse.unquote)
    names =
  let generated name_token =
    match kind with
    | Parse.Unquote_def ->
        let id = awaiting_clauses e name_token in
        Hashtbl.replace generation.definable id ();
        id
    | Parse.Unquote_decl | Parse.Unquote_data ->
        reserve_name e generation name_token
  in
  let ids = List.map generated names in
  generation.told <- List.rev ids;
  (match (kind, ids) with
  | Parse.Unquote_data, data :: constructors ->
      generation.data <- Some (data, constructors)
  | _ -> ());
  ids

(* Run a computation, read with its operands captured, and check that it
   generated what it had to. *)
let generate (r : Tc_run.t) generation ctx computation continuation =
  let e = r.e in
  let run () =
    ignore (Tc_interpreter.run r ctx (computation ()) continuation)
  in
  Fun.protect
    ~finally:(fun () -> e.generated <- Session.Generated.of_list [])
    (fun () ->
      (try Runs.capture_operands e run with
      | Tc_run.Failed message -> Session.fail e r.token message
      | Tc_run.Commit_after_definition ->
          Session.fail e r.token Tc_run.commit_error);
      Runs.check_generated r generation)

(* Bring a generated name into scope. *)
let bind_generated (e : Session.state) ctx (id, name_token) =
  Declarations.bind_name ~at_signature:false e ctx id name_token;
  (* The reflected argument info decides instance visibility even
     inside an instance block. Its declarations are already handled. *)
  match e.instance_block with
  | Some { block_nesting; _ } when block_nesting = e.nesting ->
      e.instance_declared <- id :: e.instance_declared
  | _ -> ()

(* Agda's [unquoteDecl x₁ … xₙ = m] and [unquoteDef x₁ … xₙ = m]. In [m],
   checked in compile-time mode against [TC ⊤], each [xᵢ] stands for its
   [Name]. [unquoteDecl] makes the names, which [m] must declare and define;
   [unquoteDef] takes the functions whose signatures are waiting for their
   clauses, which [m] must define. [m] runs in the context of the
   declaration, and every definition it generates is checked as a written
   one is. *)
let declarations ?before_final_clauses e ctx token (kind : Parse.unquote) names
    value =
  let generation = Declarations.new_generation ~tactic:false in
  let ids = generated_names e generation kind names in
  let name_type = Term.VDef (Values.need e token "QNAME", []) in
  let bind_name inner name_token id =
    let spelling = Session.text e name_token in
    Context.define e.core inner spelling (Term.explicit spelling) name_type
      (Term.VLit (Term.Name (Term.Defined_name id)))
  in
  let inner = List.fold_left2 bind_name ctx names ids in
  let computation =
    Session.erased_position e true (fun () ->
        Expression.check e inner value (Session.eval e inner (tc_unit e token)))
  in
  let r =
    { (Runs.start e ctx token) with generation = Lazy.from_val generation }
  in
  let continuation : Tc_run.continuation =
    match before_final_clauses with None -> Done | Some use -> Final_local use
  in
  generate r generation ctx
    (fun () -> Declared_types.declaration e inner computation)
    continuation;
  List.iter (bind_generated e ctx) (List.rev generation.scoped)
