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
  let ids =
    List.map
      (fun name_token ->
        let spelling = Session.text e name_token in
        match kind with
        | Parse.Unquote_def -> (
            match Definitions.function_of e spelling with
            | Some id
              when match (Term.global e.Session.core id).Term.definition with
                   | Term.Function { Term.tree = None; _ } -> true
                   | _ -> false ->
                Hashtbl.replace generation.definable id ();
                id
            | _ ->
                Session.fail e name_token
                  ("Missing type signatures for unquoteDef " ^ spelling))
        | Parse.Unquote_decl | Parse.Unquote_data ->
            Session.fresh e name_token spelling Session.Definition;
            let id = Declarations.reserve e spelling in
            if e.session.terminating_scope then
              Session.Ids.replace e.session.assumed_terminating id ();
            Hashtbl.replace generation.reserved id (Some name_token);
            generation.scoped <- (id, name_token) :: generation.scoped;
            id)
      names
  in
  generation.told <- List.rev ids;
  (match (kind, ids) with
  | Parse.Unquote_data, data :: constructors ->
      generation.data <- Some (data, constructors)
  | _ -> ());
  let name_type = Term.VDef (Values.need e token "QNAME", []) in
  let inner =
    List.fold_left2
      (fun inner name_token id ->
        let spelling = Session.text e name_token in
        Context.define e.core inner spelling (Term.explicit spelling) name_type
          (Term.VLit (Term.Name (Term.Defined_name id))))
      ctx names ids
  in
  let computation =
    Session.erased_position e true (fun () ->
        Expression.check e inner value (Session.eval e inner (tc_unit e token)))
  in
  let r =
    { (Runs.start e ctx token) with generation = Lazy.from_val generation }
  in
  let continuation : Declarations.continuation =
    match before_final_clauses with None -> Done | Some use -> Final_local use
  in
  Fun.protect
    ~finally:(fun () -> e.generated <- Session.Generated.of_list [])
    (fun () ->
      (try
         Runs.capture_operands e (fun () ->
             ignore
               (Tc_interpreter.run r ctx
                  (Reflection_holes.declaration e inner computation)
                  continuation))
       with
      | Tc_run.Failed message -> Session.fail e token message
      | Tc_run.Commit_after_definition ->
          Session.fail e token Tc_run.commit_error);
      Runs.check_generated r generation);
  List.iter
    (fun (id, name_token) ->
      Declarations.bind_name ~at_signature:false e ctx id name_token;
      (* The reflected argument info decides instance visibility even
         inside an instance block. Its declarations are already handled. *)
      if e.instance_block = Some e.nesting then
        e.instance_declared <- id :: e.instance_declared)
    (List.rev generation.scoped)
