include Head_names
include Head_elimination
include Head_projections
include Head_application
include Head_records
include Written_records

let check_operand, macro_head = Head_macros.(check_operand, macro_head)
let clause_lambda = Head_operands.clause_lambda

(* A later pair can fix [P] in [{y : A} → P y → Q y] before a
   local [map id (λ f → f x)] commits [f] to an explicit input. *)
let waits_for_local_callback (e : Session.state) ctx (expr : Parse.expr)
    expected =
  let ordinary (b : Term.binder) v =
    b.visibility = v && not (b.erased || b.irrelevant)
  in
  match expr.form with
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ name ];
            type_ = None;
            pattern = None;
            _;
          };
        ],
        { form = Raw_app [ { form = Ident; first; last }; _ ]; _ } )
    when first = last
         && String.equal (Session.text e name) (Session.text e first)
         && e.core.call_inference = Term.Unique
         && e.core.faces.path < 0
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      match Eval.force e.core expected with
      | Term.VPi (b, _, body) when ordinary b Term.Implicit -> (
          let x = Term.VRigid (ctx.Context.level, []) in
          match Eval.force e.core (Eval.instantiate e.core body x) with
          | Term.VPi (b, domain, _) when ordinary b Term.Explicit -> (
              match Eval.force e.core domain with
              | Term.VFlex (_, Term.EApp arg :: _) -> (
                  match Eval.force e.core (Eval.force_operand e.core arg) with
                  | Term.VRigid (slot, []) -> slot = ctx.level
                  | _ -> false)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Whether a proof macro would inspect a path with an open endpoint. *)
let open_path (e : Session.state) expected =
  (* A relation supplied by instance search can reduce to a path while
     both endpoints still depend on the proof itself. Let the ordinary
     operand checker run that macro in its original context. *)
  match expected with
  | Term.VFlex _ -> false
  | _ -> (
      match Eval.force e.core expected with
      | Term.VDef (id, [ Term.EApp y; Term.EApp _; Term.EApp _; Term.EApp _ ])
        when Session.builtin e "PATHP" = Some id -> (
          match Eval.force e.core (Eval.force_operand e.core y) with
          | Term.VFlex _ -> true
          | _ -> false)
      | _ -> false)

(* The name of a proof macro applied to arguments, when its goal is open. *)
let open_macro (e : Session.state) ctx tree expected =
  match tree with
  | Mixfix.Apply (Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom), _ :: _)
  | Mixfix.Leaf
      {
        form =
          Parse.Paren
            {
              form =
                Parse.Raw_app (({ form = Parse.Ident; _ } as atom) :: _ :: _);
              _;
            };
        _;
      }
    when Session.Ids.length e.session.macros > 0
         && Options.cubical e.options <> `None
         && e.core.operand_capture = None
         && (not (Eval.rewriting_active e.core))
         && macro_head e ctx atom && open_path e expected ->
      Some atom
  | _ -> None

(* The other operands of a substitution can still determine the path
   inspected by an applied proof macro. Keep the application intact, so
   replay quotes the written arguments in their original scope. *)
let pending_macro (e : Session.state) ctx tree expected =
  if e.core.solution_trail = None then open_macro e ctx tree expected else None

(* The signature of a local definition can leave such a path open, and the
   use of the definition determines it. Check the whole body after that use.
   Decision 3863. *)
let await_use (e : Session.state) ctx tree expected =
  if e.nesting = e.awaiting_body && e.core.solution_trail <> None then
    Option.iter
      (fun (atom : Parse.expr) -> raise (Session.Open_macro_goal atom.first))
      (open_macro e ctx tree expected)

(* Postfix selection can also retain a reexport whose enclosing
   record and principal argument are known. *)
let plain_projections ?(postfix = false) (e : Session.state) candidates =
  List.for_all
    (function
      | Session.Global { id; _ } ->
          (Session.Ids.mem e.session.fields id
          || postfix
             && Session.Ids.mem e.session.field_scoped id
             && not (Session.Ids.mem e.session.not_projection_like id))
          && not
               (Session.Ids.mem e.session.irrelevant id
               || Session.Ids.mem e.session.erased id)
      | _ -> false)
    candidates

let constructor_from_arguments, constructor_result_head =
  Head_candidates.(constructor_from_arguments, constructor_result_head)

let postpone_constructor, check_constructor =
  Head_constructors.(postpone_constructor, check_constructor)
