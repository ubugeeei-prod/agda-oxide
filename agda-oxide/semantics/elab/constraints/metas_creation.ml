(* In monomorphic modules an inferred universe level cannot depend on any
   local variable. Ordinary term metavariables keep their scope. *)
let fresh_universe_level e ctx =
  let level =
    if Options.universe_polymorphism e.Session.options then
      Session.eval e ctx (Session.fresh_meta e ctx)
    else Term.VFlex (Term.fresh_meta e.core, [])
  in
  (match level with
  | Term.VFlex (id, arguments) when Options.cumulativity e.options ->
      Term.mark_default_level e.core id (List.length arguments)
  | _ -> ());
  level

(* A metavariable inserted for an argument of a known type. Once it is solved,
   the type of its solution must agree with that type; this is what determines
   universe levels such as the [a] in [{A : Set a}]. *)
let expect_meta_type ?(binder = false) ?(unused_domain_sort = false) e ctx token
    meta type_ =
  let mode =
    if e.Session.compile_time > 0 then Session.Compile_time
    else if Options.erasure e.options then Session.Run_time_with_erasure
    else Session.Run_time
  in
  e.obligations <-
    {
      Session.obligation_ctx = ctx;
      Session.obligation_meta = meta;
      Session.obligation_type = type_;
      Session.obligation_token = token;
      Session.obligation_mode = mode;
      Session.obligation_irrelevant = e.erasing > 0;
      Session.obligation_binder = binder;
      Session.obligation_unused_sort = unused_domain_sort;
      Session.obligation_field = Null;
    }
    :: e.obligations;
  Sizes.bounded_meta e ctx token meta type_

(* A typed hole has a quantity obligation. Keep erased locals in
   scope so the solution can pass them to erased arguments. *)
let fresh_argument e ctx =
  if Options.erasure e.Session.options then Context.fresh_meta e.core ctx
  else Session.fresh_meta e ctx

let typed_meta ?unused_domain_sort e ctx token type_ =
  let term =
    if Option.is_some e.Session.generalizing then fresh_argument e ctx
    else
      let scope =
        if e.compile_time > 0 || Options.erasure e.options then ctx
        else Context.without_erased ctx
      in
      Context.fresh_typed_meta e.core scope
  in
  let meta = Session.eval e ctx term in
  (if Options.cumulativity e.options then
     match (meta, Eval.force e.core type_) with
     | Term.VFlex (id, spine), Term.VDef (level, [])
       when level = Term.level_type ->
         Term.mark_default_level e.core id (List.length spine)
     | _ -> ());
  expect_meta_type ?unused_domain_sort e ctx token meta type_;
  term

(* Agda's [scopeCheckTactic]: a tactic on an explicit or instance binder is
   ignored with a warning. *)
let hidden_tactic e visibility tactic =
  match tactic with
  | Some (tactic : Parse.expr) when visibility <> Term.Implicit ->
      Session.warn e tactic.first Warnings.UselessTactic
        "Ignoring `tactic' attribute for non-hidden (explicit or instance) \
         binder";
      None
  | tactic -> tactic

(* agx runs tactics on relevant arguments only. *)
let refuse_tactic_binder e token (binder : Term.binder) =
  if Option.is_some binder.tactic && binder.irrelevant then
    Session.unsupported e token "a tactic on an irrelevant argument"

(* An omitted hidden argument: a metavariable of its type. When the binder
   has a tactic, Agda's [implicitNamedArgs] runs it on the metavariable at
   once, under the argument's modality. Only a relevant hidden binder keeps
   a tactic. *)
let omitted_with_result ~expected e ctx token (binder : Term.binder)
    (closure : Term.closure) type_ =
  let ctx = Context.argument_scope binder ctx in
  Session.erased_position e binder.erased (fun () ->
      let meta = typed_meta e ctx token type_ in
      (match binder.tactic with
      | None -> ()
      | Some tactic ->
          let result =
            match expected with Null -> None | This ty -> Some (closure, ty)
          in
          e.Session.hooks.run_tactic ~result e ctx token
            (Eval.eval e.core closure.Term.env tactic)
            meta type_);
      meta)

let omitted_meta e ctx token binder closure type_ =
  omitted_with_result ~expected:Null e ctx token binder closure type_

(* An omitted hidden irrelevant argument, or an omitted irrelevant field: as
   upstream, a metavariable that must be solved, so evidence is required
   even though its value is erased. Conversion can solve it from erased
   evidence that it meets. *)
let irrelevant_meta e ctx token ~erased type_ =
  let id = Term.meta_count e.Session.core in
  e.erasing <- e.erasing + 1;
  let meta =
    Session.erased_position e erased (fun () -> typed_meta e ctx token type_)
  in
  e.erasing <- e.erasing - 1;
  Term.mark_irrelevant_goal e.core id;
  Term.App (Term.Def Term.erased, meta)
