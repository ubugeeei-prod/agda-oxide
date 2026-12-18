include Head_operands.Plan

(* Check a term applied to arguments against the type the application is to
   have. While the rest of the function type does not depend on an argument,
   the argument is set aside; the result type is compared with the expected
   one first, and the arguments are checked after, so that they know what
   the result determines: [of λ ()] against [Reflects ⊥ false] learns from
   the result which type the absurd function is to have. An argument that
   the rest of the type depends on checks the pending arguments. Later
   independent arguments can still wait for an explicit function result.
   An overloaded constructor, section, or lambda with clauses can wait
   for the result through a typed metavariable.
   [check] checks one argument and [apply] applies a term to the arguments. *)
let check_application ~check ~apply (e : Session.state) (ctx : Context.t) token
    term type_ (arguments : Operators.argument list) expected =
  let module Order = Head_order in
  let module InstanceOrder = Head_instance_order in
  let module Operands = Head_operands in
  let module Elimination = Head_elimination in
  let checked operand =
    match operand with
    | Ready argument -> argument
    | Erased_instance (token, binder, domain, meta) ->
        ignore (Instances.resolve_binder ~meta e ctx token binder domain);
        Term.App (Term.Def Term.erased, meta)
    | Waiting (argument, domain, true, erased) ->
        e.erasing <- e.erasing + 1;
        let proof =
          Session.erased_position e erased (fun () ->
              check e ctx argument domain)
        in
        e.erasing <- e.erasing - 1;
        Term.App (Term.Def Term.erased, proof)
    | Waiting (argument, domain, false, erased) ->
        Session.erased_position e erased (fun () ->
            Operands.check_waiting check e ctx term arguments argument domain)
    | Constrained (argument, domain, placeholder) -> (
        let term = check e ctx argument domain in
        let token = Operators.tree_token e argument.arg_tree in
        Term.set_origin e.core token;
        match
          Unify.equate e.core ctx.level placeholder (Session.eval e ctx term)
        with
        | () -> term
        | exception Term.Mismatch ->
            Session.fail e token
              "constructor conflicts with the expected result")
  in
  let rec mark_delayed constrained (operands @ local) =
    match operands with
    | End -> ()
    | Prepared entry ->
        entry.delayed <-
          Operands.waits e ctx expected entry.operand
          || (constrained && Operands.singleton_lambda e ctx entry.operand);
        let constrained =
          match entry.operand with Constrained _ -> true | _ -> constrained
        in
        mark_delayed constrained entry.rest
  in
  let rec check_eager (operands @ local) =
    match operands with
    | End -> ()
    | Prepared entry ->
        if not entry.delayed then entry.checked <- This (checked entry.operand);
        check_eager entry.rest
  in
  let prepare operands = exclave_
    let prepared = prepare_operands operands End in
    mark_delayed false prepared;
    check_eager prepared;
    prepared
  in
  let rec finish term (operands @ local) =
    match operands with
    | End -> term
    | Prepared entry ->
        let argument =
          match entry.checked with
          | This term -> term
          | Null ->
              Operands.check_delayed check checked e ctx term entry.operand
        in
        finish (Term.App (term, argument)) entry.rest
  in
  (* In a right-associated chain [X ⟨ p ⟩ Y ⟨ q ⟩ rest], the next
     application supplies the intermediate type Y explicitly. Check that
     suffix before inferring Y from a dependent pair inside p. *)
  let chain =
    match (term, arguments) with
    | ( Term.Def id,
        [
          _;
          _;
          { Operators.arg_tree = Mixfix.Operator (name, _, [ _; _; _ ]); _ };
        ] ) ->
        String.equal (Term.short_name (Term.global e.core id).Term.name) name
    | _ -> false
  in
  (* A bare polymorphic step needs its hidden parameters inferred.
     A written application can already determine the intermediate
     universe from its own arguments. Leave it in source order. *)
  let implicit_step argument =
    match argument with
    | {
     Operators.arg_tree = Mixfix.Leaf ({ form = Parse.Ident; _ } as atom);
     arg_binders = [];
     arg_checker = None;
     _;
    } -> (
        match Operands.operand_entity e ctx atom with
        | Some (Session.Global { id; _ }) -> (
            match (Term.global e.core id).Term.type_ with
            | Term.Pi ({ Term.visibility = Term.Implicit; _ }, _, _) -> true
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  let rec build term = function
    (* In [map f g x], let x supply the two unresolved domains before
       a partial function specializes either domain from the goal. *)
    | (Waiting
         (_, Term.VDef (source, Term.EApp b :: Term.EApp a :: _), false, false)
       as last)
      :: (Waiting
            (_, Term.VPi ({ visibility = Term.Explicit; _ }, y, _), false, false)
          as second)
      :: (Waiting
            (_, Term.VPi ({ visibility = Term.Explicit; _ }, x, _), false, false)
          as first)
      :: earlier
      when (match Eval.force e.core expected with
           | Term.VDef (target, _) when target = source ->
               let supplied input field =
                 match Eval.force e.core input with
                 | Term.VFlex _ ->
                     Unify.convertible e.core ctx.level input
                       (Eval.force_operand e.Session.core field)
                 | _ -> false
               in
               supplied x a && supplied y b
           | _ -> false)
           && List.for_all (function Ready _ -> true | _ -> false) earlier ->
        let term = build term earlier in
        let arg = checked last in
        let left = checked first in
        let right = checked second in
        Term.App (Term.App (Term.App (term, left), right), arg)
    | [] -> term
    | (Waiting (_, _, false, false) as tail)
      :: (Waiting (argument, _, false, false) as step)
      :: earlier
      when chain
           && (earlier = []
              || implicit_step argument
                 && List.for_all
                      (function Ready _ -> true | _ -> false)
                      earlier) ->
        (* The implicit intermediate and final types may follow the
           explicit first type. Apply only already prepared arguments
           before checking the suffix, then retain the written order. *)
        let term = build term earlier in
        let suffix = checked tail in
        Term.App (Term.App (term, checked step), suffix)
    | [ operand ] ->
        (* Classification may force a type even without another operand. *)
        ignore (Operands.waits e ctx expected operand);
        Term.App (term, checked operand)
    | operands ->
        let prepared = prepare operands in
        finish term prepared [@nontail]
  in
  let in_order term operands type_ arguments =
    let term, type_ = apply e ctx token (build term operands) type_ arguments in
    Elimination.check_implicit e ctx token term type_ expected
  in
  (* Compare a flexible result between the ready and delayed operands. *)
  let result_between term operands type_ =
    Order.projection_target e ctx operands type_ expected;
    let prepared = prepare operands in
    let hole = Term.Def Term.erased in
    let applied = Elimination.check_implicit e ctx token hole type_ expected in
    (* The comparison can give a blocked family its head. Retry its earlier
       equations before checking the operand that needs the family. *)
    if Term.postponed e.core <> [] && Operands.has_delayed_clauses prepared then
      Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
    let rec hidden term arguments =
      if term == hole then arguments
      else
        match term with
        | Term.App (fn, argument) -> hidden fn (argument :: arguments)
        | _ -> raise (Term.Internal "implicit arguments")
    in
    List.fold_left
      (fun term argument -> Term.App (term, argument))
      (finish term prepared) (hidden applied [])
  in
  (* Whether the rest of the type depends on the argument. An occurrence
     among the arguments of a metavariable may be gone once it is solved, as
     the level of a datatype in the result is; then the value decides. *)
  let uses = Term.telescope_uses type_ arguments in
  let depends binder domain (closure : Term.closure) =
    let semantic () =
      Session.mentions e
        (Session.bind e ctx "" binder domain)
        ctx.level
        (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))
    in
    match Term.indexed_occurrence uses closure.body with
    | Term.Absent -> false
    | Term.Rigid_use -> true
    | Term.Under_meta -> semantic ()
    | Term.Unindexed ->
        Term.free_in 0 closure.body
        && (Term.free_rigidly 0 closure.body || semantic ())
  in
  let function_result =
    match expected with
    | Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, _) -> true
    | _ -> false
  in
  let map_before_proof = Order.map_before_proof e expected arguments in
  let first = Term.meta_count e.core in
  let rec plan term applied_family defer_functions type_
      (arguments : Operators.argument list) operands =
    match (Eval.force e.core type_, arguments) with
    | Term.VPi (binder, domain, closure), family :: proof :: rest
      when binder.visibility = Term.Explicit
           && (not (binder.irrelevant || binder.erased))
           && family.arg_visibility = Term.Explicit
           && proof.arg_visibility = Term.Explicit
           && family.arg_name = None && proof.arg_name = None
           && Order.equality_motive e ctx domain closure family proof ->
        let motive, x, y, q, result =
          Order.transport e ctx token domain closure family proof checked
        in
        plan term applied_family defer_functions result rest
          (Ready q :: Ready y :: Ready x :: Ready motive :: operands)
    | ( Term.VPi
          ( binder,
            domain,
            ({ Term.body = Term.Pi (next, input, _); _ } as closure) ),
        family :: proof :: rest )
      when Options.cubical e.options <> `None
           && binder.visibility = Term.Explicit
           && next.visibility = Term.Explicit
           && (not
                 (binder.erased || binder.irrelevant || next.erased
                || next.irrelevant))
           && family.arg_visibility = Term.Explicit
           && proof.arg_visibility = Term.Explicit
           && family.arg_name = None && proof.arg_name = None
           && Order.operand proof
           && (not (Order.has_lambda proof))
           && Order.path_map e ctx family
           && Operands.unknown_domain e ctx.level domain
           (* A macro can require the images of the map to infer its goal. *)
           && (not
                 (Operands.macro_operand e ctx proof
                 && Option.is_some (Session.path_type e expected)))
           && Order.independent_path e ctx binder domain closure input ->
        (* In [subst (λ p → ...) q], the path [q] can determine whether
           [p i] is interval application. Its domain is independent of
           the family. Check it first, but apply in source order. *)
        let input =
          Eval.eval e.core
            ({ Term.operand_raw = Term.VDef (Term.erased, []) } :: closure.env)
            input
        in
        let path = check e ctx proof input in
        (* Inferring the path through a square can leave equations waiting
           on its faces. Retry them before classifying the motive's binder. *)
        if
          Term.postponed e.core <> []
          && Operands.unknown_domain e ctx.level domain
        then Metas.finish_declaration ~defer:true e (Term.meta_count e.core);
        (* The path can fix the carrier of a constructor in the motive.
           Check its universe before introducing the motive's binder. *)
        if e.obligations <> [] && Order.returns_type e ctx.level domain then
          Metas.settle e;
        let motive = check e ctx family domain in
        let next =
          Eval.instantiate e.core closure (Session.eval e ctx motive)
        in
        let result = Session.instantiate_pi e next (Session.eval e ctx path) in
        plan term applied_family defer_functions result rest
          (Ready path :: Ready motive :: operands)
    | ( Term.VPi
          (binder, _, { Term.body = Term.App (Term.Var index, Term.Var 0); env }),
        [ argument ] )
      when index > 0
           && binder.visibility = Term.Explicit
           && (not (binder.irrelevant || binder.erased))
           && argument.arg_visibility = Term.Explicit
           && argument.arg_name = None && argument.arg_binders = []
           && argument.arg_checker = None
           && e.core.operand_capture = None
           && (not (Eval.rewriting_active e.core))
           && (match operands with
              | Waiting (_, Term.VPi _, false, false) :: _ -> true
              | _ -> false)
           && (e.core.call_inference = Term.Lossy
               && Operands.clausal_operand argument.arg_tree
               && Option.is_some (Session.path_type e expected)
              || Operands.proof_operand e ctx argument
                 && Operands.indexed_proof e expected) ->
        (* In [apply f (build λ where …)] or [apply sym (join p prove)],
           [B x] may cease to depend on [x] once [f] fixes [B]. Let the
           target fix its endpoints before checking the lambda or running
           the proof macro. Still check the entire application. *)
        let term = build term operands in
        (match
           Eval.force e.core (Eval.eval e.core env (Term.Var (index - 1)))
         with
        | Term.VLam (_, family)
          when Term.term_reads (ref 256) 0 family.body land 1 = 0 ->
            let result =
              Eval.instantiate e.core family (Term.VDef (Term.erased, []))
            in
            ignore (Unify.try_equate e.core ctx.level result expected)
        | _ -> ());
        in_order term [] type_ arguments
    | Term.VPi (binder, domain, closure), [ argument ]
      when binder.visibility = Term.Explicit
           && (not (binder.irrelevant || binder.erased))
           && argument.arg_visibility = Term.Explicit
           && argument.arg_name = None && argument.arg_binders = []
           && argument.arg_checker = None
           && Order.operand argument
           && Order.supplies_input e ctx operands domain ->
        check_final term applied_family defer_functions operands argument domain
          closure
    | Term.VPi (binder, domain, closure), argument :: rest
      when binder.visibility = argument.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && Order.operand argument
           && not (depends binder domain closure) ->
        plan term applied_family defer_functions
          (Eval.instantiate e.core closure (Term.VDef (Term.erased, [])))
          rest
          (Waiting (argument, domain, binder.irrelevant, binder.erased)
          :: operands)
    | ( Term.VPi (binder, domain, closure),
        ({
           Operators.arg_visibility = Term.Explicit;
           arg_name = None;
           arg_tree =
             ( Mixfix.Leaf { form = Parse.Ident; _ }
             | Mixfix.Apply (Mixfix.Leaf { form = Parse.Ident; _ }, _) ) as tree;
           arg_binders = [];
           arg_checker = None;
         } as argument)
        :: [] )
      when binder.visibility = Term.Explicit
           && (not binder.irrelevant)
           && ((not binder.erased)
               && Order.supplies_relation e ctx operands domain
              ||
              match tree with
              | Mixfix.Leaf { first; last; _ } when first = last ->
                  List.exists
                    (function
                      | Waiting _ as operand ->
                          Operands.waits e ctx expected operand
                      | _ -> false)
                    operands
                  && Context.lookup ctx (Session.text e first) >= 0
              | _ -> false) ->
        (* A named producer, including a partial application, can fix the
           relation before a consumer's hidden binders specialize it.
           Only a bare local can supply the unrelated waiting case. *)
        check_final term applied_family defer_functions operands argument domain
          closure
    | Term.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when (map_before_proof
           || Operands.maps_macro e ctx domain expected rest
           || Order.indexed_path_record e expected closure rest
           || Order.indexed_lambda e closure rest)
           && binder.visibility = Term.Explicit
           && (not (binder.erased || binder.irrelevant))
           && argument.arg_visibility = Term.Explicit
           && argument.arg_name = None
           && argument.arg_checker = None
           && Order.operand argument
           && not (Operands.clausal_operand argument.arg_tree) ->
        let argument = check e ctx argument domain in
        let result =
          Eval.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( Term.VPi (binder, domain, closure),
        ({
           Operators.arg_visibility = Term.Explicit;
           arg_name = None;
           arg_tree;
           arg_binders = [];
           arg_checker = None;
           _;
         } as argument)
        :: rest )
      when binder.visibility = Term.Explicit
           && (not binder.irrelevant)
           && (Operands.path_macro e ctx domain argument
              || Operands.returns_clauses e arg_tree
                 && Operands.unknown_domain e ctx.level domain
              || Operands.unknown_result e ~through_explicit:false ctx.level
                   domain
              || (not binder.erased)
                 && Order.congruence e expected closure rest
              || List.exists Order.has_lambda rest
                 && Operands.unknown_result e ~through_explicit:true ctx.level
                      domain) ->
        (* In [cong pad p], the result can choose the constructor of
           [pattern pad xs = false ∷ xs]. Keep the written operand in
           this application until then, before synthesizing its lambda. *)
        let synonym =
          match domain with Term.VPi _ -> not binder.erased | _ -> false
        in
        let overloaded =
          Order.overloaded e ctx ~bare:(rest = []) ~synonym arg_tree
        in
        let kind = Operands.operand_kind e ctx arg_tree in
        let defer_functions =
          defer_functions || Order.defer_maps e ctx overloaded kind rest
        in
        if
          Operands.path_macro e ctx domain argument
          || overloaded || defer_functions
          || (not binder.erased)
             && (rest <> [] || function_result)
             && Operands.needs_hidden_domain ~partial:(rest = []) e arg_tree
                  domain
        then (
          (* A function such as [zip _,_ (λ f g p → …)] can need its result
             family before checking the lambda. Keep the earlier operands in
             the dependent types with checked placeholders. *)
          let origin = Operators.tree_token e arg_tree in
          Term.set_origin e.core origin;
          let meta = Term.meta_count e.core in
          let placeholder =
            Session.eval e ctx (Metas.typed_meta e ctx origin domain)
          in
          let result = Eval.instantiate e.core closure placeholder in
          let operands =
            Constrained (argument, domain, placeholder) :: operands
          in
          match kind with
          | `Section ->
              Term.preserve_meta_scope e.core meta (stack_ fun () ->
                  plan term applied_family defer_functions result rest operands)
              [@nontail]
          | `Clauses | `Other ->
              plan term applied_family defer_functions result rest operands)
        else if (not binder.erased) && Order.congruence e expected closure rest
        then
          let arg = check e ctx argument domain in
          let result =
            Eval.instantiate e.core closure (Session.eval e ctx arg)
          in
          plan term applied_family defer_functions result rest
            (Ready arg :: operands)
        else in_order term operands type_ arguments
    | ( Term.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Term.Explicit; _ } :: _) )
      when binder.visibility = Term.Implicit && binder.irrelevant ->
        Term.set_origin e.core token;
        let evidence =
          Metas.irrelevant_meta e ctx token ~erased:binder.erased domain
        in
        plan term applied_family defer_functions
          (Eval.instantiate e.core closure (Session.eval e ctx evidence))
          arguments
          (Ready evidence :: operands)
    | ( Term.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Term.Explicit; _ } :: _) )
      when binder.visibility = Term.Implicit ->
        Term.set_origin e.core token;
        let meta = Metas.omitted_meta e ctx token binder closure domain in
        plan term applied_family defer_functions
          (Eval.instantiate e.core closure (Session.eval e ctx meta))
          arguments (Ready meta :: operands)
    | ( Term.VPi (binder, domain, closure),
        ([] | { Operators.arg_visibility = Term.Explicit; _ } :: _) )
      when binder.visibility = Term.Instance
           && binder.irrelevant
           &&
           match arguments with
           | [] -> true
           | argument :: _ ->
               Order.has_clauses argument || Order.absurd_later arguments ->
        let evidence = Instances.irrelevant_evidence e ctx token in
        plan term applied_family defer_functions
          (Eval.instantiate e.core closure
             (Session.eval e ctx (Term.App (Term.Def Term.erased, evidence))))
          arguments
          (Erased_instance (token, binder, domain, evidence) :: operands)
    | Term.VPi ({ visibility = Term.Instance; _ }, _, _), [ first; last ]
      when InstanceOrder.applied_pattern e first last -> (
        let term, next =
          apply e ctx token (build term operands) type_ [ first ]
        in
        match InstanceOrder.independent e ctx term next with
        | Some (domain, result) ->
            plan term applied_family defer_functions result []
              [ Waiting (last, domain, false, false) ]
        | None -> in_order term [] next [ last ])
    | ( Term.VPi (binder, domain, closure),
        ({ Operators.arg_visibility = Term.Explicit; _ } as argument) :: rest )
      when binder.visibility = Term.Instance
           && (not binder.irrelevant)
           && InstanceOrder.continue e expected argument rest ->
        let term, next =
          Elimination.insert_instance e ctx
            (Operators.tree_token e argument.arg_tree)
            (build term operands) binder domain closure
        in
        plan term applied_family defer_functions next arguments []
    | ((Term.VPi _ | Term.VFlex _) as result), [] ->
        (* A metavariable can become a function with hidden arguments when
           its inputs are checked, as with [proj₁ p] for a pair of
           polymorphic functions. *)
        if applied_family then
          Order.constrain_function_domain e ctx token expected result;
        result_between term operands type_
    | result, [] when Option.is_some (Sizes.size_type e expected) ->
        (* A size is compared with a bounded size type by its value, once
           it is built. *)
        let term = build term operands in
        Sizes.subtype
          ~value:(lazy (Session.eval e ctx term))
          e ctx token result expected;
        term
    | Term.VBlocked (family, _, blocker), []
      when blocker >= 0 && Order.supplies_indices e ctx family blocker operands
      ->
        in_order term operands type_ []
    | Term.VBlocked (_, _, blocker), []
      when blocker >= 0
           && List.exists (function Waiting _ -> true | _ -> false) operands
           && List.for_all
                (function
                  | Waiting (_, domain, _, _) -> (
                      match Eval.force e.core domain with
                      | Term.VBlocked _ | Term.VFlex _ -> false
                      | _ -> true)
                  | Constrained _ -> false
                  | Ready _ | Erased_instance _ -> true)
                operands ->
        (* Agda compares a target early only when it is rigid. A call
           blocked on a metavariable, such as [Sem ?t] in [ev k], can
           unfold to a hidden function type once the operands solve the
           metavariable. Check them first, then insert hidden arguments.
           Agda would postpone an operand whose own type is blocked, such
           as a lambda against [CubeRelConst₀₁ ?n …]. Ag2O keeps comparing
           the result first for those, so that it can fix that type. *)
        in_order term operands type_ []
    | result, [] ->
        Metas.settle_path_instances e result expected;
        let inferred = Elimination.comparison_family e type_ result in
        Metas.prepare_path_endpoints e ~first token inferred expected;
        Order.check_result e ctx token term inferred expected;
        build term operands
    | Term.VPi (binder, domain, closure), argument :: (_ :: _ as rest)
      when binder.visibility = Term.Explicit
           && argument.arg_visibility = Term.Explicit
           && Option.is_none argument.arg_name
           && (not binder.irrelevant) && Order.operand argument
           && ((function_result || chain)
               && (Order.returns_type e ctx.level domain
                  || Order.index_before_family e function_result argument
                       closure)
              || Operands.before_macro e ctx domain rest) ->
        (* A type or family that occurs in the result must be checked first.
           The resulting type can then guide the remaining proofs. *)
        let term = build term operands in
        let argument =
          Session.erased_position e binder.erased (fun () ->
              check e ctx argument domain)
        in
        let result =
          Eval.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan (Term.App (term, argument)) true defer_functions result rest []
    | Term.VPi (binder, domain, closure), argument :: rest
      when binder.visibility = argument.arg_visibility
           && (match argument.arg_name with
              | None -> true
              | Some name -> String.equal name binder.name)
           && Order.operand argument
           && (Order.absurd_later rest
              || Order.equality_indices e expected binder argument rest) ->
        (* A dependent argument is checked in place, so a later proof or
           absurd function can still wait for the result. *)
        let argument = check e ctx argument domain in
        let result =
          Eval.instantiate e.core closure (Session.eval e ctx argument)
        in
        plan term applied_family defer_functions result rest
          (Ready argument :: operands)
    | ( Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, _),
        ({ Operators.arg_visibility = Term.Explicit; _ } as index)
        :: ({ Operators.arg_visibility = Term.Implicit; _ } as hidden)
        :: (next :: _ as rest) )
      when Operands.returns_clauses e next.arg_tree ->
        (* Consume the dependent index and written carrier before the
           result determines the source of the following map. *)
        let term, result =
          apply e ctx token (build term operands) type_ [ index; hidden ]
        in
        plan term applied_family defer_functions result rest []
    | ( Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, _),
        ({ Operators.arg_visibility = Term.Implicit; _ } as argument)
        :: (next :: _ as rest) )
    | ( Term.VPi
          ( { Term.visibility = Term.Explicit; _ },
            _,
            {
              Term.body = Term.Pi ({ Term.visibility = Term.Instance; _ }, _, _);
              _;
            } ),
        ({ Operators.arg_visibility = Term.Explicit; arg_name = None; _ } as
         argument)
        :: (next :: _ as rest) )
      when Order.has_clauses next
           || Operands.returns_clauses e next.arg_tree
           ||
           match (argument.arg_visibility, rest) with
           | ( Term.Implicit,
               [
                 {
                   Operators.arg_visibility = Term.Explicit;
                   arg_tree = Mixfix.Leaf atom;
                   arg_checker = None;
                   _;
                 };
               ] ) ->
               Operands.applied_lambda atom
           | _ -> false ->
        (* A written hidden argument can skip earlier binders by name.
           An explicit index can also determine a following instance.
           Consume it with the ordinary insertion rules, then let the
           result determine the type of the following clauses or the
           domain of a lambda in the final application. *)
        let term, result =
          apply e ctx token (build term operands) type_ [ argument ]
        in
        plan term applied_family defer_functions result rest []
    | Term.VFlex _, _ :: _ -> (
        match Order.supply_result e ctx type_ operands arguments checked with
        | Some (type_, arguments, supplied) ->
            plan term applied_family defer_functions type_ arguments supplied
        | None -> in_order term operands type_ arguments)
    | _ -> in_order term operands type_ arguments
  and check_final term applied_family defer_functions operands argument domain
      closure =
    let argument = check e ctx argument domain in
    let result =
      Eval.instantiate e.core closure (Session.eval e ctx argument)
    in
    plan term applied_family defer_functions result []
      (Ready argument :: operands)
  in
  plan term false false type_ arguments []
