include Datatype_headers
include Datatype_faces

(* Upstream checks that each argument of a constructor fits in the
   datatype's sort while it checks the constructor's type ([fitsIn]), so
   that check may solve the level of an argument's type before unsolved
   metavariables are reported. The combined sort of a dependent type can
   hide such a level behind a postponed equation, so compare the sort of
   each argument in its own context. Only a sort that does not yet fit
   and still has a metavariable needs this. *)
let solve_constructor_levels e ~first (inner : Session.ctx) type_
    constructor_sort sort =
  let core = e.Session.core in
  let rec visit (ctx : Session.ctx) type_ =
    match Eval.force core type_ with
    | Term.VPi (binder, domain, closure) ->
        (match Kernel.infer_sort e ctx (Eval.quote core ctx.level domain) with
        | domain_sort ->
            Unify.solve_sort_leq
              ~open_sort:(Sizes.open_sort_level e ~first)
              core ctx.level domain_sort sort
        | exception (Kernel.Ill_typed _ | Kernel.Unsolved_metavariable) -> ());
        visit
          (Session.bind e ctx "" binder domain)
          (Eval.instantiate core closure (Term.VRigid (ctx.level, [])))
    | _ -> ()
  in
  if
    Session.sort_has_meta e inner.level constructor_sort
    && not (Unify.sort_leq core inner.level constructor_sort sort)
  then visit inner type_

(* A constructor can mention an alias whose body fixes its universe
   later in this block. Check every saved hole and the original universe
   inequality before leaving the block, even if other groups have closed. *)
let with_mutual_sorts e check =
  let outer = e.Session.mutual_sorts in
  e.mutual_sorts <- Some [];
  Fun.protect
    ~finally:(fun () -> e.mutual_sorts <- outer)
    (fun () ->
      check ();
      match e.mutual_sorts with
      | None | Some [] -> ()
      | Some pending ->
          let pending = List.rev pending in
          Metas.finish_declaration e (Term.meta_count e.core)
            ~also:(List.map (fun entry -> entry.Session.holes) pending);
          List.iter
            (fun (entry : Session.pending_constructor_sort) ->
              Term.tick e.core;
              if
                not
                  (Unify.sort_leq e.core entry.depth entry.actual entry.expected)
              then
                Session.fail e entry.origin
                  "this constructor does not fit in the universe of its \
                   datatype")
            pending)

let data (e : Session.state) ctx token name params signature constructors =
  let id, inner =
    match (signature, existing_datatype e name) with
    | Some signature, None ->
        let id = data_header e ctx token name params signature in
        (id, reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.headers ->
        (* A mutual block declared this header ahead of the declaration. *)
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, reopen_parameters e ctx id params token)
    | Some _, Some _ ->
        Session.fail e name ("duplicate definition of " ^ Session.text e name)
    | None, Some id ->
        untyped_parameters e params;
        (id, reopen_parameters ~separate:true e ctx id params token)
    | None, None ->
        Session.fail e name
          ("the datatype " ^ Session.text e name ^ " has no signature")
  in
  match constructors with
  | None ->
      (* A signature alone: the constructors must follow in this block. *)
      if not (Session.is_pending e id) then e.pending <- (id, name) :: e.pending
  | Some constructors ->
      e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
      let info = Option.get (Session.datatype_of e id) in
      if info.Term.record then
        Session.fail e name "a record cannot be defined as a datatype";
      let sort = data_sort e inner id in
      (* Indexed constructors without K keep the parameters' declared
         quantities. In all cases preserve the enclosing module. *)
      let parameters =
        if
          Options.erasure e.options
          && (info.indices = 0 || not (Options.without_k e.options))
        then Context.erase_from ctx.level inner
        else inner
      in
      let pending_sorts = ref [] in
      let check_constructor_sort ~defer origin constructor_sort =
        if not (Unify.sort_leq e.core inner.Context.level constructor_sort sort)
        then
          if
            defer
            && List.exists (fun (other, _, _) -> other = id) e.deferred
            && (Session.sort_has_meta e inner.level constructor_sort
               || Session.sort_has_meta e inner.level sort)
          then pending_sorts := (origin, constructor_sort) :: !pending_sorts
          else
            Session.fail e origin
              "this constructor does not fit in the universe of its datatype"
      in
      let ids = ref [] in
      let count = ref 0 in
      let names = ref [] in
      let spellings = ref (Session.Spellings.of_list []) in
      let origins = ref [] in
      let written = ref [] in
      let instance_names = instance_constructors constructors in
      let instances = ref [] in
      let outer_scope = e.scope in
      let cubical = Options.cubical e.options in
      List.iter
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Parse.Signature
              { names = constructor_names; type_; erasure; tactic; _ } ->
              Definitions.refuse_tactic e tactic;
              List.iter
                (fun constructor_name ->
                  let mark = Term.meta_count e.core in
                  let locals = Term.global_count e.core in
                  (* A higher inductive type: a constructor whose type
                     names an earlier constructor, or builds a path. *)
                  let higher_inductive () =
                    Session.unsupported e constructor_name
                      "higher inductive types (path constructors)"
                  in
                  let signature () =
                    let earlier token =
                      List.mem (Session.text e token) !names
                      && Lex.kind e.tokens token = Lex.Name
                    in
                    let rec mentions token =
                      token <= type_.last
                      && (earlier token || mentions (token + 1))
                    in
                    match
                      Generalization.signature ~sorts:true ~constructor:id
                        ~compile_time:
                          (Option.is_some erasure
                          || not (Options.without_k e.options))
                        e inner type_
                    with
                    | result -> result
                    | exception (Session.Error _ as error)
                      when Options.cubical e.options <> `None
                           && mentions type_.first ->
                        ignore error;
                        higher_inductive ()
                  in
                  let term, inferred_sort, generalized = signature () in
                  let constructor_sort () =
                    if generalized = 0 then inferred_sort
                    else
                      (* The added hidden arguments are constructor fields.
                         Include their domains in the universe check. *)
                      try Kernel.core_sort e inner term
                      with Kernel.Ill_typed reason ->
                        Session.fail e constructor_name
                          ("the constructor type is not well-formed after \
                            generalization: " ^ reason)
                  in
                  let cumulative = Options.cumulativity e.options in
                  let early_sort =
                    if cumulative then None else Some (constructor_sort ())
                  in
                  let value = Session.eval e inner term in
                  let rec peel level fields type_ =
                    match Eval.force e.core type_ with
                    | Term.VPi (_, _, closure) ->
                        peel (level + 1) (fields + 1)
                          (Eval.instantiate e.core closure
                             (Term.VRigid (level, [])))
                    | Term.VDef (target, spine) when target = id ->
                        let arguments = Session.arguments_of_spine e spine in
                        List.iteri
                          (fun slot argument ->
                            if slot < info.parameters then
                              let parameter =
                                Context.slot_value e.core inner slot
                              in
                              let fixes_parameter () =
                                if cumulative then
                                  try
                                    Unify.equate e.core level argument parameter;
                                    true
                                  with Term.Mismatch -> false
                                else
                                  Unify.try_equate e.core level argument
                                    parameter
                              in
                              if
                                not
                                  (Unify.convertible e.core level argument
                                     parameter
                                  || fixes_parameter ())
                              then
                                Session.fail e type_position
                                  "a constructor must target its datatype \
                                   applied to the declared parameters")
                          arguments;
                        fields
                    | other when Session.path_type e other <> None -> (
                        (* Examine the family at a fresh point, not just
                           at its endpoints. Only a constant application
                           of the declared type is a target here. *)
                        let _, family, left, right =
                          Option.get (Session.path_type e other)
                        in
                        let field_endpoint = function
                          | Term.VRigid (slot, []) ->
                              slot >= inner.level && slot < level
                          | _ -> false
                        in
                        if cubical = `None then higher_inductive ();
                        (* Positivity inspects the outer edges separately.
                           Keep the corners inside the family to saturated
                           points and rigid applications of fields. *)
                        let endpoint ~corner value =
                          let rec visit pending value =
                            Term.tick e.core;
                            match Eval.force e.core value with
                            | Term.VCon (constructor, fields) ->
                                let point =
                                  Session.constructor_of e constructor
                                in
                                point.Term.datatype = id
                                && List.compare_length_with fields point.fields
                                   = 0
                                && ((not corner)
                                   ||
                                   match fields with
                                   | [ child ] ->
                                       let child =
                                         Eval.force_operand e.core child
                                       in
                                       visit pending child
                                   | _ -> next (List.rev_append fields pending)
                                   )
                            | Term.VRigid (slot, [ Term.EProj _ ])
                              when corner && slot < inner.level ->
                                (* A projection of a datatype parameter is
                                   fixed before any path coordinate opens. *)
                                next pending
                            | Term.VRigid (slot, Term.EApp arg :: projections)
                              when Indices.field_access ~corner projections ->
                                let arg = Eval.force_operand e.core arg in
                                Indices.applied_field e ~corner
                                  ~first:inner.level ~limit:level slot arg
                                && next pending
                            | value ->
                                (field_endpoint value
                                || (not corner) && info.indices = 0
                                   && parameter_line e id ~first:inner.level
                                        ~limit:level ~moving:false value)
                                && next pending
                          and next = function
                            | [] -> true
                            | child :: rest ->
                                visit rest (Eval.force_operand e.core child)
                          in
                          visit [] value
                        in
                        let direct value =
                          match Eval.force e.core value with
                          | Term.VCon _ as point -> endpoint ~corner:false point
                          | value -> field_endpoint value
                        in
                        let rec open_path depth family left right =
                          let target =
                            Eval.apply e.core family (Term.VRigid (depth, []))
                          in
                          match Eval.force e.core target with
                          (* In erased cubical mode allow direct lines and
                             a square between two path fields with fixed
                             endpoints. Constructor quantities still apply. *)
                          | Term.VDef (data, _) as target
                            when cubical = `Erased && data = id
                                 && info.indices = 0 && direct left
                                 && direct right ->
                              (depth + 1, target)
                          | target when cubical = `Erased -> (
                              match Session.path_type e target with
                              | Some (_, edge, x, y)
                                when depth = level && info.indices = 0
                                     && field_endpoint left
                                     && field_endpoint right && field_endpoint x
                                     && field_endpoint y
                                     && not
                                          (Term.free_in 0
                                             (Eval.quote e.core (depth + 1)
                                                target)) ->
                                  open_path (depth + 1) edge x y
                              | _ -> higher_inductive ())
                          | Term.VPi
                              ( {
                                  Term.visibility = Term.Explicit;
                                  Term.irrelevant = false;
                                  Term.erased = false;
                                  _;
                                },
                                _,
                                body )
                            when depth = level
                                 && not
                                      (Term.free_in 0
                                         (Eval.quote e.core (depth + 1) target))
                            ->
                              let arg = Term.VRigid (depth + 1, []) in
                              let point fn =
                                match
                                  Eval.force e.core (Eval.apply e.core fn arg)
                                with
                                | Term.VCon _ as pt -> endpoint ~corner:false pt
                                | _ -> false
                              in
                              if not (point left && point right) then
                                higher_inductive ();
                              (depth + 2, Eval.instantiate e.core body arg)
                          | _ -> (
                              let nested = Session.path_type e target in
                              (* A relation parameter of the carrier can
                                 determine hidden vertices of an earlier
                                 line. Retry their equations before asking
                                 whether the square uses only rigid fields. *)
                              (match nested with
                              | Some (_, edge, _, _)
                                when depth = level && fields > 0
                                     && info.parameters > 0 && info.indices = 0
                                     && Term.postponed e.core <> [] -> (
                                  let carrier =
                                    Eval.apply e.core edge
                                      (Term.VRigid (depth + 1, []))
                                  in
                                  match Eval.force e.core carrier with
                                  | Term.VDef (data, _) when data = id ->
                                      ignore (peel (depth + 2) fields carrier);
                                      Metas.retry_equations e
                                  | _ -> ())
                              | _ -> ());
                              match nested with
                              | None ->
                                  if
                                    not
                                      (endpoint ~corner:false left
                                      && endpoint ~corner:false right)
                                  then higher_inductive ();
                                  (depth + 1, target)
                              | Some (_, edge, x, y)
                                when depth = level
                                     && constructor_square e id
                                          ~first:inner.level depth family left
                                          right x y
                                     && not
                                          (Term.free_in 0
                                             (Eval.quote e.core (depth + 1) edge))
                                ->
                                  ( depth + 2,
                                    Eval.apply e.core edge
                                      (Term.VRigid (depth + 1, [])) )
                              | Some (_, edge, x, y) -> (
                                  let cube =
                                    if
                                      depth = level && fields = 0
                                      && info.indices = 0
                                    then
                                      constructor_cube e id level left right
                                        edge x y
                                    else None
                                  in
                                  match cube with
                                  | Some target -> (depth + 3, target)
                                  | None ->
                                      if
                                        Term.free_in 0
                                          (Eval.quote e.core (depth + 1) target)
                                      then higher_inductive ();
                                      if
                                        field_endpoint left
                                        && field_endpoint right
                                        && field_endpoint x && field_endpoint y
                                        || level = 0
                                           && constant_face e id (depth + 1)
                                                target left
                                           && constant_face e id (depth + 1)
                                                target right
                                      then open_path (depth + 1) edge x y
                                      else if
                                        depth = level && endpoint ~corner:true x
                                        && endpoint ~corner:true y
                                      then
                                        ( depth + 2,
                                          Eval.apply e.core edge
                                            (Term.VRigid (depth + 1, [])) )
                                      else higher_inductive ()))
                        in
                        let level, target = open_path level family left right in
                        match Eval.force e.core target with
                        | Term.VDef (data, spine) when data = id ->
                            (* A field bound before the first interval stays
                               fixed, including under a parameter application.
                               Keep the whole application for index unification.
                               The parameter need not be injective. *)
                            (if info.indices > 0 then
                               let indices =
                                 Context.drop info.parameters
                                   (Session.arguments_of_spine e spine)
                               in
                               (* Projections do not introduce a coordinate.
                                  Each application must still use a bare
                                  field bound before the path. *)
                               let fixed = function
                                 | Term.VRigid (slot, (_ :: _ as spine))
                                   when slot < inner.level ->
                                     List.for_all
                                       (fun elim ->
                                         Term.tick e.core;
                                         match elim with
                                         | Term.EProj _ -> true
                                         | Term.EApp field ->
                                             let field =
                                               Eval.force_operand e.core field
                                             in
                                             field_endpoint
                                               (Eval.force e.core field))
                                       spine
                                 | value ->
                                     fixed_natural e ~first:inner.level
                                       ~limit:(inner.level + fields) value
                               in
                               if
                                 List.compare_length_with indices info.indices
                                 <> 0
                                 || not (List.for_all fixed indices)
                               then higher_inductive ());
                            Session.Ids.replace e.session.higher_inductive id
                              (if cubical = `Erased then `Erased else `Full);
                            peel level fields target
                        | _ -> higher_inductive ())
                    | other ->
                        Session.fail e type_position
                          ("a constructor must build " ^ Session.text e name
                         ^ ", not "
                          ^ Session.render_term e
                              (Context.generic_names level)
                              (Eval.quote e.core level other))
                  and type_position = type_.first in
                  (* The result fixes any omitted datatype parameters, which
                     may still occur in the type of an inferred field. *)
                  let fields = peel inner.level 0 value in
                  Option.iter
                    (fun constructor_sort ->
                      solve_constructor_levels e ~first:mark inner value
                        constructor_sort sort)
                    early_sort;
                  let waiting =
                    match (e.mutual_sorts, early_sort) with
                    | Some _, Some actual ->
                        e.pending <> [] && generalized = 0
                        && Term.meta_count e.core > mark
                        && Session.sort_has_meta e inner.level actual
                    | _ -> false
                  in
                  Metas.finish_declaration ~defer:waiting e mark;
                  (* A level in a generalized constructor can still look
                     dependent until the target fixes its parameters. *)
                  let constructor_sort =
                    match early_sort with
                    | Some sort -> sort
                    | None -> constructor_sort ()
                  in
                  (match e.mutual_sorts with
                  | Some pending when waiting ->
                      let entry =
                        {
                          Session.holes = (mark, Term.meta_count e.core);
                          origin = type_.first;
                          depth = inner.level;
                          actual = constructor_sort;
                          expected = sort;
                        }
                      in
                      e.mutual_sorts <- Some (entry :: pending)
                  | _ ->
                      check_constructor_sort ~defer:true type_.first
                        constructor_sort);
                  let spelling = Session.text e constructor_name in
                  if Session.Spellings.mem spelling !spellings then
                    Session.fail e constructor_name
                      ("duplicate constructor " ^ spelling);
                  Session.fresh e constructor_name spelling Session.Constructor;
                  origins := type_.first :: !origins;
                  let type_ = Session.quote e inner value in
                  let index_fields =
                    linear_index_fields e id info fields type_
                  in
                  let closed = Context.close_hidden parameters type_ in
                  let signature = Context.close_hidden parameters term in
                  written := (signature, locals) :: !written;
                  let constructor =
                    Term.add_global e.core
                      ~name:(Session.qualified e spelling)
                      ~type_:closed
                      ~type_value:(Eval.eval e.core [] closed)
                      (Term.Constructor
                         {
                           Term.datatype = id;
                           Term.ordinal = !count;
                           Term.parameters = inner.level;
                           Term.fields;
                           Term.index_fields;
                         })
                  in
                  if fields > 0 then
                    Session.Ids.replace e.session.constructor_signatures
                      constructor signature;
                  if e.root then
                    e.session.definitions <- e.session.definitions + 1;
                  ids := constructor :: !ids;
                  (if cubical <> `None then
                     (* Later path endpoints can name earlier points. Keep
                       overloads local until positivity has been checked. *)
                     let entry =
                       Scope.entry
                         (Session.plain_constructors [ constructor ])
                         (Session.pending_fixity e spelling)
                     in
                     e.scope <-
                       Scope.add e.scope spelling
                         (Session.add_overloads entry
                            (Scope.find e.scope spelling)));
                  if Option.is_some erasure || e.compile_time > 0 then
                    Session.Ids.replace e.session.erased constructor ();
                  if List.mem constructor_name instance_names then
                    instances := (constructor_name, constructor) :: !instances;
                  incr count;
                  names := spelling :: !names;
                  spellings := Session.Spellings.add spelling !spellings)
                constructor_names
          | _ ->
              Session.fail e declaration.token
                "only constructor signatures can appear in a datatype")
        (flatten_instances constructors);
      if cubical <> `None then e.scope <- outer_scope;
      let ids = List.rev !ids in
      let names = List.rev !names in
      info.constructors <- Array.of_list ids;
      Positivity.complete
        ~written:(Array.of_list (List.rev !written))
        e token
        (Array.of_list (List.rev !origins))
        id;
      info.defined <- true;
      (let own, others =
         List.partition (fun (other, _, _) -> other = id) e.deferred
       in
       e.deferred <- others;
       if own <> [] then (
         Metas.finish_declaration e (Term.meta_count e.core)
           ~also:(List.map (fun (_, first, last) -> (first, last)) own);
         if info.indices > 0 && Options.without_k e.options then
           let origin =
             match signature with Some x -> x.first | None -> name
           in
           index_sorts e inner origin (instantiate_parameters e inner id) sort);
       (* A constructor preceding the one that solved the level still has
          to fit. Retry only blocked comparisons, in declaration order. *)
       List.iter
         (fun (origin, sort) -> check_constructor_sort ~defer:false origin sort)
         (List.rev !pending_sorts));
      List.iter
        (fun (token, constructor) -> Instances.register e token constructor)
        (List.rev !instances);
      let space =
        List.fold_left2
          (fun space name constructor ->
            Scope.add space name
              (Scope.entry
                 (Session.plain_constructors [ constructor ])
                 (Session.pending_fixity e name)))
          (Scope.empty ()) names ids
        |> fun space ->
        Scope.identify space (Session.qualified e (Session.text e name))
      in
      List.iter2
        (fun name constructor ->
          Session.declare e name (Session.plain_constructors [ constructor ]))
        names ids;
      (* The constructor module inherits the enclosing section's
         parameters. Datatype parameters remain arguments of the
         constructors, outside the module telescope. *)
      let space =
        match e.sections with
        | (_, level) :: _ when level > 0 && level = ctx.level ->
            Session.declared_section e ctx ~prefix:level space
        | _ -> space
      in
      let space = Scope.name_module space (Session.text e name) in
      e.scope <- Scope.add_module e.scope [ Session.text e name ] space;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports [ Session.text e name ] space;
      Positivity.close e
