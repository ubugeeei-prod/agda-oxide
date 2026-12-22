(* Agda's [quoteTerm]: a checked term as a value of the reflected [Term]
   type, built from the constructors that Agda.Builtin.Reflection binds. As
   in Agda's [Quote], solved metavariables are instantiated, lambdas are
   eta-contracted, variables keep their de Bruijn indices, and a
   constructor's parameters and a projection's record parameters become
   [unknown] arguments. *)

include Quotation_kit
include Quotation_context

(* A reflected term is read in a context of [level] variables, with [env]
   their values and [types] their types where they are known. [expected] is
   the type of [term] where it is known; it gives the binders of lambdas. *)
let rec reflect e kit level env types term expected =
  Term.tick e.Session.core;
  let head, arguments = Term.spine_view [] term in
  match head with
  | Term.Meta m when not (Term.meta_solved e.core m) ->
      construct kit.meta
        [
          Term.Lit (Term.Metavariable m);
          list kit (spine e kit level env types None arguments);
        ]
  | Term.Var index ->
      construct kit.var
        [
          Term.Lit (Term.Nat (reflected_index e kit level env index));
          list kit
            (spine e kit level env types (List.nth types index) arguments);
        ]
  | Term.Def id
    when Option.fold ~none:false
           ~some:(fun table -> Session.Ids.mem table id)
           e.quoted_patterns ->
      let patterns = Session.Ids.find (Option.get e.quoted_patterns) id in
      pattern_lambda e kit id arguments patterns
  | Term.Def id when Session.Ids.mem e.session.fields id ->
      let record, _ = Session.Ids.find e.session.fields id in
      let parameters = (Term.datatype_info e.core record).Term.parameters in
      defined e kit level env types id parameters
        (free_parameters e kit record)
        arguments
  | Term.Def id ->
      (* Inside its module, a definition is applied to the module's
         parameters as variables of the context. *)
      let rec supplied index = function
        | Term.Var found :: rest
          when index < free_parameters e kit id && found = level - 1 - index ->
            supplied (index + 1) rest
        | _ -> index
      in
      let free = supplied 0 arguments in
      defined e kit level env types id free free arguments
  | Term.Con id ->
      let datatype = (Term.constructor_info e.core id).Term.datatype in
      let parameters = (Term.constructor_info e.core id).Term.parameters in
      let type_ = (Term.global e.core id).Term.type_value in
      let binders, type_ = skip e parameters type_ in
      let free = free_parameters e kit datatype in
      construct kit.con
        [
          Term.Lit (Term.Name (Term.Defined_name id));
          list kit
            (List.filteri
               (fun index _ -> index >= free)
               (List.map
                  (fun binder -> arg kit binder (Term.Con kit.unknown))
                  binders)
            @ spine e kit level env types (Some type_) arguments);
        ]
  | Term.Proj (value, _, projection) ->
      (* A projection of a value leaves out the record's parameters, which
         the reflection leaves out too. *)
      let record, _ = Session.Ids.find e.session.fields projection in
      let parameters = (Term.datatype_info e.core record).Term.parameters in
      let free = free_parameters e kit record in
      let signature = (Term.global e.core projection).Term.type_value in
      let binders, receiver = skip e parameters signature in
      let omitted =
        List.map
          (fun binder -> arg kit binder (Term.Con kit.unknown))
          (Context.drop free binders)
      in
      let residual =
        match arguments with
        | [] -> None
        | _ -> projected_type e level env types head
      in
      let applied =
        match residual with
        | None ->
            spine e kit level env types (Some receiver) (value :: arguments)
        | Some _ ->
            spine e kit level env types (Some receiver) [ value ]
            @ spine e kit level env types residual arguments
      in
      construct kit.def
        [
          Term.Lit (Term.Name (Term.Defined_name projection));
          list kit (omitted @ applied);
        ]
  | Term.Lam (binder, body) when arguments = [] ->
      let visibility, domain, codomain =
        match Option.map (Eval.force e.core) expected with
        | Some (Term.VPi (formal, domain, closure)) ->
            ( (if kit.instance_binders then formal.visibility
               else binder.visibility),
              Some domain,
              Some (Eval.instantiate e.core closure (Term.VRigid (level, [])))
            )
        | _ -> (binder.visibility, None, None)
      in
      construct kit.lam
        [
          Term.Con
            (match visibility with
            | Term.Explicit -> kit.visible
            | Term.Implicit -> kit.hidden
            | Term.Instance -> kit.instance);
          abstraction kit binder
            (reflect e kit (level + 1)
               ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
               (domain :: types) body codomain);
        ]
  | Term.Pi (binder, domain, codomain) when arguments = [] ->
      let domain_value = Eval.eval e.core env domain in
      construct kit.pi
        [
          arg kit binder (reflect e kit level env types domain None);
          abstraction kit binder
            (reflect e kit (level + 1)
               ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
               (Some domain_value :: types)
               codomain None);
        ]
  | Term.Sort sort when arguments = [] ->
      construct kit.sort [ reflect_sort e kit level env types sort ]
  | Term.Lit literal when arguments = [] ->
      let constructor =
        match literal with
        | Term.Nat _ | Term.Wide_nat _ -> kit.literal_nat
        | Term.Word _ -> kit.literal_word
        | Term.Float _ -> kit.literal_float
        | Term.Character _ -> kit.literal_char
        | Term.Text _ -> kit.literal_string
        | Term.Name _ -> kit.literal_name
        | Term.Metavariable _ -> kit.literal_meta
      in
      construct kit.lit [ construct constructor [ Term.Lit literal ] ]
  | _ ->
      (* A redex: Agda's internal syntax never has one, so its reduct is
         reflected. *)
      reflect e kit level env types
        (Eval.quote e.core level (Eval.eval e.core env term))
        expected

(* A closed pattern lambda with one argument. The source rows supply
   their order and telescope names, the checked tree supplies the
   selected constructors and bodies. Never expose the helper's name. *)
and pattern_lambda e kit id arguments patterns =
  let unsupported () =
    Session.unsupported e kit.token "quotation of this pattern lambda"
  in
  let need = need e kit.token in
  let global = Term.global e.Session.core id in
  let binder, domain, tree =
    match (global.type_, global.definition, arguments) with
    | ( Term.Pi (binder, domain, _),
        Term.Function { tree = Some (Term.Bind tree); _ },
        [] ) ->
        (binder, domain, tree)
    | _ -> unsupported ()
  in
  let telescope name binder type_ =
    let sigma = Term.datatype_info e.core (need "SIGMA") in
    let type_ = reflect e kit 0 [] [] type_ None in
    list kit
      [
        construct sigma.constructors.(0)
          [ Term.Lit (Term.text name); arg kit binder type_ ];
      ]
  in
  let zero = Term.Lit (Term.Nat 0) in
  let lhs pat = list kit [ arg kit binder pat ] in
  let clause = function
    | [ { Session.pattern = Session.P_absurd _; _ } ] when global.absurd_lambda
      ->
        construct (need "AGDACLAUSEABSURD")
          [
            telescope "()" binder domain;
            lhs (construct (need "AGDAPATABSURD") [ zero ]);
          ]
    | [ { Session.pattern = Session.P_con ([ constructor ], fields, _); _ } ] ->
        let info = Term.constructor_info e.core constructor in
        let datatype = Term.datatype_info e.core info.datatype in
        if datatype.parameters <> 0 || datatype.indices <> 0 then unsupported ();
        let body =
          match tree with
          | Term.Split { slot = 0; data; branches; _ } when data = info.datatype
            -> (
              match Iarray.get branches info.ordinal with
              | Some (count, Term.Body body) when count = info.fields -> body
              | Some (1, Term.Bound (Term.Var 0, Term.Body body))
                when info.fields = 1 ->
                  substitute e.core [ Term.Var 0 ] body
              | _ -> unsupported ())
          | _ -> unsupported ()
        in
        let tel, args, env, types =
          match (fields, (Term.global e.core constructor).type_) with
          | [], Term.Def _ -> (list kit [], list kit [], [], [])
          | ( [ { Session.pattern = Session.P_var (name, _); _ } ],
              Term.Pi (field, ty, Term.Def _) ) ->
              ( telescope name field ty,
                list kit
                  [ arg kit field (construct (need "AGDAPATVAR") [ zero ]) ],
                [ { Term.operand_raw = Term.VRigid (0, []) } ],
                [ Some (Eval.eval e.core [] ty) ] )
          | _ -> unsupported ()
        in
        let pattern =
          construct (need "AGDAPATCON")
            [ Term.Lit (Term.Name (Term.Defined_name constructor)); args ]
        in
        let body =
          eta_contract e
            (instantiate ~read_back:true e kit.token info.fields env body)
        in
        construct (need "AGDACLAUSECLAUSE")
          [ tel; lhs pattern; reflect e kit info.fields env types body None ]
    | _ -> unsupported ()
  in
  construct (need "AGDATERMEXTLAM")
    [ list kit (List.map clause patterns); list kit [] ]

(* A definition with its first [parameters] arguments left out as
   [unknown], and the first [free] of those dropped. *)
and defined e kit level env types id parameters free arguments =
  let type_ = (Term.global e.Session.core id).Term.type_value in
  construct kit.def
    [
      Term.Lit (Term.Name (Term.Defined_name id));
      list kit
        (List.filteri
           (fun index _ -> index >= free)
           (spine_of e kit level env types (Some type_) parameters arguments));
    ]

and spine e kit level env types type_ arguments =
  spine_of e kit level env types type_ 0 arguments

(* A written projection supplies its record parameters. Their syntax
   stays hidden, but their values determine the binders after the receiver. *)
and spine_of e kit level env types type_ omitted = function
  | [] -> []
  | argument :: rest ->
      let binder, domain, next =
        match Option.map (Eval.force e.Session.core) type_ with
        | Some (Term.VPi (binder, domain, closure)) ->
            let value = Eval.eval e.core env argument in
            (binder, Some domain, Some (Eval.instantiate e.core closure value))
        | _ -> (Term.explicit "_", None, None)
      in
      let reflected =
        if omitted > 0 then Term.Con kit.unknown
        else reflect e kit level env types argument domain
      in
      arg kit binder reflected
      :: spine_of e kit level env types next (omitted - 1) rest

(* A closed level is a number; any other is reflected as a term. Agda has no
   reflection of the strict and interval sorts. *)
and reflect_sort e kit level env types = function
  | Term.Universe term ->
      leveled e kit level env types kit.sort_lit kit.sort_set term
  | Term.Proposition term ->
      leveled e kit level env types kit.sort_prop_lit kit.sort_prop term
  | Term.Omega number -> construct kit.sort_inf [ Term.Lit (Term.Nat number) ]
  | _ -> Term.Con kit.sort_unknown

and leveled e kit level env types closed open_ term =
  match Eval.force e.Session.core (Eval.eval e.core env term) with
  | Term.VLevel (number, []) -> construct closed [ Term.Lit (Term.Nat number) ]
  | _ -> construct open_ [ reflect e kit level env types term None ]

(* The leading [count] binders of a constructor's type, its parameters, and
   the type of its fields below them. *)
and skip e count type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, _, closure) when count > 0 ->
      let binders, type_ =
        skip e (count - 1) (Eval.instantiate e.core closure left_out)
      in
      (binder :: binders, type_)
  | type_ -> ([], type_)

(* [quoteTerm term] for a [term] of type [type_] checked in [ctx]. *)
let quote_term ?withhold e ctx token term type_ =
  let kit = kit e token ~outer:ctx.Context.level in
  let quote source =
    reflect e kit ctx.level ctx.env
      (List.map Option.some ctx.types)
      (eta_contract e source) (Some type_)
  in
  let reflected =
    match withhold with
    | None -> quote (instantiate ~read_back:true e token ctx.level ctx.env term)
    | Some withhold -> (
        match macro_source e token ctx.level ctx.env term with
        | Some source -> quote source
        | None -> withhold ())
  in
  (reflected, Term.VDef (kit.term_type, []))

let reflect_tc_term ?(operand = false) ?(parameter = fun _ _ -> false) e ctx kit
    term type_ =
  let path_apply = Session.builtin e "PATHAPPLY" in
  let rec representable term =
    Term.tick e.Session.core;
    match term with
    | Term.Def id ->
        id <> Term.erased && Some id <> path_apply
        && not
             (String.starts_with ~prefix:"λ-"
                (Term.short_name (Term.global e.core id).Term.name))
    (* Agda 2.8.0 quotes a word literal with the constructor for naturals. *)
    | Term.Meta _ | Term.Lit (Term.Word _) -> false
    (* The ordinary reflector reduces redexes. TC needs the checked
       application structure before evaluation can erase it. *)
    | Term.Lam (_, body) -> representable body
    | Term.App _ -> (
        let head, arguments = Term.spine_view [] term in
        let visible =
          match head with
          | Term.Def id when operand && Session.Ids.mem e.session.fields id ->
              let record, _ = Session.Ids.find e.session.fields id in
              Context.drop (Term.datatype_info e.core record).Term.parameters
                arguments
          | _ -> arguments
        in
        match head with
        | Term.Meta m -> parameter m arguments
        | Term.Lam _ | Term.Pi _ | Term.Lit _ | Term.Sort _ -> false
        | _ -> representable head && List.for_all representable visible)
    | Term.Pi (_, head, argument) ->
        representable head && representable argument
    | Term.Proj (record, _, projection) ->
        Session.Ids.mem e.session.fields projection && representable record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        representable level
    | Term.Var _ | Term.Con _ | Term.Lit _ | Term.Sort _ -> true
  in
  if representable term then
    let expected =
      match term with Term.Lam _ -> Some (Lazy.force type_) | _ -> None
    in
    Some
      (reflect e
         { kit with outer = ctx.Context.level }
         ctx.level ctx.env
         (List.map Option.some ctx.types)
         term expected)
  else None

(* TC normalisation keeps lambdas. A definition with a plain clause
   can reduce even before all its arguments arrive. Read the remaining
   binders from its checked type, stopping at any unresolved match.
   Ordinary quotation and conversion keep the original application. *)
let reflect_normal_form e ctx kit value type_ =
  let core = e.Session.core in
  let rec normal level value =
    Term.enter core;
    let result =
      match Eval.force core value with
      | Term.VLam (binder, closure) ->
          let body = Eval.instantiate core closure (Term.VRigid (level, [])) in
          Term.Lam (binder, normal (level + 1) body)
      | Term.VDef (id, spine) -> (
          let global = Term.global core id in
          let expanded =
            match global.Term.definition with
            | Term.Function
                {
                  Term.tree = Some (Term.Bind _ as tree);
                  Term.builtin = None;
                  _;
                }
              when Term.rewrite_rules_for core id = [] ->
                supply level [] global.type_value tree (List.rev spine)
            | _ -> None
          in
          match expanded with
          | Some term -> term
          | None -> Eval.quote core level value)
      | _ -> Eval.quote core level value
    in
    core.Term.depth <- core.depth - 1;
    result
  and supply level env type_ tree args =
    Term.tick core;
    match (tree, args) with
    | Term.Bind next, Term.EApp x :: rest -> (
        match Eval.force core type_ with
        | Term.VPi (_, _, closure) ->
            supply level (x :: env)
              (Eval.instantiate core closure
                 (Eval.force_operand e.Session.core x))
              next rest
        | _ -> None)
    | Term.Bind _, [] -> expand level env type_ tree
    | _ -> None
  and expand level env type_ = function
    | Term.Bind next -> (
        Term.tick core;
        match Eval.force core type_ with
        | Term.VPi (binder, _, closure) ->
            Term.enter core;
            let x = Term.VRigid (level, []) in
            let body =
              expand (level + 1)
                ({ Term.operand_raw = x } :: env)
                (Eval.instantiate core closure x)
                next
            in
            core.depth <- core.depth - 1;
            Option.map (fun body -> Term.Lam (binder, body)) body
        | _ -> None)
    | Term.Body body -> Some (normal level (Eval.eval core env body))
    | _ -> None
  in
  reflect_tc_term e ctx kit (normal ctx.Context.level value) type_

(* In an otherwise opaque constructor, expose fields whose checked syntax
   survives. A later field can depend on an earlier one, so instantiate
   the constructor telescope with the actual parameters and field values.
   The reflected parameters themselves remain [unknown], as in [reflect]. *)
let reflect_fields e (ctx : Context.t) kit token ~withhold ~domain source type_
    =
  let core = e.Session.core in
  let exception Unavailable in
  let rec field source expected =
    Term.tick core;
    let depth = Term.depth core in
    Term.enter core;
    let result =
      match Term.spine_view [] source with
      | Term.Con id, fields -> (
          let info = Term.constructor_info core id in
          match Eval.force core expected with
          | Term.VDef (datatype, spine)
            when datatype = info.Term.datatype
                 && List.compare_length_with fields info.fields = 0
                 && List.for_all
                      (function Term.EApp _ -> true | Term.EProj _ -> false)
                      spine ->
              let free = free_parameters e kit datatype in
              let rec parameters index type_ values acc =
                if index = info.parameters then arguments type_ fields acc
                else
                  match (Eval.force core type_, values) with
                  | Term.VPi (binder, _, next), value :: values ->
                      Term.tick core;
                      let acc =
                        if index < free then acc
                        else arg kit binder (Term.Con kit.unknown) :: acc
                      in
                      parameters (index + 1)
                        (Eval.instantiate core next value)
                        values acc
                  | _ -> raise Unavailable
              in
              let args =
                parameters 0 (Term.global core id).Term.type_value
                  (Session.arguments_of_spine e spine)
                  []
              in
              construct kit.con
                [ Term.Lit (Term.Name (Term.Defined_name id)); list kit args ]
          | _ -> raise Unavailable)
      | _ -> (
          let result =
            try
              let term =
                instantiate ~read_back:false e token ctx.level ctx.env source
              in
              reflect_tc_term ~operand:true e ctx kit (eta_contract e term)
                (lazy expected)
            with
            | Session.Error diagnostic
            when String.starts_with ~prefix:"unsupported:"
                   diagnostic.Session.message
            ->
              None
          in
          match result with
          | Some term -> term
          | None -> withhold (Eval.eval core ctx.env source) expected)
    in
    Term.restore_depth core depth;
    result
  and arguments type_ fields acc =
    match fields with
    | [] -> List.rev acc
    | term :: rest -> (
        match Eval.force core type_ with
        | Term.VPi (binder, domain, next) when not binder.Term.irrelevant ->
            let body = field term domain in
            let value = Eval.eval core ctx.Context.env term in
            arguments
              (Eval.instantiate core next value)
              rest
              (arg kit binder body :: acc)
        | _ -> raise Unavailable)
  in
  let source =
    match Term.spine_view [] source with
    | Term.Meta m, _ when not domain -> (
        match List.assoc_opt m e.unquoted with
        | Some (hole, solution, level)
          when level = ctx.level
               && Term.equal_terms hole source
               && Unify.convertible core level
                    (Eval.eval core ctx.env source)
                    (Eval.eval core ctx.env solution) ->
            solution
        | _ -> source)
    | _ -> source
  in
  match Term.spine_view [] source with
  | Term.Con _, _ -> ( try Some (field source type_) with Unavailable -> None)
  | Term.Def id, args
    when id <> Term.erased
         && (domain
            ||
            match (Term.global core id).definition with
            | Term.Function _ | Term.Primitive _ -> true
            | _ -> false)
         && (not (Session.Ids.mem e.session.let_values id))
         && (not (Session.Ids.mem e.session.fields id))
         && (not
               (String.starts_with ~prefix:"λ-"
                  (Term.short_name (Term.global core id).Term.name)))
         && Some id <> Session.builtin e "PATHAPPLY" -> (
      (* Implicit arguments solved without syntax remain opaque. The
         checked domain still records the unreduced head and its spine. *)
      try
        let free = free_parameters e kit id in
        let rec supply i ty args =
          if i = free then arguments ty args []
          else
            match (Eval.force core ty, args) with
            | Term.VPi (_, _, body), (Term.Var v as arg) :: rest
              when (not domain) && v >= 0
                   && v = ctx.level - 1 - i
                   && variable_slot core ctx.level ctx.env v ->
                Term.tick core;
                supply (i + 1)
                  (Eval.instantiate core body (Eval.eval core ctx.env arg))
                  rest
            | _ -> raise Unavailable
        in
        let args = supply 0 (Term.global core id).Term.type_value args in
        Some
          (construct kit.def
             [ Term.Lit (Term.Name (Term.Defined_name id)); list kit args ])
      with Unavailable -> None)
  | _ -> None

let reflect_operand ?(domain = false) ~withhold e ctx kit token
    (operand : Term.closure) type_ =
  let core = e.Session.core in
  let exception Unavailable in
  let rec cell index env =
    Term.tick core;
    match env with
    | _ :: _ when index = 0 -> env
    | _ :: rest -> cell (index - 1) rest
    | [] -> raise Unavailable
  in
  let rec lexical_index index wanted = function
    | [] -> None
    | _ :: rest as env ->
        Term.tick core;
        if env == wanted then Some index
        else lexical_index (index + 1) wanted rest
  in
  (* A lifted let can carry the tactic hole among its unused captures.
     Substitute it before looking up lexical cells. [offset] counts
     target binders outside a substituted operand. *)
  let expand head arguments =
    match head with
    (* A helper's inferred argument can select a single caller cell.
       Follow only an exact projection before rebasing. Other cells
       in the spine need not have any captured syntax. *)
    | Term.Meta m when arguments <> [] && not (List.mem_assoc m e.unquoted) -> (
        let count = List.length arguments in
        let rec project n = function
          | Term.Lam (_, body) when n > 0 ->
              Term.tick core;
              project (n - 1) body
          | Term.Var i when n = 0 && i >= 0 && i < count -> (
              match List.nth arguments (count - 1 - i) with
              | Term.Var _ as variable -> Some variable
              | _ -> None)
          | _ -> None
        in
        match core.metas.(m).solution with
        | Some (Term.VLam (_, { env = []; body })) -> project (count - 1) body
        | _ -> None)
    | Term.Def id when Session.Ids.mem e.session.let_values id ->
        Some (let_body e token id arguments)
    | _ -> None
  in
  let rec rebase env offset term =
    map_variables ~expand core
      (fun bound index ->
        let binding = cell index env in
        match lexical_index 0 binding ctx.Context.env with
        | Some index -> Term.var (offset + bound + index)
        | None -> (
            match Eval.captured_binding core binding with
            | Some operand ->
                rebase operand.Term.env (offset + bound) operand.body
            | None -> raise Unavailable))
      term
  in
  let closed term = not (Term.free_in_prefix max_int term) in
  let originally_closed = closed operand.Term.body in
  let depth = Term.depth core in
  Fun.protect
    ~finally:(fun () -> Term.restore_depth core depth)
    (fun () ->
      try
        let body =
          if originally_closed then operand.body
          else rebase operand.env 0 operand.body
        in
        try
          let term =
            instantiate ~read_back:false e token ctx.level ctx.env body
          in
          if originally_closed && not (closed term) then None
          else
            reflect_tc_term ~operand:true e ctx kit (eta_contract e term) type_
        with
        | Session.Error diagnostic
        when String.starts_with ~prefix:"unsupported:"
               diagnostic.Session.message
        ->
          reflect_fields e ctx kit token ~withhold ~domain body
            (Lazy.force type_)
      with
      | Unavailable -> None
      | Session.Error diagnostic
        when String.starts_with ~prefix:"unsupported:"
               diagnostic.Session.message ->
          None)
