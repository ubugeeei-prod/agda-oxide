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
  Core.tick e.Session.core;
  let head, arguments = Core.spine_view [] term in
  match head with
  | Core.Var index ->
      construct kit.var
        [
          Core.Lit (Core.Nat (agda_index e.Session.core level env index));
          list kit
            (spine e kit level env types (List.nth types index) arguments);
        ]
  | Core.Def id
    when Option.fold ~none:false
           ~some:(fun table -> Session.Ids.mem table id)
           e.quoted_patterns ->
      let patterns = Session.Ids.find (Option.get e.quoted_patterns) id in
      pattern_lambda e kit id arguments patterns
  | Core.Def id when Session.Ids.mem e.session.fields id ->
      let record, _ = Session.Ids.find e.session.fields id in
      let parameters = (Core.datatype_info e.core record).Core.parameters in
      defined e kit level env types id parameters
        (free_parameters e kit record)
        arguments
  | Core.Def id ->
      (* Inside its module, a definition is applied to the module's
         parameters as variables of the context. *)
      let rec supplied index = function
        | Core.Var found :: rest
          when index < free_parameters e kit id && found = level - 1 - index ->
            supplied (index + 1) rest
        | _ -> index
      in
      let free = supplied 0 arguments in
      defined e kit level env types id free free arguments
  | Core.Con id ->
      let datatype = (Core.constructor_info e.core id).Core.datatype in
      let parameters = (Core.constructor_info e.core id).Core.parameters in
      let type_ = (Core.global e.core id).Core.type_value in
      let binders, type_ = skip e parameters type_ in
      let free = free_parameters e kit datatype in
      construct kit.con
        [
          Core.Lit (Core.Name (Core.Defined_name id));
          list kit
            (List.filteri
               (fun index _ -> index >= free)
               (List.map
                  (fun binder -> arg kit binder (Core.Con kit.unknown))
                  binders)
            @ spine e kit level env types (Some type_) arguments);
        ]
  | Core.Proj (value, _, projection) ->
      (* A projection of a value leaves out the record's parameters, which
         the reflection leaves out too. *)
      let record, _ = Session.Ids.find e.session.fields projection in
      let parameters = (Core.datatype_info e.core record).Core.parameters in
      defined e kit level env types projection parameters
        (free_parameters e kit record)
        (List.init parameters (fun _ -> Core.Con kit.unknown)
        @ (value :: arguments))
  | Core.Lam (binder, body) when arguments = [] ->
      let domain, codomain =
        match Option.map (Core.force e.core) expected with
        | Some (Core.VPi (_, domain, closure)) ->
            ( Some domain,
              Some (Core.instantiate e.core closure (Core.VRigid (level, [])))
            )
        | _ -> (None, None)
      in
      construct kit.lam
        [
          Core.Con
            (match binder.Core.visibility with
            | Core.Explicit -> kit.visible
            | Core.Implicit -> kit.hidden
            | Core.Instance -> kit.instance);
          abstraction kit binder
            (reflect e kit (level + 1)
               ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
               (domain :: types) body codomain);
        ]
  | Core.Pi (binder, domain, codomain) when arguments = [] ->
      let domain_value = Core.eval e.core env domain in
      construct kit.pi
        [
          arg kit binder (reflect e kit level env types domain None);
          abstraction kit binder
            (reflect e kit (level + 1)
               ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
               (Some domain_value :: types)
               codomain None);
        ]
  | Core.Sort sort when arguments = [] ->
      construct kit.sort [ reflect_sort e kit level env types sort ]
  | Core.Lit literal when arguments = [] ->
      let constructor =
        match literal with
        | Core.Nat _ | Core.Wide_nat _ -> kit.literal_nat
        | Core.Word _ -> kit.literal_word
        | Core.Float _ -> kit.literal_float
        | Core.Character _ -> kit.literal_char
        | Core.Text _ -> kit.literal_string
        | Core.Name _ -> kit.literal_name
        | Core.Metavariable _ -> kit.literal_meta
      in
      construct kit.lit [ construct constructor [ Core.Lit literal ] ]
  | _ ->
      (* A redex: Agda's internal syntax never has one, so its reduct is
         reflected. *)
      reflect e kit level env types
        (Core.quote e.core level (Core.eval e.core env term))
        expected

(* A closed pattern lambda with one argument. The source rows supply
   their order and telescope names, the checked tree supplies the
   selected constructors and bodies. Never expose the helper's name. *)
and pattern_lambda e kit id arguments patterns =
  let unsupported () =
    Session.unsupported e kit.token "quotation of this pattern lambda"
  in
  let need = need e kit.token in
  let global = Core.global e.Session.core id in
  let binder, domain, tree =
    match (global.type_, global.definition, arguments) with
    | ( Core.Pi (binder, domain, _),
        Core.Function { tree = Some (Core.Bind tree); _ },
        [] ) ->
        (binder, domain, tree)
    | _ -> unsupported ()
  in
  let telescope name binder type_ =
    let sigma = Core.datatype_info e.core (need "SIGMA") in
    let type_ = reflect e kit 0 [] [] type_ None in
    list kit
      [
        construct sigma.constructors.(0)
          [ Core.Lit (Core.text name); arg kit binder type_ ];
      ]
  in
  let zero = Core.Lit (Core.Nat 0) in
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
        let info = Core.constructor_info e.core constructor in
        let datatype = Core.datatype_info e.core info.datatype in
        if datatype.parameters <> 0 || datatype.indices <> 0 then unsupported ();
        let body =
          match tree with
          | Core.Split { slot = 0; data; branches; _ } when data = info.datatype
            -> (
              match Iarray.get branches info.ordinal with
              | Some (count, Core.Body body) when count = info.fields -> body
              | Some (1, Core.Bound (Core.Var 0, Core.Body body))
                when info.fields = 1 ->
                  substitute e.core [ Core.Var 0 ] body
              | _ -> unsupported ())
          | _ -> unsupported ()
        in
        let tel, args, env, types =
          match (fields, (Core.global e.core constructor).type_) with
          | [], Core.Def _ -> (list kit [], list kit [], [], [])
          | ( [ { Session.pattern = Session.P_var (name, _); _ } ],
              Core.Pi (field, ty, Core.Def _) ) ->
              ( telescope name field ty,
                list kit
                  [ arg kit field (construct (need "AGDAPATVAR") [ zero ]) ],
                [ { Core.operand_raw = Core.VRigid (0, []) } ],
                [ Some (Core.eval e.core [] ty) ] )
          | _ -> unsupported ()
        in
        let pattern =
          construct (need "AGDAPATCON")
            [ Core.Lit (Core.Name (Core.Defined_name constructor)); args ]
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
  let type_ = (Core.global e.Session.core id).Core.type_value in
  let arguments =
    List.mapi
      (fun index argument -> if index < parameters then None else Some argument)
      arguments
  in
  construct kit.def
    [
      Core.Lit (Core.Name (Core.Defined_name id));
      list kit
        (List.filteri
           (fun index _ -> index >= free)
           (spine_of e kit level env types (Some type_) arguments));
    ]

and spine e kit level env types type_ arguments =
  spine_of e kit level env types type_ (List.map Option.some arguments)

(* Each argument with the binder of the head's type that it fills. [None]
   is an argument that Agda leaves out. *)
and spine_of e kit level env types type_ = function
  | [] -> []
  | argument :: rest ->
      let binder, domain, next =
        match Option.map (Core.force e.Session.core) type_ with
        | Some (Core.VPi (binder, domain, closure)) ->
            let value =
              match argument with
              | Some argument -> Core.eval e.core env argument
              | None -> left_out
            in
            (binder, Some domain, Some (Core.instantiate e.core closure value))
        | _ -> (Core.explicit "_", None, None)
      in
      let reflected =
        match argument with
        | Some argument -> reflect e kit level env types argument domain
        | None -> Core.Con kit.unknown
      in
      arg kit binder reflected :: spine_of e kit level env types next rest

(* A closed level is a number; any other is reflected as a term. Agda has no
   reflection of the strict and interval sorts. *)
and reflect_sort e kit level env types = function
  | Core.Universe term ->
      leveled e kit level env types kit.sort_lit kit.sort_set term
  | Core.Proposition term ->
      leveled e kit level env types kit.sort_prop_lit kit.sort_prop term
  | Core.Omega number -> construct kit.sort_inf [ Core.Lit (Core.Nat number) ]
  | _ -> Core.Con kit.sort_unknown

and leveled e kit level env types closed open_ term =
  match Core.force e.Session.core (Core.eval e.core env term) with
  | Core.VLevel (number, []) -> construct closed [ Core.Lit (Core.Nat number) ]
  | _ -> construct open_ [ reflect e kit level env types term None ]

(* The leading [count] binders of a constructor's type, its parameters, and
   the type of its fields below them. *)
and skip e count type_ =
  match Core.force e.Session.core type_ with
  | Core.VPi (binder, _, closure) when count > 0 ->
      let binders, type_ =
        skip e (count - 1) (Core.instantiate e.core closure left_out)
      in
      (binder :: binders, type_)
  | type_ -> ([], type_)

(* [quoteTerm term] for a [term] of type [type_] checked in [ctx]. *)
let quote_term e ctx token term type_ =
  let kit = kit e token ~outer:ctx.Context.level in
  let term =
    eta_contract e (instantiate ~read_back:true e token ctx.level ctx.env term)
  in
  let reflected =
    reflect e kit ctx.level ctx.env
      (List.map Option.some ctx.types)
      term (Some type_)
  in
  (reflected, Core.VDef (kit.term_type, []))

let reflect_tc_term ?(operand = false) e ctx kit term type_ =
  let path_apply = Session.builtin e "PATHAPPLY" in
  let rec representable term =
    Core.tick e.Session.core;
    match term with
    | Core.Def id ->
        id <> Core.erased && Some id <> path_apply
        && not
             (String.starts_with ~prefix:"λ-"
                (Core.short_name (Core.global e.core id).Core.name))
    (* Agda 2.8.0 quotes a word literal with the constructor for naturals. *)
    | Core.Meta _ | Core.Lit (Core.Word _) -> false
    (* The ordinary reflector reduces redexes. TC needs the checked
       application structure before evaluation can erase it. *)
    | Core.Lam (_, body) -> representable body
    | Core.App _ -> (
        let head, arguments = Core.spine_view [] term in
        let visible =
          match head with
          | Core.Def id when operand && Session.Ids.mem e.session.fields id ->
              let record, _ = Session.Ids.find e.session.fields id in
              Context.drop (Core.datatype_info e.core record).Core.parameters
                arguments
          | _ -> arguments
        in
        match head with
        | Core.Lam _ | Core.Pi _ | Core.Lit _ | Core.Sort _ -> false
        | _ -> representable head && List.for_all representable visible)
    | Core.Pi (_, head, argument) ->
        representable head && representable argument
    | Core.Proj (record, _, projection) ->
        Session.Ids.mem e.session.fields projection && representable record
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        representable level
    | Core.Var _ | Core.Con _ | Core.Lit _ | Core.Sort _ -> true
  in
  if representable term then
    let expected =
      match term with Core.Lam _ -> Some (Lazy.force type_) | _ -> None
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
    Core.enter core;
    let result =
      match Core.force core value with
      | Core.VLam (binder, closure) ->
          let body = Core.instantiate core closure (Core.VRigid (level, [])) in
          Core.Lam (binder, normal (level + 1) body)
      | Core.VDef (id, spine) -> (
          let global = Core.global core id in
          let expanded =
            match global.Core.definition with
            | Core.Function
                {
                  Core.tree = Some (Core.Bind _ as tree);
                  Core.builtin = None;
                  _;
                }
              when Core.rewrite_rules_for core id = [] ->
                supply level [] global.type_value tree (List.rev spine)
            | _ -> None
          in
          match expanded with
          | Some term -> term
          | None -> Core.quote core level value)
      | _ -> Core.quote core level value
    in
    core.Core.depth <- core.depth - 1;
    result
  and supply level env type_ tree args =
    Core.tick core;
    match (tree, args) with
    | Core.Bind next, Core.EApp x :: rest -> (
        match Core.force core type_ with
        | Core.VPi (_, _, closure) ->
            supply level (x :: env)
              (Core.instantiate core closure
                 (Core.force_operand e.Session.core x))
              next rest
        | _ -> None)
    | Core.Bind _, [] -> expand level env type_ tree
    | _ -> None
  and expand level env type_ = function
    | Core.Bind next -> (
        Core.tick core;
        match Core.force core type_ with
        | Core.VPi (binder, _, closure) ->
            Core.enter core;
            let x = Core.VRigid (level, []) in
            let body =
              expand (level + 1)
                ({ Core.operand_raw = x } :: env)
                (Core.instantiate core closure x)
                next
            in
            core.depth <- core.depth - 1;
            Option.map (fun body -> Core.Lam (binder, body)) body
        | _ -> None)
    | Core.Body body -> Some (normal level (Core.eval core env body))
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
    Core.tick core;
    let depth = Core.depth core in
    Core.enter core;
    let result =
      match Core.spine_view [] source with
      | Core.Con id, fields -> (
          let info = Core.constructor_info core id in
          match Core.force core expected with
          | Core.VDef (datatype, spine)
            when datatype = info.Core.datatype
                 && List.compare_length_with fields info.fields = 0
                 && List.for_all
                      (function Core.EApp _ -> true | Core.EProj _ -> false)
                      spine ->
              let free = free_parameters e kit datatype in
              let rec parameters index type_ values acc =
                if index = info.parameters then arguments type_ fields acc
                else
                  match (Core.force core type_, values) with
                  | Core.VPi (binder, _, next), value :: values ->
                      Core.tick core;
                      let acc =
                        if index < free then acc
                        else arg kit binder (Core.Con kit.unknown) :: acc
                      in
                      parameters (index + 1)
                        (Core.instantiate core next value)
                        values acc
                  | _ -> raise Unavailable
              in
              let args =
                parameters 0 (Core.global core id).Core.type_value
                  (Session.arguments_of_spine e spine)
                  []
              in
              construct kit.con
                [ Core.Lit (Core.Name (Core.Defined_name id)); list kit args ]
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
          | None -> withhold (Core.eval core ctx.env source) expected)
    in
    Core.restore_depth core depth;
    result
  and arguments type_ fields acc =
    match fields with
    | [] -> List.rev acc
    | term :: rest -> (
        match Core.force core type_ with
        | Core.VPi (binder, domain, next) when not binder.Core.irrelevant ->
            let body = field term domain in
            let value = Core.eval core ctx.Context.env term in
            arguments
              (Core.instantiate core next value)
              rest
              (arg kit binder body :: acc)
        | _ -> raise Unavailable)
  in
  match Core.spine_view [] source with
  | Core.Con _, _ -> ( try Some (field source type_) with Unavailable -> None)
  | Core.Def id, args
    when domain && id <> Core.erased
         && free_parameters e kit id = 0
         && (not (Session.Ids.mem e.session.let_values id))
         && (not (Session.Ids.mem e.session.fields id))
         && (not
               (String.starts_with ~prefix:"λ-"
                  (Core.short_name (Core.global core id).Core.name)))
         && Some id <> Session.builtin e "PATHAPPLY" -> (
      (* Implicit arguments solved without syntax remain opaque. The
         checked domain still records the unreduced head and its spine. *)
      try
        let args = arguments (Core.global core id).Core.type_value args [] in
        Some
          (construct kit.def
             [ Core.Lit (Core.Name (Core.Defined_name id)); list kit args ])
      with Unavailable -> None)
  | _ -> None

let reflect_operand ?(domain = false) ~withhold e ctx kit token
    (operand : Core.closure) type_ =
  let core = e.Session.core in
  let exception Unavailable in
  let rec cell index env =
    Core.tick core;
    match env with
    | _ :: _ when index = 0 -> env
    | _ :: rest -> cell (index - 1) rest
    | [] -> raise Unavailable
  in
  let rec lexical_index index wanted = function
    | [] -> None
    | _ :: rest as env ->
        Core.tick core;
        if env == wanted then Some index
        else lexical_index (index + 1) wanted rest
  in
  (* A lifted let can carry the tactic hole among its unused captures.
     Substitute it before looking up lexical cells. [offset] counts
     target binders outside a substituted operand. *)
  let expand head arguments =
    match head with
    | Core.Def id when Session.Ids.mem e.session.let_values id ->
        Some (let_body e token id arguments)
    | _ -> None
  in
  let rec rebase env offset term =
    map_variables ~expand core
      (fun bound index ->
        let binding = cell index env in
        match lexical_index 0 binding ctx.Context.env with
        | Some index -> Core.var (offset + bound + index)
        | None -> (
            match Core.captured_binding core binding with
            | Some operand ->
                rebase operand.Core.env (offset + bound) operand.body
            | None -> raise Unavailable))
      term
  in
  let closed term = not (Core.free_in_prefix max_int term) in
  let originally_closed = closed operand.Core.body in
  let depth = Core.depth core in
  Fun.protect
    ~finally:(fun () -> Core.restore_depth core depth)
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

(* [Term → TC ⊤]: the type of [unquote]'s argument and of the metaprogram
   of a [@(tactic t)] attribute. *)
let tactic_type e token =
  let need name =
    match Session.builtin e name with
    | Some id -> id
    | None ->
        Session.fail e token
          ("a tactic needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")
  in
  let term_type = need "AGDATERM" and tc = need "AGDATCM" in
  let unit_type = need "UNIT" in
  Core.Pi
    ( Core.explicit "_",
      Core.Def term_type,
      Core.App
        (Core.App (Core.Def tc, Core.Def Core.level_zero), Core.Def unit_type)
    )
