(* The constructors that a quoted term is made of, and how to apply them. *)

(* The order in which the variables of a context are shown: the slot of each
   rank, and the rank of each slot. *)
type context_order = { slots : int array; ranks : int array; prefix : int }

(* The constructors that a reflected term is made of. *)
type kit = {
  token : int;
  order : context_order option;
  (* The size of the context in which the term is quoted. *)
  outer : int;
  (* Solved instance operands can have anonymous lambda binders. *)
  instance_binders : bool;
  term_type : int;
  var : int;
  con : int;
  def : int;
  lam : int;
  pi : int;
  sort : int;
  lit : int;
  meta : int;
  unknown : int;
  arg : int;
  arg_info : int;
  visible : int;
  hidden : int;
  instance : int;
  modality : int;
  relevant : int;
  irrelevant : int;
  quantity : int;
  quantity_zero : int;
  abs : int;
  nil : int;
  cons : int;
  sort_set : int;
  sort_lit : int;
  sort_prop : int;
  sort_prop_lit : int;
  sort_inf : int;
  sort_unknown : int;
  literal_nat : int;
  literal_word : int;
  literal_float : int;
  literal_char : int;
  literal_string : int;
  literal_name : int;
  literal_meta : int;
}

(* A context of [level] variables in which a term is quoted: [env] holds
   their values and [types] their types where they are known. *)
type scope = {
  e : Session.state;
  kit : kit;
  level : int;
  env : Term.operand list;
  types : Term.value option list;
}

let fresh level = { Term.operand_raw = Term.VRigid (level, []) }

let scope e kit (ctx : Context.t) =
  {
    e;
    kit;
    level = ctx.level;
    env = ctx.env;
    types = List.map Option.some ctx.types;
  }

let closed_scope e kit = { e; kit; level = 0; env = []; types = [] }

(* [scope] below one more binder, whose domain is [type_]. *)
let under scope type_ =
  {
    scope with
    level = scope.level + 1;
    env = fresh scope.level :: scope.env;
    types = type_ :: scope.types;
  }

(* Whether a diagnostic says that agx does not support something, unlike a
   type error. *)
let refused (diagnostic : Session.diagnostic) =
  String.starts_with ~prefix:"unsupported:" diagnostic.message

let when_supported quote =
  try quote () with Session.Error diagnostic when refused diagnostic -> None

let need e token name =
  match Session.builtin e name with
  | Some id -> id
  | None ->
      Session.fail e token
        ("quoteTerm needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")

let kit e token ~outer =
  let need = need e token in
  let list = need "LIST" in
  (* The LIST binding has checked the two constructors; the one without
     fields is the empty list. *)
  let constructors =
    Array.copy (Term.datatype_info e.Session.core list).Term.constructors
  in
  Array.stable_sort
    (fun left right ->
      Int.compare (Term.constructor_info e.core left).Term.fields
        (Term.constructor_info e.core right).Term.fields)
    constructors;
  let nil = constructors.(0) and cons = constructors.(1) in
  {
    token;
    order = None;
    outer;
    instance_binders = false;
    term_type = need "AGDATERM";
    var = need "AGDATERMVAR";
    con = need "AGDATERMCON";
    def = need "AGDATERMDEF";
    lam = need "AGDATERMLAM";
    pi = need "AGDATERMPI";
    sort = need "AGDATERMSORT";
    lit = need "AGDATERMLIT";
    meta = need "AGDATERMMETA";
    unknown = need "AGDATERMUNSUPPORTED";
    arg = need "ARGARG";
    arg_info = need "ARGARGINFO";
    visible = need "VISIBLE";
    hidden = need "HIDDEN";
    instance = need "INSTANCE";
    modality = need "MODALITY-CONSTRUCTOR";
    relevant = need "RELEVANT";
    irrelevant = need "IRRELEVANT";
    quantity = need "QUANTITY-ω";
    quantity_zero = need "QUANTITY-0";
    abs = need "ABSABS";
    nil;
    cons;
    sort_set = need "AGDASORTSET";
    sort_lit = need "AGDASORTLIT";
    sort_prop = need "AGDASORTPROP";
    sort_prop_lit = need "AGDASORTPROPLIT";
    sort_inf = need "AGDASORTINF";
    sort_unknown = need "AGDASORTUNSUPPORTED";
    literal_nat = need "AGDALITNAT";
    literal_word = need "AGDALITWORD64";
    literal_float = need "AGDALITFLOAT";
    literal_char = need "AGDALITCHAR";
    literal_string = need "AGDALITSTRING";
    literal_name = need "AGDALITQNAME";
    literal_meta = need "AGDALITMETA";
  }

let construct constructor fields =
  List.fold_left
    (fun head field -> Term.App (head, field))
    (Term.Con constructor) fields

(* A stand-in for a value that a reflected term leaves out, such as a
   constructor's parameter. Only binder information is read past it. *)
let left_out = Term.VDef (Term.erased, [])

let rec list kit = function
  | [] -> Term.Con kit.nil
  | item :: rest -> construct kit.cons [ item; list kit rest ]

let visibility kit = function
  | Term.Explicit -> kit.visible
  | Term.Implicit -> kit.hidden
  | Term.Instance -> kit.instance

let arg kit (binder : Term.binder) term =
  let relevance = if binder.irrelevant then kit.irrelevant else kit.relevant in
  construct kit.arg
    [
      construct kit.arg_info
        [
          Term.Con (visibility kit binder.visibility);
          construct kit.modality
            [
              Term.Con relevance;
              Term.Con
                (if binder.erased then kit.quantity_zero else kit.quantity);
            ];
        ];
      term;
    ]

let abstraction kit (binder : Term.binder) body =
  construct kit.abs [ Term.Lit (Term.text binder.Term.name); body ]

(* Agda's [getDefFreeVars]: how many leading arguments of [id] are the
   parameters of an enclosing module, which a reference from inside it takes
   from the context and which Agda leaves out of a reflected term. *)
let free_parameters e kit id =
  (* Constructors and projections inherit the enclosing module of
     their datatype. Their own scopes may be overloaded or qualified.
     Record parameters written on the datatype remain in the type. *)
  let id =
    match (Term.global e.Session.core id).Term.definition with
    | Term.Constructor _ -> (Term.constructor_info e.core id).Term.datatype
    | _ -> (
        match Session.Ids.find_opt e.session.fields id with
        | Some (record, _) -> record
        | None -> id)
  in
  match Session.Ids.find_opt e.Session.session.module_parameters id with
  | None
    when Session.Ids.mem e.session.field_names id
         && Session.copied_from e.session id >= 0 -> (
      (* Opening a record module can install the applied field directly
         in scope. Only the visible copy supplies its local prefix. *)
      let name = (Term.global e.core id).Term.name in
      match Scope.find e.scope (Term.short_name name) with
      | Some { entity = Session.Global { id = found; prefix; _ }; _ }
        when found = id ->
          min kit.outer prefix
      | _ -> 0)
  | None -> 0
  | Some declared ->
      let name = (Term.global e.core id).Term.name in
      let inside =
        match String.rindex_opt name '.' with
        | Some dot -> (
            let module_ = String.sub name 0 dot in
            Session.within ~module_ e.qualifier
            &&
            (* A separately loaded Parent is not an enclosing section
               of Parent.Child. Open modules are recorded on exit. *)
            match Hashtbl.find_opt e.session.module_sections module_ with
            | Some ((section, _) :: _) -> List.mem_assoc section e.sections
            | _ -> true)
        | None -> false
      in
      if not inside then 0
      else
        (* Anonymous siblings share a qualifier. On leaving a section its
           exports retain only their enclosing parameters. A shadowing name
           must not change how many arguments we supply to this global. *)
        let prefix =
          match Scope.find e.scope (Term.short_name name) with
          | Some { entity = Session.Global { id = visible; prefix; _ }; _ }
            when visible = id ->
              min declared prefix
          | _ -> declared
        in
        min kit.outer prefix

(* Inside its module, a definition is applied to the module's parameters as
   variables of the context. This counts how many leading [arguments] of
   [id] are those variables, in a context of [level] variables. *)
let supplied_parameters e kit level id arguments =
  let free = free_parameters e kit id in
  let rec count index = function
    | Term.Var found :: rest when index < free && found = level - 1 - index ->
        count (index + 1) rest
    | _ -> index
  in
  count 0 arguments

(* Keep only the written spine of a section member. A prefix that
   captures a defined or refined slot cannot be omitted on readback. *)
let member_arguments e (ctx : Session.ctx) kit id args =
  let free = free_parameters e { kit with outer = ctx.level } id in
  let rec drop i env args =
    if i = free then Some args
    else (
      Term.tick e.Session.core;
      match (env, args) with
      | v :: env, Term.Var x :: rest when x = ctx.level - 1 - i -> (
          match Eval.force_operand e.core v with
          | Term.VRigid (slot, []) when slot = i -> drop (i + 1) env rest
          | _ -> None)
      | _ -> None)
  in
  if free = 0 then Some args
  else if kit.order <> None || Eval.rewriting_active e.core then None
  else drop 0 (List.rev ctx.env) args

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
  Term.Pi
    ( Term.explicit "_",
      Term.Def term_type,
      Term.App
        (Term.App (Term.Def tc, Term.Def Term.level_zero), Term.Def unit_type)
    )
