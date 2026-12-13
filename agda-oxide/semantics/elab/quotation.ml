open Core
open Context
open Session

(* Agda's [quoteTerm]: a checked term as a value of the reflected [Term]
   type, built from the constructors that Agda.Builtin.Reflection binds. As
   in Agda's [Quote], solved metavariables are instantiated, lambdas are
   eta-contracted, variables keep their de Bruijn indices, and a
   constructor's parameters and a projection's record parameters become
   [unknown] arguments. *)

(* The constructors that a reflected term is made of. *)
type kit = {
  (* The size of the context in which the term is quoted. *)
  outer : int;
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

let kit e token ~outer =
  let need name =
    match builtin e name with
    | Some id -> id
    | None ->
        fail e token
          ("quoteTerm needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")
  in
  let list = need "LIST" in
  (* The LIST binding has checked the two constructors; the one without
     fields is the empty list. *)
  let constructors = Array.copy (Core.datatype_info e.core list).constructors in
  Array.stable_sort
    (fun left right ->
      Int.compare (Core.constructor_info e.core left).fields
        (Core.constructor_info e.core right).fields)
    constructors;
  let nil = constructors.(0) and cons = constructors.(1) in
  {
    outer;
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
  List.fold_left (fun head field -> App (head, field)) (Con constructor) fields

(* Solved metavariables are replaced by their solutions, applied to their
   arguments. An unsolved one has no reflection yet: Agda waits for it, and
   agx refuses the quotation. *)
(* Agda's context holds variables only. agx also gives a slot to a value
   that a clause defines, such as an argument that a constructor pattern
   takes apart; such a slot evaluates to its value. A slot is a variable
   when it evaluates to itself. *)
let variable_slot level env index =
  match List.nth env index with
  | VRigid (slot, []) -> slot = level - 1 - index
  | _ -> false

(* The de Bruijn index among variables only, as Agda counts it, of the
   variable at index [index]. *)
let agda_index level env index =
  let rec count found position = function
    | _ when position = index -> found
    | value :: rest ->
        let found =
          match value with
          | VRigid (slot, []) when slot = level - 1 - position -> found + 1
          | _ -> found
        in
        count found (position + 1) rest
    | [] -> raise (Internal "a variable outside its context")
  in
  count 0 0 env

(* The index of the variable that Agda numbers [index], if there is one. *)
let agx_index level env index =
  let rec find remaining position = function
    | [] -> None
    | value :: rest -> (
        match value with
        | VRigid (slot, []) when slot = level - 1 - position ->
            if remaining = 0 then Some position
            else find (remaining - 1) (position + 1) rest
        | _ -> find remaining (position + 1) rest)
  in
  find index 0 env

let rec mentions_number = function
  | Lit (Nat _ | Wide_nat _) -> true
  | Var _ | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> mentions_number body
  | Pi (_, domain, body) | App (domain, body) ->
      mentions_number domain || mentions_number body
  | Proj (record, _, _) -> mentions_number record
  | Sort (Universe level | Proposition level | Strict level) ->
      mentions_number level
  | Sort _ -> false

let map_level f = function
  | Universe level -> Universe (f level)
  | Proposition level -> Proposition (f level)
  | Strict level -> Strict (f level)
  | sort -> sort

(* Visit free variables underneath their local binders. Both substitution
   of a lifted let and replay of a TC operand must preserve its syntax. *)
let map_variables ?(lambda_annotations = false) ?(expand = fun _ _ -> None) core
    replace term =
  let rec go bound term =
    tick core;
    let depth = Core.depth core in
    Core.enter core;
    let same = go bound in
    let under = go (bound + 1) in
    let term =
      match term with
      | Var index when index >= bound -> replace bound (index - bound)
      | Lam (binder, body) ->
          (* A carrier copied from a signature retains its open levels.
            Reflected lambda syntax does not expose this metadata. *)
          let binder =
            if lambda_annotations then map_binder_terms same binder else binder
          in
          Lam (binder, under body)
      | Pi (binder, domain, body) ->
          Pi (map_binder_terms same binder, same domain, under body)
      | App _ | Def _ -> (
          let head, arguments = Core.spine_view [] term in
          match expand head arguments with
          | Some expanded -> same expanded
          | None ->
              let head = match head with Def _ -> head | _ -> same head in
              List.fold_left (fun fn arg -> App (fn, same arg)) head arguments)
      | Proj (record, field, projection) -> Proj (same record, field, projection)
      | Sort sort -> Sort (map_level same sort)
      | Var _ | Con _ | Meta _ | Lit _ -> term
    in
    Core.restore_depth core depth;
    term
  in
  go 0 term

(* The newest argument is variable zero. Arguments from the caller move
   under the binders of the body. The outer variables of a beta redex
   lose the slots of the binders that have just been consumed. *)
let substitute ?(lambda_annotations = false) core arguments body =
  match arguments with
  | [] -> body
  | _ ->
      let arguments = Array.of_list arguments in
      let count = Array.length arguments in
      map_variables ~lambda_annotations core
        (fun bound index ->
          if index >= count then var (bound + index - count)
          else if bound = 0 then arguments.(index)
          else
            map_variables ~lambda_annotations core
              (fun local index -> var (local + index + bound))
              arguments.(index))
        body

(* Only let definitions have substitution semantics. A user definition,
   including an INLINE one, remains observable by its own name. *)
let let_body e token id arguments =
  let rec beta body arguments =
    match (body, arguments) with
    | Lam (_, body), argument :: rest ->
        tick e.core;
        beta (substitute e.core [ argument ] body) rest
    | _ -> List.fold_left (fun fn argument -> App (fn, argument)) body arguments
  in
  let rec apply given tree arguments =
    tick e.core;
    match (tree, arguments) with
    | Bind rest, argument :: arguments ->
        apply (argument :: given) rest arguments
    | Body body, _ -> beta (substitute e.core given body) arguments
    | Bind _, [] ->
        unsupported e token "quotation of a partially applied let function"
    | _ -> unsupported e token "quotation of a let with pattern matching"
  in
  match (Core.global e.core id).definition with
  | Function { tree = Some tree; _ } -> apply [] tree arguments
  | _ -> unsupported e token "quotation of an unavailable let"

let rec instantiate ~read_back e token level env term =
  tick e.core;
  let head, arguments = Core.spine_view [] term in
  match head with
  | Def id when Ids.mem e.session.let_values id ->
      let depth = Core.depth e.core in
      Core.enter e.core;
      Fun.protect
        ~finally:(fun () -> Core.restore_depth e.core depth)
        (fun () ->
          instantiate ~read_back e token level env
            (let_body e token id arguments))
  | Var index when not (variable_slot level env index) ->
      (* Agda substitutes the pattern for the variable, as [con zero []] for
         [n@zero]; agx has only its value, in which [zero] is the literal
         [0]. *)
      unsupported e token "quoteTerm of a variable that a pattern defines"
  | Meta meta -> (
      let value = Core.force e.core (Core.eval e.core env term) in
      match (value, List.assoc_opt meta e.unquoted) with
      | VFlex _, _ ->
          unsupported e token "quoteTerm of a term with unsolved metavariables"
      | value, Some (hole, solution, size)
        when size = level && equal_terms hole term
             && Core.convertible e.core level value
                  (Core.eval e.core env solution) ->
          (* The term that unquote gave the hole, as Agda solves it. *)
          instantiate ~read_back e token level env solution
      | _, _ when not read_back ->
          unsupported e token "quoteTC of a solution without recorded syntax"
      | value, _ ->
          let solution = Core.quote e.core level value in
          (* agx's value of [suc zero] is the literal [1]: the form of a
             number cannot be read back. *)
          if mentions_number solution then
            unsupported e token
              "quoteTerm of a solved metavariable whose solution holds a \
               natural number";
          instantiate ~read_back e token level env solution)
  | Def id when (not read_back) && Ids.mem e.session.fields id ->
      (* [defined] leaves out the parameters of a projection. Their
         solutions have no observable syntax in this quotation. *)
      let record, _ = Ids.find e.session.fields id in
      let parameters = (Core.datatype_info e.core record).parameters in
      List.fold_left
        (fun head arg -> App (head, arg))
        head
        (List.mapi
           (fun index arg ->
             if index < parameters then arg
             else instantiate ~read_back e token level env arg)
           arguments)
  | _ when arguments <> [] ->
      List.fold_left
        (fun head argument ->
          App (head, instantiate ~read_back e token level env argument))
        (instantiate ~read_back e token level env head)
        arguments
  | Lam (binder, body) -> Lam (binder, under ~read_back e token level env body)
  | Pi (binder, domain, codomain) ->
      Pi
        ( map_binder_terms (instantiate ~read_back e token level env) binder,
          instantiate ~read_back e token level env domain,
          under ~read_back e token level env codomain )
  | Proj (record, field, projection) ->
      Proj (instantiate ~read_back e token level env record, field, projection)
  (* A sort is reflected from the value of its level. *)
  | _ -> term

and under ~read_back e token level env body =
  instantiate ~read_back e token (level + 1) (VRigid (level, []) :: env) body

(* Whether de Bruijn index [index] occurs in [term]. *)
let rec occurs index = function
  | Var found -> found = index
  | Lam (_, body) -> occurs (index + 1) body
  | Pi (binder, domain, codomain) ->
      binder_uses (occurs index) binder
      || occurs index domain
      || occurs (index + 1) codomain
  | App (head, argument) -> occurs index head || occurs index argument
  | Proj (record, _, _) -> occurs index record
  | Sort (Universe term | Proposition term | Strict term) -> occurs index term
  | Def _ | Con _ | Meta _ | Lit _ | Sort _ -> false

(* Remove unused variables at the front of a term's context. *)
let rec lower count depth = function
  | Var index when index >= depth + count -> var (index - count)
  | Lam (binder, body) -> Lam (binder, lower count (depth + 1) body)
  | Pi (binder, domain, codomain) ->
      Pi
        ( map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) codomain )
  | App (head, argument) ->
      App (lower count depth head, lower count depth argument)
  | Proj (record, field, projection) ->
      Proj (lower count depth record, field, projection)
  | Sort sort -> Sort (map_level (lower count depth) sort)
  | term -> term

(* Whether [term] applies a projection to its record, which Agda writes as
   a projection of the record and never contracts. *)
let projection e term =
  match Core.spine_view [] term with
  | Def id, arguments -> (
      match Ids.find_opt e.session.fields id with
      | Some (record, _) ->
          List.length arguments
          = (Core.datatype_info e.core record).parameters + 1
      | None -> false)
  | _ -> false

(* Agda's [etaContract] on lambdas, from the inside out: [λ x → f x] is [f]
   when [f] does not use [x]. *)
let rec eta_contract ?(paths = false) e term =
  let eta_contract = eta_contract ~paths in
  match term with
  | Lam (binder, body) -> (
      match eta_contract e body with
      | App (App (App (App (App (App (Def id, _), _), _), _), path), Var 0)
        when paths && Some id = builtin e "PATHAPPLY" && not (occurs 0 path) ->
          lower 1 0 path
      | App (head, Var 0) as body
        when (not (occurs 0 head)) && not (projection e body) ->
          lower 1 0 head
      | body -> Lam (binder, body))
  | Pi (binder, domain, codomain) ->
      Pi (binder, eta_contract e domain, eta_contract e codomain)
  | App (head, argument) -> App (eta_contract e head, eta_contract e argument)
  | Proj (record, field, projection) ->
      Proj (eta_contract e record, field, projection)
  | Sort sort -> Sort (map_level (eta_contract e) sort)
  | term -> term

(* A stand-in for a value that a reflected term leaves out, such as a
   constructor's parameter. Only binder information is read past it. *)
let left_out = VDef (Core.erased, [])

let rec list kit = function
  | [] -> Con kit.nil
  | item :: rest -> construct kit.cons [ item; list kit rest ]

let arg kit (binder : binder) term =
  let visibility =
    match binder.visibility with
    | Explicit -> kit.visible
    | Implicit -> kit.hidden
    | Instance -> kit.instance
  in
  let relevance = if binder.irrelevant then kit.irrelevant else kit.relevant in
  construct kit.arg
    [
      construct kit.arg_info
        [
          Con visibility;
          construct kit.modality
            [
              Con relevance;
              Con (if binder.erased then kit.quantity_zero else kit.quantity);
            ];
        ];
      term;
    ]

let abstraction kit (binder : binder) body =
  construct kit.abs [ Lit (Core.text binder.name); body ]

(* Agda's [getDefFreeVars]: how many leading arguments of [id] are the
   parameters of an enclosing module, which a reference from inside it takes
   from the context and which Agda leaves out of a reflected term. *)
let free_parameters e kit id =
  let name = (Core.global e.core id).name in
  let inside =
    match String.rindex_opt name '.' with
    | Some dot ->
        let module_ = String.sub name 0 dot in
        String.equal e.qualifier module_
        || String.starts_with ~prefix:(module_ ^ ".") e.qualifier
    | None -> false
  in
  if inside then
    min kit.outer
      (Option.value ~default:0 (Ids.find_opt e.session.module_parameters id))
  else 0

(* A reflected term is read in a context of [level] variables, with [env]
   their values and [types] their types where they are known. [expected] is
   the type of [term] where it is known; it gives the binders of lambdas. *)
let rec reflect e kit level env types term expected =
  tick e.core;
  let head, arguments = Core.spine_view [] term in
  match head with
  | Var index ->
      construct kit.var
        [
          Lit (Nat (agda_index level env index));
          list kit
            (spine e kit level env types (List.nth types index) arguments);
        ]
  | Def id when Ids.mem e.session.fields id ->
      let record, _ = Ids.find e.session.fields id in
      let parameters = (Core.datatype_info e.core record).parameters in
      defined e kit level env types id parameters
        (free_parameters e kit record)
        arguments
  | Def id ->
      (* Inside its module, a definition is applied to the module's
         parameters as variables of the context. *)
      let rec supplied index = function
        | Var found :: rest
          when index < free_parameters e kit id && found = level - 1 - index ->
            supplied (index + 1) rest
        | _ -> index
      in
      let free = supplied 0 arguments in
      defined e kit level env types id free free arguments
  | Con id ->
      let datatype = (Core.constructor_info e.core id).datatype in
      let parameters = (Core.constructor_info e.core id).parameters in
      let type_ = (Core.global e.core id).type_value in
      let binders, type_ = skip e parameters type_ in
      let free = free_parameters e kit datatype in
      construct kit.con
        [
          Lit (Name (Defined_name id));
          list kit
            (List.filteri
               (fun index _ -> index >= free)
               (List.map
                  (fun binder -> arg kit binder (Con kit.unknown))
                  binders)
            @ spine e kit level env types (Some type_) arguments);
        ]
  | Proj (value, _, projection) ->
      (* A projection of a value leaves out the record's parameters, which
         the reflection leaves out too. *)
      let record, _ = Ids.find e.session.fields projection in
      let parameters = (Core.datatype_info e.core record).parameters in
      defined e kit level env types projection parameters
        (free_parameters e kit record)
        (List.init parameters (fun _ -> Con kit.unknown) @ (value :: arguments))
  | Lam (binder, body) when arguments = [] ->
      let domain, codomain =
        match Option.map (Core.force e.core) expected with
        | Some (VPi (_, domain, closure)) ->
            ( Some domain,
              Some (Core.instantiate e.core closure (VRigid (level, []))) )
        | _ -> (None, None)
      in
      construct kit.lam
        [
          Con
            (match binder.visibility with
            | Explicit -> kit.visible
            | Implicit -> kit.hidden
            | Instance -> kit.instance);
          abstraction kit binder
            (reflect e kit (level + 1)
               (VRigid (level, []) :: env)
               (domain :: types) body codomain);
        ]
  | Pi (binder, domain, codomain) when arguments = [] ->
      let domain_value = Core.eval e.core env domain in
      construct kit.pi
        [
          arg kit binder (reflect e kit level env types domain None);
          abstraction kit binder
            (reflect e kit (level + 1)
               (VRigid (level, []) :: env)
               (Some domain_value :: types)
               codomain None);
        ]
  | Sort sort when arguments = [] ->
      construct kit.sort [ reflect_sort e kit level env types sort ]
  | Lit literal when arguments = [] ->
      let constructor =
        match literal with
        | Nat _ | Wide_nat _ -> kit.literal_nat
        | Word _ -> kit.literal_word
        | Float _ -> kit.literal_float
        | Character _ -> kit.literal_char
        | Text _ -> kit.literal_string
        | Name _ -> kit.literal_name
        | Metavariable _ -> kit.literal_meta
      in
      construct kit.lit [ construct constructor [ Lit literal ] ]
  | _ ->
      (* A redex: Agda's internal syntax never has one, so its reduct is
         reflected. *)
      reflect e kit level env types
        (Core.quote e.core level (Core.eval e.core env term))
        expected

(* A definition with its first [parameters] arguments left out as
   [unknown], and the first [free] of those dropped. *)
and defined e kit level env types id parameters free arguments =
  let type_ = (Core.global e.core id).type_value in
  let arguments =
    List.mapi
      (fun index argument -> if index < parameters then None else Some argument)
      arguments
  in
  construct kit.def
    [
      Lit (Name (Defined_name id));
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
        match Option.map (Core.force e.core) type_ with
        | Some (VPi (binder, domain, closure)) ->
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
        | None -> Con kit.unknown
      in
      arg kit binder reflected :: spine_of e kit level env types next rest

(* A closed level is a number; any other is reflected as a term. Agda has no
   reflection of the strict and interval sorts. *)
and reflect_sort e kit level env types = function
  | Universe term ->
      leveled e kit level env types kit.sort_lit kit.sort_set term
  | Proposition term ->
      leveled e kit level env types kit.sort_prop_lit kit.sort_prop term
  | Omega number -> construct kit.sort_inf [ Lit (Nat number) ]
  | _ -> Con kit.sort_unknown

and leveled e kit level env types closed open_ term =
  match Core.force e.core (Core.eval e.core env term) with
  | VLevel (number, []) -> construct closed [ Lit (Nat number) ]
  | _ -> construct open_ [ reflect e kit level env types term None ]

(* The leading [count] binders of a constructor's type, its parameters, and
   the type of its fields below them. *)
and skip e count type_ =
  match Core.force e.core type_ with
  | VPi (binder, _, closure) when count > 0 ->
      let binders, type_ =
        skip e (count - 1) (Core.instantiate e.core closure left_out)
      in
      (binder :: binders, type_)
  | type_ -> ([], type_)

(* [quoteTerm term] for a [term] of type [type_] checked in [ctx]. *)
let quote_term e ctx token term type_ =
  let kit = kit e token ~outer:ctx.level in
  let term =
    eta_contract e (instantiate ~read_back:true e token ctx.level ctx.env term)
  in
  let reflected =
    reflect e kit ctx.level ctx.env
      (List.map Option.some ctx.types)
      term (Some type_)
  in
  (reflected, VDef (kit.term_type, []))

let reflect_tc_term ?(operand = false) e ctx kit term type_ =
  let path_apply = builtin e "PATHAPPLY" in
  let rec representable term =
    tick e.core;
    match term with
    | Def id ->
        id <> Core.erased && Some id <> path_apply
        && not
             (String.starts_with ~prefix:"λ-"
                (Core.short_name (Core.global e.core id).name))
    (* Agda 2.8.0 quotes a word literal with the constructor for naturals. *)
    | Meta _ | Lit (Word _) -> false
    (* The ordinary reflector reduces redexes. TC needs the checked
       application structure before evaluation can erase it. *)
    | Lam (_, body) -> representable body
    | App _ -> (
        let head, arguments = Core.spine_view [] term in
        let visible =
          match head with
          | Def id when operand && Ids.mem e.session.fields id ->
              let record, _ = Ids.find e.session.fields id in
              drop (Core.datatype_info e.core record).parameters arguments
          | _ -> arguments
        in
        match head with
        | Lam _ | Pi _ | Lit _ | Sort _ -> false
        | _ -> representable head && List.for_all representable visible)
    | Pi (_, head, argument) -> representable head && representable argument
    | Proj (record, _, projection) ->
        Ids.mem e.session.fields projection && representable record
    | Sort (Universe level | Proposition level | Strict level) ->
        representable level
    | Var _ | Con _ | Lit _ | Sort _ -> true
  in
  if representable term then
    let expected =
      match term with Lam _ -> Some (Lazy.force type_) | _ -> None
    in
    Some
      (reflect e
         { kit with outer = ctx.level }
         ctx.level ctx.env
         (List.map Option.some ctx.types)
         term expected)
  else None

(* TC normalisation keeps lambdas. A definition with a plain clause
   can reduce even before all its arguments arrive. Read the remaining
   binders from its checked type, stopping at any unresolved match.
   Ordinary quotation and conversion keep the original application. *)
let reflect_normal_form e ctx kit value type_ =
  let core = e.core in
  let rec normal level value =
    Core.enter core;
    let result =
      match Core.force core value with
      | VLam (binder, closure) ->
          let body = Core.instantiate core closure (VRigid (level, [])) in
          Lam (binder, normal (level + 1) body)
      | VDef (id, spine) -> (
          let global = Core.global core id in
          let expanded =
            match global.definition with
            | Function { tree = Some (Bind _ as tree); builtin = None; _ }
              when Core.rewrite_rules_for core id = [] ->
                supply level [] global.type_value tree (List.rev spine)
            | _ -> None
          in
          match expanded with
          | Some term -> term
          | None -> Core.quote core level value)
      | _ -> Core.quote core level value
    in
    core.depth <- core.depth - 1;
    result
  and supply level env type_ tree args =
    Core.tick core;
    match (tree, args) with
    | Bind next, EApp x :: rest -> (
        match Core.force core type_ with
        | VPi (_, _, closure) ->
            supply level (x :: env) (Core.instantiate core closure x) next rest
        | _ -> None)
    | Bind _, [] -> expand level env type_ tree
    | _ -> None
  and expand level env type_ = function
    | Bind next -> (
        Core.tick core;
        match Core.force core type_ with
        | VPi (binder, _, closure) ->
            Core.enter core;
            let x = VRigid (level, []) in
            let body =
              expand (level + 1) (x :: env)
                (Core.instantiate core closure x)
                next
            in
            core.depth <- core.depth - 1;
            Option.map (fun body -> Lam (binder, body)) body
        | _ -> None)
    | Body body -> Some (normal level (Core.eval core env body))
    | _ -> None
  in
  reflect_tc_term e ctx kit (normal ctx.level value) type_

(* In an otherwise opaque constructor, expose fields whose checked syntax
   survives. A later field can depend on an earlier one, so instantiate
   the constructor telescope with the actual parameters and field values.
   The reflected parameters themselves remain [unknown], as in [reflect]. *)
let reflect_fields e ctx kit token ~withhold source type_ =
  let core = e.core in
  let exception Unavailable in
  let rec field source expected =
    tick core;
    let depth = Core.depth core in
    Core.enter core;
    let result =
      match Core.spine_view [] source with
      | Con id, fields -> (
          let info = Core.constructor_info core id in
          match Core.force core expected with
          | VDef (datatype, spine)
            when datatype = info.datatype
                 && List.compare_length_with fields info.fields = 0
                 && List.for_all
                      (function EApp _ -> true | EProj _ -> false)
                      spine ->
              let free = free_parameters e kit datatype in
              let rec parameters index type_ values acc =
                if index = info.parameters then arguments type_ fields acc
                else
                  match (Core.force core type_, values) with
                  | VPi (binder, _, next), value :: values ->
                      tick core;
                      let acc =
                        if index < free then acc
                        else arg kit binder (Con kit.unknown) :: acc
                      in
                      parameters (index + 1)
                        (Core.instantiate core next value)
                        values acc
                  | _ -> raise Unavailable
              and arguments type_ fields acc =
                match fields with
                | [] -> List.rev acc
                | term :: rest -> (
                    match Core.force core type_ with
                    | VPi (binder, domain, next) when not binder.irrelevant ->
                        let body = field term domain in
                        let value = Core.eval core ctx.env term in
                        arguments
                          (Core.instantiate core next value)
                          rest
                          (arg kit binder body :: acc)
                    | _ -> raise Unavailable)
              in
              let args =
                parameters 0 (Core.global core id).type_value
                  (arguments_of_spine spine) []
              in
              construct kit.con [ Lit (Name (Defined_name id)); list kit args ]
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
            | Error diagnostic
            when String.starts_with ~prefix:"unsupported:" diagnostic.message
            ->
              None
          in
          match result with
          | Some term -> term
          | None -> withhold (Core.eval core ctx.env source) expected)
    in
    Core.restore_depth core depth;
    result
  in
  match Core.spine_view [] source with
  | Con _, _ -> ( try Some (field source type_) with Unavailable -> None)
  | _ -> None

let reflect_operand ~withhold e ctx kit token (operand : closure) type_ =
  let core = e.core in
  let exception Unavailable in
  let rec cell index env =
    tick core;
    match env with
    | _ :: _ when index = 0 -> env
    | _ :: rest -> cell (index - 1) rest
    | [] -> raise Unavailable
  in
  let rec lexical_index index wanted = function
    | [] -> None
    | _ :: rest as env ->
        tick core;
        if env == wanted then Some index
        else lexical_index (index + 1) wanted rest
  in
  (* A lifted let can carry the tactic hole among its unused captures.
     Substitute it before looking up lexical cells. [offset] counts
     target binders outside a substituted operand. *)
  let expand head arguments =
    match head with
    | Def id when Ids.mem e.session.let_values id ->
        Some (let_body e token id arguments)
    | _ -> None
  in
  let rec rebase env offset term =
    map_variables ~expand core
      (fun bound index ->
        let binding = cell index env in
        match lexical_index 0 binding ctx.env with
        | Some index -> var (offset + bound + index)
        | None -> (
            match Core.captured_binding core binding with
            | Some operand -> rebase operand.env (offset + bound) operand.body
            | None -> raise Unavailable))
      term
  in
  let closed term = not (Core.free_in_prefix max_int term) in
  let originally_closed = closed operand.body in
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
        | Error diagnostic
        when String.starts_with ~prefix:"unsupported:" diagnostic.message
        ->
          reflect_fields e ctx kit token ~withhold body (Lazy.force type_)
      with
      | Unavailable -> None
      | Error diagnostic
        when String.starts_with ~prefix:"unsupported:" diagnostic.message ->
          None)

(* [Term → TC ⊤]: the type of [unquote]'s argument and of the metaprogram
   of a [@(tactic t)] attribute. *)
let tactic_type e token =
  let need name =
    match builtin e name with
    | Some id -> id
    | None ->
        fail e token
          ("a tactic needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")
  in
  let term_type = need "AGDATERM" and tc = need "AGDATCM" in
  let unit_type = need "UNIT" in
  Pi
    ( Core.explicit "_",
      Def term_type,
      App (App (Def tc, Def Core.level_zero), Def unit_type) )
