(* Agda's [declareData] and [defineData], the operations behind
   [unquoteDecl data D constructor c₁ … cₙ]. The datatype is declared and
   defined as a written one is: the declared type gives the parameters, each
   constructor type is checked under them, and positivity runs once the
   constructors are known. *)

module Values = Reflection_values
module Terms = Reflected_terms
module Declarations = Reflection_declarations

let refuse e token what = Session.unsupported e token what

(* The datatype and constructor names of the enclosing [unquoteDecl data]. *)
let names_of (r : Tc_run.t) what id =
  match (Declarations.generating r what).data with
  | Some (data, constructors) when data = id -> constructors
  | _ ->
      refuse r.e r.token
        (what ^ " for a name that unquoteDecl data does not declare")

(* A parameterized module would have to apply its parameters to every
   reflected use of the datatype. *)
let at_top_level (r : Tc_run.t) =
  if r.origin.Context.level > 0 then
    refuse r.e r.token "unquoteDecl data under module parameters"

(* The first [count] arguments of [type_], bound over [ctx]. *)
let rec bind_parameters e (ctx : Session.ctx) count type_ ~missing =
  if count = 0 then (ctx, type_)
  else
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let inner = Session.bind e ctx binder.Term.name binder domain in
        bind_parameters e inner (count - 1)
          (Eval.instantiate e.core closure
             (Term.VRigid (ctx.Context.level, [])))
          ~missing
    | _ -> missing ()

let render e level value =
  Session.render_term e
    (Context.generic_names level)
    (Eval.quote e.Session.core level value)

(* The indices after the parameters, and the sort they end in. *)
let indices_and_sort e (inner : Session.ctx) token type_ =
  let rec peel level count type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (_, _, closure) ->
        peel (level + 1) (count + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VSort (Term.VSize_universe | Term.VLevel_universe) ->
        Session.fail e token
          "SizeUniv and LevelUniv do not admit data declarations"
    | Term.VSort sort ->
        let sort_term = Eval.quote e.core level (Term.VSort sort) in
        for index = 0 to count - 1 do
          if Term.free_in index sort_term then
            Session.fail e token
              "the sort of a datatype cannot depend on its indices"
        done;
        (count, sort)
    | other -> Session.fail e token (render e level other ^ " is not a sort")
  in
  peel inner.Context.level 0 type_

(* [declareData D n A]: [A] is checked as a type in the declaration's
   context, and its first [n] arguments are the parameters. *)
let declare (r : Tc_run.t) name_value parameters type_ =
  let e = r.e and token = r.token in
  let id = Values.declared_or_reserved r name_value in
  ignore (names_of r "declareData" id);
  let generation = Declarations.generating r "declareData" in
  let spelling = Declarations.spelling_of r id in
  if not (Hashtbl.mem generation.reserved id) then
    raise (Tc_run.Failed ("Multiple definitions of " ^ spelling ^ "."));
  at_top_level r;
  let count = Values.natural r parameters in
  let ctx = r.origin in
  let mark = Term.meta_count e.Session.core in
  let term, _ = Terms.type_of r ctx type_ in
  Metas.finish_declaration e mark;
  let value = Session.eval e ctx term in
  let inner, after_parameters =
    bind_parameters e ctx count value ~missing:(fun () ->
        Session.fail e token
          (Printf.sprintf "Cannot shave %d parameters off type %s" count
             (Session.show e ctx value)))
  in
  let indices, sort = indices_and_sort e inner token after_parameters in
  if Options.without_k e.options then
    Datatypes.index_sorts e inner token after_parameters sort;
  let global = Term.global e.core id in
  let closed = Context.close ctx term in
  global.Term.type_ <- closed;
  global.type_value <- Eval.eval e.core [] closed;
  global.definition <-
    Term.Datatype
      {
        Term.parameters = inner.Context.level;
        Term.indices;
        Term.constructors = [||];
        Term.record = false;
        Term.eta = false;
        Term.projections = [||];
        Term.transport_parameters = [||];
        Term.irrelevant = [||];
        Term.positive = [||];
        Term.defined = false;
      };
  if e.root then e.session.definitions <- e.session.definitions + 1;
  Session.Ids.replace e.session.datatype_sections id e.sections;
  if e.compile_time > 0 then Session.Ids.replace e.session.erased id ();
  if e.sealing = Session.Sealing_abstract then Session.seal e id;
  generation.dirty <- true;
  Hashtbl.remove generation.reserved id

(* One item of [defineData]: a name, a quantity and a type. *)
let constructor_item (r : Tc_run.t) item =
  let pair = Values.sigma_pair r in
  let force = Eval.force_operand r.e.Session.core in
  match Values.view r item with
  | Term.VCon (first, [ name; rest ]) when first = pair -> (
      match Values.view r (force rest) with
      | Term.VCon (second, [ quantity; type_ ]) when second = pair ->
          let erased =
            match Values.view r (force quantity) with
            | Term.VCon (zero, []) when zero = r.kit.quantity_zero -> true
            | Term.VCon (omega, []) when omega = r.kit.quantity -> false
            | value -> Values.non_canonical r ~value "quantity"
          in
          (force name, erased, force type_)
      | value -> Values.non_canonical r ~value "constructor")
  | value -> Values.non_canonical r ~value "constructor"

(* The number of fields of a constructor of [id], whose type [value] must
   end in [id] applied to the parameters of [inner]. *)
let fields e (inner : Session.ctx) token id spelling parameters value =
  let rec peel level fields type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (_, _, closure) ->
        peel (level + 1) (fields + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VDef (target, spine) when target = id ->
        List.iteri
          (fun slot argument ->
            if
              slot < parameters
              && not
                   (Unify.convertible e.core level argument
                      (Context.slot_value e.core inner slot))
            then
              Session.fail e token
                "a constructor must target its datatype applied to the \
                 declared parameters")
          (Session.arguments_of_spine e spine);
        fields
    | other ->
        Session.fail e token
          ("a constructor must build " ^ spelling ^ ", not "
         ^ render e level other)
  in
  peel inner.Context.level 0 value

(* A reflected [abs ""] binds a field without a name. A written arrow names
   it [_], which coverage messages show. *)
let rec name_fields = function
  | Term.Pi (binder, domain, body) ->
      let binder =
        if binder.Term.name = "" then { binder with Term.name = "_" }
        else binder
      in
      Term.Pi (binder, domain, name_fields body)
  | term -> term

(* The datatype [id], which has to be declared by this run and not defined. *)
let declared_datatype (r : Tc_run.t) (generation : Tc_run.generation) id =
  let spelling = Declarations.spelling_of r id in
  if Hashtbl.mem generation.reserved id then
    raise (Tc_run.Failed ("Missing declaration for " ^ spelling));
  match Session.datatype_of r.e id with
  | Some info when not info.Term.defined -> info
  | _ -> Session.fail r.e r.token ("Multiple definitions of " ^ spelling ^ ".")

type constructor = {
  id : int;
  spelling : string;
  written : Term.term * int;
      (** its closed type as written, and the globals before it *)
}

(* Check the type of a constructor under the parameters [inner] of the
   datatype [data], whose sort is [sort], and define it. *)
let define_constructor (r : Tc_run.t) (generation : Tc_run.generation) inner
    ~data ~(info : Term.datatype) ~sort ~names ordinal item =
  let e = r.e and token = r.token in
  let name, erased, type_ = constructor_item r item in
  let id = Values.declared_or_reserved r name in
  let spelling = Declarations.spelling_of r id in
  if not (List.mem id names) then
    refuse e token "a constructor that unquoteDecl data does not name";
  if not (Hashtbl.mem generation.reserved id) then
    raise (Tc_run.Failed ("Multiple definitions of " ^ spelling ^ "."));
  let mark = Term.meta_count e.core and locals = Term.global_count e.core in
  let term, constructor_sort = Terms.type_of r inner type_ in
  Metas.finish_declaration e mark;
  let value = Session.eval e inner term in
  let fields =
    let datatype = Declarations.spelling_of r data in
    fields e inner token data datatype info.parameters value
  in
  if not (Unify.sort_leq e.core inner.Context.level constructor_sort sort) then
    Session.fail e token
      "this constructor does not fit in the universe of its datatype";
  let quoted = name_fields (Session.quote e inner value) in
  let closed = Context.close_hidden inner quoted in
  let global = Term.global e.core id in
  global.Term.type_ <- closed;
  global.type_value <- Eval.eval e.core [] closed;
  global.definition <-
    Term.Constructor
      {
        Term.datatype = data;
        Term.ordinal;
        Term.parameters = inner.Context.level;
        Term.fields;
        Term.index_fields =
          Datatypes.linear_index_fields e data info fields quoted;
      };
  if e.root then e.session.definitions <- e.session.definitions + 1;
  if erased || e.compile_time > 0 then
    Session.Ids.replace e.session.erased id ();
  Hashtbl.remove generation.reserved id;
  { id; spelling; written = (Context.close_hidden inner term, locals) }

(* The module of a datatype, which holds its constructors. *)
let add_module (e : Session.state) spelling constructors =
  let add scope { id; spelling; _ } =
    Scope.add scope spelling
      (Scope.entry
         (Session.plain_constructors [ id ])
         (Session.pending_fixity e spelling))
  in
  let scope = List.fold_left add (Scope.empty ()) constructors in
  let scope = Scope.identify scope (Session.qualified e spelling) in
  let scope = Scope.name_module scope spelling in
  e.scope <- Scope.add_module e.scope [ spelling ] scope;
  if not e.private_ then
    e.exports <- Scope.add_module e.exports [ spelling ] scope

(* [defineData D cs]: each constructor type is checked under the
   parameters of [D] and must fit in its sort. *)
let define (r : Tc_run.t) name_value items =
  let e = r.e and token = r.token in
  let id = Values.declared_or_reserved r name_value in
  let names = names_of r "defineData" id in
  let generation = Declarations.generating r "defineData" in
  let info = declared_datatype r generation id in
  generation.dirty <- true;
  let ctx = r.origin in
  let inner, _ =
    bind_parameters e ctx (info.parameters - ctx.Context.level)
      (Datatypes.instantiate_parameters e ctx id) ~missing:(fun () ->
        raise (Term.Internal "reflected datatype parameters"))
  in
  let sort = Datatypes.data_sort e inner id in
  let constructors =
    List.mapi
      (define_constructor r generation inner ~data:id ~info ~sort ~names)
      items
  in
  let ids = List.map (fun { id; _ } -> id) constructors in
  let written = List.map (fun { written; _ } -> written) constructors in
  info.constructors <- Array.of_list ids;
  Positivity.complete ~written:(Array.of_list written) e token
    (Array.make (List.length ids) token)
    id;
  info.defined <- true;
  add_module e (Declarations.spelling_of r id) constructors;
  Positivity.close e
