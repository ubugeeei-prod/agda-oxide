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
let names_of (r : Values.run) what id =
  match (Declarations.generating r what).data with
  | Some (data, constructors) when data = id -> constructors
  | _ ->
      refuse r.e r.token
        (what ^ " for a name that unquoteDecl data does not declare")

(* A parameterized module would have to apply its parameters to every
   reflected use of the datatype. *)
let at_top_level (r : Values.run) =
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
let declare (r : Values.run) name_value parameters type_ =
  let e = r.e and token = r.token in
  let id = Values.declared_or_reserved r name_value in
  ignore (names_of r "declareData" id);
  let generation = Declarations.generating r "declareData" in
  let spelling = Declarations.spelling_of r id in
  if not (Hashtbl.mem generation.reserved id) then
    raise (Values.Failed ("Multiple definitions of " ^ spelling ^ "."));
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
let constructor_item (r : Values.run) item =
  let pair = Declarations.sigma_pair r in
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

(* [defineData D cs]: each constructor type is checked under the
   parameters of [D] and must fit in its sort. *)
let define (r : Values.run) name_value items =
  let e = r.e and token = r.token in
  let id = Values.declared_or_reserved r name_value in
  let names = names_of r "defineData" id in
  let generation = Declarations.generating r "defineData" in
  let spelling = Declarations.spelling_of r id in
  if Hashtbl.mem generation.reserved id then
    raise (Values.Failed ("Missing declaration for " ^ spelling));
  let info =
    match Session.datatype_of e id with
    | Some info when not info.Term.defined -> info
    | _ -> Session.fail e token ("Multiple definitions of " ^ spelling ^ ".")
  in
  generation.dirty <- true;
  let ctx = r.origin in
  let inner, _ =
    bind_parameters e ctx (info.parameters - ctx.Context.level)
      (Datatypes.instantiate_parameters e ctx id) ~missing:(fun () ->
        raise (Term.Internal "reflected datatype parameters"))
  in
  let sort = Datatypes.data_sort e inner id in
  let constructor ordinal item =
    let name, erased, type_ = constructor_item r item in
    let constructor = Values.declared_or_reserved r name in
    let constructor_spelling = Declarations.spelling_of r constructor in
    if not (List.mem constructor names) then
      refuse e token "a constructor that unquoteDecl data does not name";
    if not (Hashtbl.mem generation.reserved constructor) then
      raise
        (Values.Failed ("Multiple definitions of " ^ constructor_spelling ^ "."));
    let mark = Term.meta_count e.core and locals = Term.global_count e.core in
    let term, constructor_sort = Terms.type_of r inner type_ in
    Metas.finish_declaration e mark;
    let value = Session.eval e inner term in
    let fields = fields e inner token id spelling info.parameters value in
    if not (Unify.sort_leq e.core inner.Context.level constructor_sort sort)
    then
      Session.fail e token
        "this constructor does not fit in the universe of its datatype";
    let quoted = name_fields (Session.quote e inner value) in
    let closed = Context.close_hidden inner quoted in
    let global = Term.global e.core constructor in
    global.Term.type_ <- closed;
    global.type_value <- Eval.eval e.core [] closed;
    global.definition <-
      Term.Constructor
        {
          Term.datatype = id;
          Term.ordinal;
          Term.parameters = inner.Context.level;
          Term.fields;
          Term.index_fields =
            Datatypes.linear_index_fields e id info fields quoted;
        };
    if e.root then e.session.definitions <- e.session.definitions + 1;
    if erased || e.compile_time > 0 then
      Session.Ids.replace e.session.erased constructor ();
    Hashtbl.remove generation.reserved constructor;
    ( constructor,
      constructor_spelling,
      (Context.close_hidden inner term, locals) )
  in
  let defined = List.mapi constructor items in
  let ids = List.map (fun (id, _, _) -> id) defined in
  info.constructors <- Array.of_list ids;
  Positivity.complete
    ~written:(Array.of_list (List.map (fun (_, _, written) -> written) defined))
    e token
    (Array.make (List.length ids) token)
    id;
  info.defined <- true;
  let space =
    List.fold_left
      (fun space (constructor, name, _) ->
        Scope.add space name
          (Scope.entry
             (Session.plain_constructors [ constructor ])
             (Session.pending_fixity e name)))
      (Scope.empty ()) defined
    |> fun space -> Scope.identify space (Session.qualified e spelling)
  in
  let space = Scope.name_module space spelling in
  e.scope <- Scope.add_module e.scope [ spelling ] space;
  if not e.private_ then
    e.exports <- Scope.add_module e.exports [ spelling ] space;
  Positivity.close e
