open Core
open Context
open Session
open Operators
open Metas
open Telescopes

let rec flatten_instances (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Block (Parse.Instance_block, inner) -> flatten_instances inner
      | _ -> [ declaration ])
    declarations

(* Without K, every index type must fit in the datatype's sort: matching on
   a small family indexed by a large type would otherwise decide equations
   between large values. A datatype in [Prop l] is compared as [Set l]. The
   sort cannot depend on the indices, so it is valid under all of them. *)
let index_sorts e inner token type_ sort =
  let sort =
    match sort with VProposition level -> VUniverse level | sort -> sort
  in
  let rec check ctx type_ =
    match Core.force e.core type_ with
    | VPi (binder, domain, closure) ->
        let index_sort =
          try Kernel.core_sort e ctx (quote e ctx domain)
          with Kernel.Ill_typed reason ->
            fail e token
              ("the sort of the index " ^ show e ctx domain ^ " is not known: "
             ^ reason)
        in
        (* Size indices are allowed (Agda's [checkIndexSorts]). *)
        if
          (match index_sort with VSize_universe -> false | _ -> true)
          && not (Core.sort_leq e.core ctx.level index_sort sort)
        then
          fail e token
            ("without K, the index " ^ show e ctx domain ^ " of sort "
            ^ show e ctx (VSort index_sort)
            ^ " does not fit in the datatype's sort " ^ show e ctx (VSort sort)
            );
        check
          (bind e ctx binder.name binder domain)
          (Core.instantiate e.core closure (VRigid (ctx.level, [])))
    | _ -> ()
  in
  check inner type_

(* The constructors declared in [instance] blocks, by their name tokens. *)
let instance_constructors (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Block (Parse.Instance_block, inner) ->
          List.concat_map
            (fun (declaration : Parse.declaration) ->
              match declaration.decl with
              | Parse.Signature { names; _ } -> names
              | _ -> [])
            (flatten_instances inner)
      | _ -> [])
    declarations

let data_header ?(is_record = false) e ctx token name params
    (signature : Parse.expr) =
  let mark = Core.meta_count e.core in
  let inner =
    if is_record then bind_parameters ~generalize:true ~signature e ctx params
    else bind_parameters ~generalize:true e ctx params
  in
  let written =
    List.fold_left
      (fun count (binding : Parse.binding) -> count + List.length binding.names)
      0 params
  in
  let term =
    if is_record then
      (* The telescope already includes variables from the sort. Check it
         at the same quantity as a datatype signature without generalizing
         it a second time. *)
      erased_position e true (fun () ->
          fst (Expression.check_type e inner signature))
    else
      (* Generalization after the parameter telescope introduces indices. *)
      let term, _, _ = Generalization.signature ~sorts:true e inner signature in
      term
  in
  (* Count the indices and find the sort the datatype lives in. *)
  let rec peel level count type_ =
    match Core.force e.core type_ with
    | VPi (_, _, closure) ->
        peel (level + 1) (count + 1)
          (Core.instantiate e.core closure (VRigid (level, [])))
    | VSort VSize_universe ->
        fail e signature.first
          ("The universe SizeUniv of " ^ text e name
         ^ " does not admit data or record declarations")
    | VSort sort -> (count, level, sort)
    | other ->
        fail e signature.first
          (render_term e (generic_names level) (Core.quote e.core level other)
          ^ " is not a sort")
  in
  let indices, level, sort = peel inner.level 0 (eval e inner term) in
  if sort = VLevel_universe then
    fail e signature.first "LevelUniv does not admit data or record definitions";
  if is_record && indices <> 0 then
    fail e signature.first "a record type cannot have indices";
  let sort_term = Core.quote e.core level (VSort sort) in
  for index = 0 to indices - 1 do
    if Core.free_in index sort_term then
      fail e signature.first
        "the sort of a datatype cannot depend on its indices"
  done;
  (* Constructors can determine an omitted parameter type or a shared
     annotation such as [(x y : _)]. Keep the original metavariable for
     the whole group and require its solution at the end of the datatype. *)
  let rec inferred (annotation : Parse.expr) =
    match annotation.form with
    | Parse.Underscore -> true
    | Parse.Paren inner -> inferred inner
    | _ -> false
  in
  let defer =
    is_record
    || List.exists
         (fun (binding : Parse.binding) ->
           Option.fold ~none:true ~some:inferred binding.type_)
         params
  in
  finish_declaration ~defer e mark;
  let limit = Core.meta_count e.core in
  (* A later constructor can fix the universe of an untyped parameter.
     Check its indices when the same header range is discharged in [data]. *)
  let deferred = defer && limit > mark in
  if Options.without_k e.options && not deferred then
    index_sorts e inner signature.first (eval e inner term) sort;
  let spelling = text e name in
  fresh e name spelling Definition;
  let closed = close inner term in
  let id =
    Core.add_global e.core ~name:(qualified e spelling) ~type_:closed
      ~type_value:(Core.eval e.core [] closed)
      (Datatype
         {
           parameters = inner.level;
           indices;
           constructors = [||];
           record = is_record;
           eta = false;
           projections = [||];
           transport_parameters = [||];
           irrelevant = [||];
           positive = [||];
           defined = false;
         })
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  Ids.replace e.session.datatype_sections id e.sections;
  if e.compile_time > 0 then Ids.replace e.session.erased id ();
  if deferred then e.deferred <- (id, mark, limit) :: e.deferred;
  (* An abstract datatype hides its constructors; an opaque block leaves it
     transparent. *)
  if e.sealing = Sealing_abstract then seal e id;
  Ids.replace e.session.generalized id (inner.level - ctx.level - written);
  declare e spelling (global_entity id ctx.level 0);
  ignore token;
  id

(* A definition that follows its signature names the parameters only: as in
   Agda's [bindParameters], it gives them no types and no modalities. *)
let untyped_parameters e (params : Parse.binding list) =
  List.iter
    (fun (binding : Parse.binding) ->
      match binding.names with
      | name :: _ when Option.is_some binding.type_ ->
          fail e name ("unexpected type signature for parameter " ^ text e name)
      | name :: _ when binding.irrelevant || Option.is_some binding.erasure ->
          fail e name
            ("unexpected modality annotation in parameter " ^ text e name)
      | _ -> ())
    params

let instantiate_parameters e (ctx : ctx) id =
  let type_ = ref (Core.global e.core id).type_value in
  for slot = 0 to ctx.level - 1 do
    type_ := instantiate_pi e !type_ (slot_value ctx slot)
  done;
  !type_

(* As in Agda's [bindParameters], the definition binds only the parameters
   its header names: a written name goes to the next parameter of its
   visibility, a hidden parameter that is not written is bound without a
   name, and every visible parameter must be written, by a name or [_]. *)
let reopen_parameters e ctx id (params : Parse.binding list) token =
  let info = Option.get (datatype_of e id) in
  let names =
    List.concat_map
      (fun (binding : Parse.binding) ->
        let visibility : visibility =
          match binding.visibility with
          | Parse.Explicit -> Explicit
          | Parse.Implicit -> Implicit
          | Parse.Instance -> Instance
        in
        let label =
          match binding.pattern with
          | Some { form = Parse.Named (label, _); _ } -> Some (text e label)
          | _ -> None
        in
        List.map
          (fun name -> (binder_spelling e name, visibility, label))
          binding.names)
      params
  in
  let type_ = ref (instantiate_parameters e ctx id) in
  let inner = ref ctx in
  let names = ref names in
  (* Parameters that came from generalizable variables keep those names; the
     names written here are for the parameters that were written there. *)
  let generalized =
    Option.value ~default:0 (Ids.find_opt e.session.generalized id)
  in
  let no_parameter label =
    fail e token ("[NoParameterOfName] No parameter of name " ^ label)
  in
  for position = ctx.level to info.parameters - 1 do
    match Core.force e.core !type_ with
    | VPi (binder, domain, closure) ->
        let name =
          if position - ctx.level < generalized then binder.name
          else
            match !names with
            | (name, visibility, label) :: rest
              when visibility = binder.visibility
                   &&
                   match label with
                   | None -> true
                   | Some label -> String.equal label binder.name ->
                names := rest;
                name
            | _ when binder.visibility <> Explicit -> "_"
            | (_, _, Some label) :: _ -> no_parameter label
            | _ ->
                fail e token
                  (Printf.sprintf
                     "[ExpectedBindingForParameter] Expected binding for \
                      parameter %s : %s"
                     binder.name (show e !inner domain))
        in
        let variable = VRigid (!inner.level, []) in
        inner := bind e !inner (if name = "_" then "" else name) binder domain;
        type_ := Core.instantiate e.core closure variable
    | _ -> raise (Internal "datatype parameter telescope")
  done;
  (match !names with
  | [] -> ()
  | (_, _, Some label) :: _ -> no_parameter label
  | _ -> fail e token "too many parameters in this definition");
  !inner

let data_sort e (inner : ctx) id =
  (* The datatype's sort, as a value over its parameters. *)
  let info = Option.get (datatype_of e id) in
  let type_ = ref (instantiate_parameters e inner id) in
  let level = ref inner.level in
  for _ = 1 to info.indices do
    type_ := instantiate_pi e !type_ (VRigid (!level, []));
    incr level
  done;
  let drop_indices sort =
    let term = Core.quote e.core !level sort in
    let rec dummies count env =
      if count = 0 then env else dummies (count - 1) (Core.zero_level :: env)
    in
    Core.eval e.core (dummies info.indices inner.env) term
  in
  match Core.force e.core !type_ with
  | VSort (VUniverse sort) -> VUniverse (drop_indices sort)
  | VSort (VProposition sort) -> VProposition (drop_indices sort)
  | VSort (VStrict sort) -> VStrict (drop_indices sort)
  | VSort ((VOmega _ | VProposition_omega _ | VStrict_omega _) as sort) -> sort
  | _ -> raise (Internal "datatype sort")

let existing_datatype e name =
  match Scope.find e.scope (text e name) with
  | Some { entity = Global { id; _ }; _ } -> (
      match datatype_of e id with
      | Some info when not info.defined -> Some id
      | _ -> None)
  | _ -> None

(* A linear pattern made of fields and ordinary constructors can be
   inverted by the datatype indices. The arguments that an indexed
   constructor's own indices fix, as [n] in [_∷_ {n} x xs], are determined
   by its other arguments and are skipped. Repeated fields, parameters
   and arbitrary applications require more than this first-order criterion. *)
let linear_index_fields e data (info : datatype) fields type_ =
  if info.indices = 0 then None
  else
    let seen = Array.make fields false in
    let rec target = function Pi (_, _, body) -> target body | term -> term in
    let rec application term args =
      match term with
      | App (fn, arg) -> application fn (arg :: args)
      | _ -> (term, args)
    in
    let rec linear term =
      Core.tick e.core;
      match application term [] with
      | Var index, [] when index < fields && not seen.(index) ->
          seen.(index) <- true;
          true
      | Lit (Nat _ | Wide_nat _), [] -> true
      | Con id, arguments -> (
          let constructor = constructor_of e id in
          let count = List.length arguments in
          let forced position =
            match constructor.index_fields with
            | Some fields when Array.length fields = count ->
                fields.(count - 1 - position)
            | _ -> false
          in
          match datatype_of e constructor.datatype with
          | Some { record = false; indices; _ } ->
              (indices = 0 || Option.is_some constructor.index_fields)
              && (not (Ids.mem e.session.higher_inductive constructor.datatype))
              && count = constructor.fields
              && List.for_all Fun.id
                   (List.mapi
                      (fun position argument ->
                        forced position || linear argument)
                      arguments)
          | _ -> false)
      | _ -> false
    in
    (* StripSizeSuc in Agda's index unifier can peel matching size
       successors. Only strip at an index root, never as a constructor
       argument. Reuse the linearity check across all indices. *)
    let index = function
      | App (Def _, _) as term when Sizes.active e -> (
          match Sizes.size_index e term with
          | Some field -> linear (Var field)
          | None -> false)
      | term -> linear term
    in
    let head, arguments = application (target type_) [] in
    let indices = drop info.parameters arguments in
    (* The four arguments of PathP are never datatype indices. *)
    if
      head = Def data
      && List.length indices = info.indices
      && List.for_all index indices
    then Some seen
    else None

(* Test a path defined by interval clauses (such as refl) or by
   lambdas at fresh interior coordinates until we reach a point. *)
let rec constant_face e data slot type_ value =
  Core.tick e.core;
  match path_type e type_ with
  | None -> (
      match Core.force e.core value with
      | VCon (id, []) ->
          let info = constructor_of e id in
          info.datatype = data && info.fields = 0
      | _ -> false)
  | Some (level, family, x, y) -> (
      let point = VRigid (slot, []) in
      match builtin e "PATHAPPLY" with
      | None -> false
      | Some apply ->
          let value =
            Core.apply_global e.core apply [ level; family; x; y; value; point ]
          in
          constant_face e data (slot + 1) (Core.apply e.core family point) value
      )

(* A successor prefix preserves the dependency of its tail. Require
   the tail itself to be a field bound before the first interval. *)
let rec fixed_natural e ~first ~limit value =
  Core.tick e.core;
  match Core.force e.core value with
  | VRigid (i, []) -> first <= i && i < limit
  | VCon (c, [ n ]) when c = e.core.nat_suc -> fixed_natural e ~first ~limit n
  | _ -> false

(* Positivity inspects the two outer boundaries. Inside the family
   only a point or an earlier line applied to rigid fields may occur.
   The signature checker has already compared the four corners. *)
let constructor_square e data ~first slot family left right x y =
  let earlier constructor args =
    let info = constructor_of e constructor in
    info.datatype = data && List.compare_length_with args info.fields = 0
  in
  let boundary name value =
    match Core.force e.core value with
    | VCon (id, args) -> (slot <> 0 || args = []) && earlier id args
    | _ when slot <> 0 -> false
    | _ -> (
        match builtin e name with
        | Some side ->
            constant_face e data slot
              (Core.apply e.core family (VDef (side, [])))
              value
        | None -> false)
  in
  let point value =
    match Core.force e.core value with
    | VCon (id, args) ->
        earlier id args && Indices.square_fields e ~first ~limit:slot args
    | _ -> false
  in
  (* A point may wrap a single earlier line, as in [up (unit xs i)].
     Its siblings and the opposite point remain fixed. Admit at most
     one further layer of saturated points with fixed arguments. *)
  let wrapped value =
    let fixed arg =
      Core.tick e.core;
      match Core.force e.core arg with
      | VRigid (i, ([] | [ EProj _ ])) when i < first -> true
      | arg -> fixed_natural e ~first ~limit:slot arg
    in
    let rec fields moving = function
      | [] -> Some moving
      | arg :: rest -> (
          Core.tick e.core;
          match Core.force e.core arg with
          | VCon (id, args) when earlier id args ->
              if List.for_all fixed args then fields moving rest else None
          | arg when fixed arg -> fields moving rest
          | arg
            when (not moving) && Indices.line_side e data ~first ~limit:slot arg
            ->
              fields true rest
          | _ -> None)
    in
    match Core.force e.core value with
    | VCon (id, args) when earlier id args -> fields false args
    | _ -> None
  in
  let x_line = Indices.line_side e data ~first ~limit:slot x
  and y_line = Indices.line_side e data ~first ~limit:slot y in
  (((slot = 0 || x_line || y_line) && (x_line || point x) && (y_line || point y))
  || slot > first
     &&
     match (wrapped x, wrapped y) with
     | Some true, Some false | Some false, Some true -> true
     | _ -> false)
  && boundary "IZERO" left && boundary "IONE" right

(* A cube without constructor fields may join two earlier squares.
   At a fresh coordinate, its middle edges are earlier constructors
   or earlier squares applied at that coordinate. Only fixed parameters
   may occur in the faces hidden inside the path family. *)
let constructor_cube e data slot left right edge x y =
  let fixed value =
    Core.tick e.core;
    match Core.force e.core value with
    | VRigid (i, ([] | [ EProj _ ])) -> i < slot
    | _ -> false
  in
  let earlier id args =
    let info = constructor_of e id in
    info.datatype = data
    && List.compare_length_with args info.fields = 0
    && List.for_all fixed args
  in
  let face value =
    match Core.force e.core value with
    | VCon (id, args) -> earlier id args
    | _ -> false
  in
  let side value =
    match Core.path_constructor e.core (Core.force e.core value) with
    | Some (id, VRigid (i, []) :: args, Line_faces _) ->
        i = slot && earlier id args
    | _ -> face value
  in
  if face left && face right && side x && side y then
    match path_type e (Core.apply e.core edge (VRigid (slot + 1, []))) with
    | Some (_, family, a, b) when face a && face b -> (
        let carrier = Core.apply e.core family (VRigid (slot + 2, [])) in
        match Core.force e.core carrier with
        | VDef (id, _) when id = data -> Some carrier
        | _ -> None)
    | _ -> None
  else None

let data e ctx token name params signature constructors =
  let id, inner =
    match (signature, existing_datatype e name) with
    | Some signature, None ->
        let id = data_header e ctx token name params signature in
        (id, reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.headers ->
        (* A mutual block declared this header ahead of the declaration. *)
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, reopen_parameters e ctx id params token)
    | Some _, Some _ -> fail e name ("duplicate definition of " ^ text e name)
    | None, Some id ->
        untyped_parameters e params;
        (id, reopen_parameters e ctx id params token)
    | None, None ->
        fail e name ("the datatype " ^ text e name ^ " has no signature")
  in
  match constructors with
  | None ->
      (* A signature alone: the constructors must follow in this block. *)
      if not (is_pending e id) then e.pending <- (id, name) :: e.pending
  | Some constructors ->
      e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
      let info = Option.get (datatype_of e id) in
      if info.record then fail e name "a record cannot be defined as a datatype";
      let sort = data_sort e inner id in
      let pending_sorts = ref [] in
      let check_constructor_sort ~defer origin constructor_sort =
        if not (Core.sort_leq e.core inner.level constructor_sort sort) then
          if
            defer
            && List.exists (fun (other, _, _) -> other = id) e.deferred
            && (sort_has_meta e inner.level constructor_sort
               || sort_has_meta e inner.level sort)
          then pending_sorts := (origin, constructor_sort) :: !pending_sorts
          else
            fail e origin
              "this constructor does not fit in the universe of its datatype"
      in
      let ids = ref [] in
      let count = ref 0 in
      let names = ref [] in
      let spellings = ref (Spellings.of_list []) in
      let origins = ref [] in
      let written = ref [] in
      let instance_names = instance_constructors constructors in
      let instances = ref [] in
      let outer_scope = e.scope in
      let cubical = Options.cubical e.options = `Full in
      List.iter
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Parse.Signature
              { names = constructor_names; type_; erasure; tactic; _ } ->
              Definitions.refuse_tactic e tactic;
              List.iter
                (fun constructor_name ->
                  let mark = Core.meta_count e.core in
                  let locals = Core.global_count e.core in
                  (* A higher inductive type: a constructor whose type
                     names an earlier constructor, or builds a path. *)
                  let higher_inductive () =
                    unsupported e constructor_name
                      "higher inductive types (path constructors)"
                  in
                  let signature () =
                    let earlier token =
                      List.mem (text e token) !names
                      && Lex.kind e.tokens token = Lex.Name
                    in
                    let rec mentions token =
                      token <= type_.last
                      && (earlier token || mentions (token + 1))
                    in
                    match
                      Generalization.signature ~sorts:true ~constructor:id
                        ~compile_time:(not (Options.without_k e.options))
                        e inner type_
                    with
                    | result -> result
                    | exception (Error _ as error)
                      when Options.cubical e.options <> `None
                           && mentions type_.first ->
                        ignore error;
                        higher_inductive ()
                  in
                  let term, constructor_sort =
                    match signature () with
                    | term, sort, 0 -> (term, sort)
                    | term, _, _ -> (
                        (* The added hidden arguments are constructor fields.
                           Include their domains in the universe check. *)
                        try (term, Kernel.core_sort e inner term)
                        with Kernel.Ill_typed reason ->
                          fail e constructor_name
                            ("the constructor type is not well-formed after \
                              generalization: " ^ reason))
                  in
                  let value = eval e inner term in
                  let rec peel level fields type_ =
                    match Core.force e.core type_ with
                    | VPi (_, _, closure) ->
                        peel (level + 1) (fields + 1)
                          (Core.instantiate e.core closure (VRigid (level, [])))
                    | VDef (target, spine) when target = id ->
                        let arguments = arguments_of_spine spine in
                        List.iteri
                          (fun slot argument ->
                            if slot < info.parameters then
                              let parameter = slot_value inner slot in
                              if
                                not
                                  (Core.convertible e.core level argument
                                     parameter
                                  || Core.try_equate e.core level argument
                                       parameter)
                              then
                                fail e type_position
                                  "a constructor must target its datatype \
                                   applied to the declared parameters")
                          arguments;
                        fields
                    | other when path_type e other <> None -> (
                        (* Examine the family at a fresh point, not just
                           at its endpoints. Only a constant application
                           of the declared type is a target here. *)
                        let _, family, left, right =
                          Option.get (path_type e other)
                        in
                        let field_endpoint = function
                          | VRigid (slot, []) ->
                              slot >= inner.level && slot < level
                          | _ -> false
                        in
                        if not cubical then higher_inductive ();
                        (* Positivity inspects the outer edges separately.
                           Keep the corners inside the family to saturated
                           points and rigid applications of fields. *)
                        let endpoint ~corner value =
                          let rec visit pending value =
                            Core.tick e.core;
                            match Core.force e.core value with
                            | VCon (constructor, fields) ->
                                let point = constructor_of e constructor in
                                point.datatype = id
                                && List.compare_length_with fields point.fields
                                   = 0
                                && ((not corner)
                                   ||
                                   match fields with
                                   | [ child ] -> visit pending child
                                   | _ -> next (List.rev_append fields pending)
                                   )
                            | VRigid (slot, [ EProj _ ])
                              when corner && slot < inner.level ->
                                (* A projection of a datatype parameter is
                                   fixed before any path coordinate opens. *)
                                next pending
                            | VRigid (slot, EApp arg :: projections)
                              when Indices.field_access ~corner projections ->
                                Indices.applied_field e ~corner
                                  ~first:inner.level ~limit:level slot arg
                                && next pending
                            | value -> field_endpoint value && next pending
                          and next = function
                            | [] -> true
                            | child :: rest -> visit rest child
                          in
                          visit [] value
                        in
                        let rec open_path depth family left right =
                          let target =
                            Core.apply e.core family (VRigid (depth, []))
                          in
                          match Core.force e.core target with
                          | VPi
                              ( {
                                  visibility = Explicit;
                                  irrelevant = false;
                                  erased = false;
                                  _;
                                },
                                _,
                                body )
                            when depth = level
                                 && not
                                      (Core.free_in 0
                                         (Core.quote e.core (depth + 1) target))
                            ->
                              let arg = VRigid (depth + 1, []) in
                              let point fn =
                                match
                                  Core.force e.core (Core.apply e.core fn arg)
                                with
                                | VCon _ as pt -> endpoint ~corner:false pt
                                | _ -> false
                              in
                              if not (point left && point right) then
                                higher_inductive ();
                              (depth + 2, Core.instantiate e.core body arg)
                          | _ -> (
                              match path_type e target with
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
                                          (Core.free_in 0
                                             (Core.quote e.core (depth + 1) edge))
                                ->
                                  ( depth + 2,
                                    Core.apply e.core edge
                                      (VRigid (depth + 1, [])) )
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
                                        Core.free_in 0
                                          (Core.quote e.core (depth + 1) target)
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
                                          Core.apply e.core edge
                                            (VRigid (depth + 1, [])) )
                                      else higher_inductive ()))
                        in
                        let level, target = open_path level family left right in
                        match Core.force e.core target with
                        | VDef (data, spine) when data = id ->
                            (* A field bound before the first interval stays
                               fixed, including under a parameter application.
                               Keep the whole application for index unification.
                               The parameter need not be injective. *)
                            (if info.indices > 0 then
                               let indices =
                                 drop info.parameters (arguments_of_spine spine)
                               in
                               (* Projections do not introduce a coordinate.
                                  Each application must still use a bare
                                  field bound before the path. *)
                               let fixed = function
                                 | VRigid (slot, (_ :: _ as spine))
                                   when slot < inner.level ->
                                     List.for_all
                                       (fun elim ->
                                         Core.tick e.core;
                                         match elim with
                                         | EProj _ -> true
                                         | EApp field ->
                                             field_endpoint
                                               (Core.force e.core field))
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
                            Ids.replace e.session.higher_inductive id ();
                            peel level fields target
                        | _ -> higher_inductive ())
                    | other ->
                        fail e type_position
                          ("a constructor must build " ^ text e name ^ ", not "
                          ^ render_term e (generic_names level)
                              (Core.quote e.core level other))
                  and type_position = type_.first in
                  (* The result fixes any omitted datatype parameters, which
                     may still occur in the type of an inferred field. *)
                  let fields = peel inner.level 0 value in
                  finish_declaration e mark;
                  check_constructor_sort ~defer:true type_.first
                    constructor_sort;
                  let spelling = text e constructor_name in
                  if Spellings.mem spelling !spellings then
                    fail e constructor_name ("duplicate constructor " ^ spelling);
                  fresh e constructor_name spelling Constructor;
                  origins := type_.first :: !origins;
                  let type_ = quote e inner value in
                  let index_fields =
                    linear_index_fields e id info fields type_
                  in
                  let closed = close_hidden inner type_ in
                  written := (close_hidden inner term, locals) :: !written;
                  let constructor =
                    Core.add_global e.core ~name:(qualified e spelling)
                      ~type_:closed
                      ~type_value:(Core.eval e.core [] closed)
                      (Constructor
                         {
                           datatype = id;
                           ordinal = !count;
                           parameters = inner.level;
                           fields;
                           index_fields;
                         })
                  in
                  if e.root then
                    e.session.definitions <- e.session.definitions + 1;
                  ids := constructor :: !ids;
                  (if cubical then
                     (* Later path endpoints can name earlier points. Keep
                       overloads local until positivity has been checked. *)
                     let entry =
                       Scope.entry
                         (plain_constructors [ constructor ])
                         (pending_fixity e spelling)
                     in
                     e.scope <-
                       Scope.add e.scope spelling
                         (add_overloads entry (Scope.find e.scope spelling)));
                  if Option.is_some erasure || e.compile_time > 0 then
                    Ids.replace e.session.erased constructor ();
                  if List.mem constructor_name instance_names then
                    instances := (constructor_name, constructor) :: !instances;
                  incr count;
                  names := spelling :: !names;
                  spellings := Spellings.add spelling !spellings)
                constructor_names
          | _ ->
              fail e declaration.token
                "only constructor signatures can appear in a datatype")
        (flatten_instances constructors);
      if cubical then e.scope <- outer_scope;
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
         finish_declaration e (Core.meta_count e.core)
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
                 (plain_constructors [ constructor ])
                 (pending_fixity e name)))
          (Scope.empty ()) names ids
        |> fun space -> Scope.identify space (qualified e (text e name))
      in
      List.iter2
        (fun name constructor ->
          declare e name (plain_constructors [ constructor ]))
        names ids;
      let space = Scope.name_module space (text e name) in
      e.scope <- Scope.add_module e.scope [ text e name ] space;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports [ text e name ] space;
      Positivity.close e
