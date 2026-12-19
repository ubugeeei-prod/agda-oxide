(* The definitions of an [abstract] or [opaque] block are sealed. *)
let sealed_block e sealing (check : unit -> unit) =
  let outer = e.Session.sealing in
  e.sealing <- sealing;
  Fun.protect
    ~finally:(fun () ->
      e.sealing <- outer;
      Session.conceal e)
    check

(* What applying a module made of an opaque definition unfolds as the
   original does. A definition the user wrote is not followed: a transparent
   alias of an opaque name unfolds nothing. *)
let rec opaque_original e id =
  if Session.Ids.mem e.Session.session.seals id then id
  else
    let member = Session.copied_from e.session id in
    if member < 0 then id else opaque_original e member

(* A new opaque block unfolds itself, what its parent unfolds, and what the
   blocks of the names in its unfolding clauses unfold. A name that is not
   opaque unfolds nothing. As in Agda's [unambiguousConOrDef], a name that is
   not in scope, or that is not an unambiguous definition or constructor,
   only draws a warning. *)
let opaque_block e (ctx : Session.ctx) (names : Parse.expr list) =
  let session = e.Session.session in
  let block = Session.Ids.length session.Session.unfoldings in
  let inherited =
    match e.sealing with
    | Session.Sealing_opaque parent ->
        Session.Ids.find session.unfoldings parent
    | Session.Transparent | Session.Sealing_abstract -> []
  in
  let transparent (name : Parse.expr) blocks =
    Session.warn e name.first UnfoldTransparentName
      ("The name "
      ^ Parse.name_text e.tokens name
      ^ ", mentioned by an unfolding clause, does not belong to an opaque \
         block. This has no effect.");
    blocks
  in
  let wrong_name (name : Parse.expr) blocks =
    Session.warn e name.first UnfoldingWrongName
      ("Name in unfolding clause should be unambiguous defined name: "
      ^ Parse.name_text e.tokens name);
    blocks
  in
  let unfold blocks (name : Parse.expr) =
    if
      name.first = name.last
      && Context.lookup ctx (Session.text e name.first) >= 0
    then wrong_name name blocks
    else
      match Session.find_entity e name with
      | Some (Session.Global { id; _ }) -> (
          match Session.Ids.find_opt session.seals (opaque_original e id) with
          | Some { Session.owner = Session.Opaque_in other; _ } ->
              List.rev_append (Session.Ids.find session.unfoldings other) blocks
          | _ -> transparent name blocks)
      | Some (Session.Constructors [ _ ] | Session.Sort_name _) ->
          transparent name blocks
      | Some (Session.Constructors _ | Session.Synonym _) ->
          wrong_name name blocks
      | Some _ ->
          Session.fail e name.first "only opaque definitions can be unfolded"
      | None ->
          Session.warn e name.first NotInScope
            ("Not in scope: " ^ Parse.name_text e.tokens name);
          blocks
  in
  let blocks = List.fold_left unfold (block :: inherited) names in
  Session.Ids.replace session.unfoldings block
    (List.sort_uniq Int.compare blocks);
  block

(* An embedded builtin module postulates what its BUILTIN pragmas then
   define, as Agda.Builtin.Coinduction does. *)
let forbid_postulates e token =
  if
    Options.safe e.Session.options
    && not (String.starts_with ~prefix:"<builtin>/" e.path)
  then Session.fail e token "postulates are not allowed with --safe"

(* The signatures of a postulate block. Postulated instances, named or not,
   are registered as they are declared; a pragma may follow them. *)
let rec postulates e ctx mode (inner : Parse.declaration list) =
  List.iter
    (fun (inner : Parse.declaration) ->
      match inner.decl with
      | Parse.Signature { names; type_; irrelevant; erasure; tactic; _ } ->
          Definitions.refuse_tactic e tactic;
          let declared id =
            match mode with
            | `Ordinary -> ()
            | `Instance | `Instance_block ->
                if mode = `Instance_block then
                  e.Session.instance_declared <- id :: e.instance_declared;
                Instances.register ~prefix:ctx.Context.level e inner.token id
          in
          List.iter
            (fun name ->
              Definitions.declare_signature ~irrelevant
                ~erased:(Option.is_some erasure) ~declared e ctx ~postulate:true
                name type_)
            names
      | Parse.Block (Parse.Instance_block, children) ->
          postulates e ctx
            (if mode = `Ordinary then `Instance else mode)
            children
      | Parse.Block (Parse.Private, children) ->
          let private_ = e.private_ in
          e.private_ <- true;
          postulates e ctx mode children;
          e.private_ <- private_
      | Parse.Pragma -> (
          match Declaration_warnings.pragma_words e inner.token with
          | "POLARITY" :: _ ->
              Session.fail e inner.token
                "A `postulate` block can only contain type signatures, \
                 possibly under keywords `instance` and `private`"
          | _ -> Pragmas.pragma e ctx inner.token)
      | _ -> Session.fail e inner.token "only type signatures can be postulated")
    inner

let primitives e (ctx : Session.ctx) token inner =
  if ctx.level <> 0 then
    Session.unsupported e token
      "primitive declarations in a parameterized context";
  List.iter
    (fun (inner : Parse.declaration) ->
      match inner.decl with
      | Parse.Signature
          {
            names;
            type_;
            irrelevant = false;
            visibility = Parse.Explicit;
            erasure = None;
            tactic = None;
          } ->
          List.iter
            (fun token ->
              let name = Session.text e token in
              Session.fresh e token name Session.Definition;
              let mark = Term.meta_count e.core in
              let term =
                (* Only the embedded Agda.Primitive.Cubical declares
                   the Kan operations, and it leaves the sort of an
                   unused interval binder to upstream's type. *)
                match Pragmas.kan_type e token name with
                | Some expected -> expected
                | None ->
                    let term, _, _ = Generalization.signature e ctx type_ in
                    term
              in
              Metas.finish_declaration e mark;
              let definition =
                Pragmas.primitive e token name (Session.eval e ctx term)
              in
              let id = Session.add_function e ctx name term in
              (Term.global e.core id).Term.definition <- definition;
              (match definition with
              | Term.Primitive (Term.Word_operation Term.Word_to_nat) ->
                  Session.happened e (Interface.Bound ("WORD64TONAT", id))
              | Term.Primitive (Term.Float_operation (Term.Float_to_word _)) ->
                  Session.happened e (Interface.Bound ("primFloatToWord64", id))
              | Term.Primitive (Term.Text_operation Term.Char_to_nat) ->
                  Session.happened e (Interface.Bound ("CHARTONAT", id))
              | Term.Primitive (Term.Text_operation (Term.String_to_list _)) ->
                  Session.happened e (Interface.Bound ("STRINGTOLIST", id))
              | Term.Primitive (Term.Text_operation (Term.String_from_list _))
                ->
                  Session.happened e (Interface.Bound ("STRINGFROMLIST", id))
              (* Negation names the connections it produces. *)
              | Term.Primitive Term.Interval_min ->
                  Session.happened e (Interface.Bound ("primIMin", id))
              | Term.Primitive Term.Interval_max ->
                  Session.happened e (Interface.Bound ("primIMax", id))
              | Term.Primitive (Term.Interval_negation _) ->
                  Session.happened e (Interface.Bound ("primINeg", id))
              | Term.Primitive (Term.Sub_out _) ->
                  Session.happened e (Interface.Bound ("primSubOut", id))
              | Term.Primitive (Term.Partial_union _) ->
                  e.core.faces <- { e.core.faces with Term.union = id };
                  Session.happened e (Interface.Bound ("primPOr", id))
              | Term.Primitive (Term.Kan (Term.Transport, _)) ->
                  e.core.faces <- { e.core.faces with Term.transport = id };
                  Session.happened e (Interface.Bound ("primTransp", id))
              | Term.Primitive (Term.Kan (Term.Homogeneous_composition, names))
                ->
                  e.core.faces <- { e.core.faces with Term.hcomp = id };
                  Session.happened e (Interface.Bound ("primHComp", id));
                  Pragmas.complete_composition e names ~composition:id
              | Term.Primitive
                  (Term.Kan
                    ( ( Term.Glue_universe _ | Term.Unglue_universe _
                      | Term.Face_forall | Term.Glue_type _ | Term.Glue _
                      | Term.Unglue _ ),
                      _ )) ->
                  Session.happened e (Interface.Bound (name, id))
              | Term.Primitive Term.Unevaluated when name = "primComp" ->
                  Session.happened e (Interface.Bound (name, id))
              (* A property module finds the conversion it states
                 the injectivity of by its name. *)
              | Term.Primitive Term.Unevaluated
                when List.mem name [ "primMetaToNat"; "primQNameToWord64s" ] ->
                  Session.happened e (Interface.Bound (name, id))
              | _ -> ());
              Session.declare e name (Session.global_entity id 0 0))
            names
      | _ ->
          Session.fail e inner.token
            "only explicit relevant type signatures can declare primitives")
    inner

(* Generalizing over an earlier level variable creates metas, but its
   explicit telescope still determines the sort, even under renaming. *)
let explicit_level_sort e (type_ : Parse.expr) term =
  (* A result such as B in [f : A → B] can be several binders away
     from its declaration. Check that exact binder in the elaborated
     telescope. The written arrow need not mention the level of B. *)
  let rec declared matches level = function
    | Term.Pi (_, domain, _) when level = 0 -> matches domain
    | Term.Pi (_, _, body) when level > 0 ->
        Term.tick e.Session.core;
        declared matches (level - 1) body
    | _ -> false
  in
  let carrier =
    declared (function
      | Term.Sort (Term.Universe (Term.Var _)) -> true
      | _ -> false)
  in
  let level_parameter =
    declared (function Term.Def id -> id = Term.level_type | _ -> false)
  in
  (* A predicate alias can hide the arrow [A → Set u]. Only reduce
     applications to known binders, and require the same carrier and
     result level after reduction. *)
  let predicate depth id = function
    | [ Term.Var a; Term.Var x; Term.Var u ]
      when a >= 0 && a < depth && x >= 0 && x < depth && u >= 0 && u < depth
           && level_parameter (depth - a - 1) term
           && carrier (depth - x - 1) term
           && level_parameter (depth - u - 1) term -> (
        let core = e.Session.core in
        let rigid i = Term.VRigid (depth - i - 1, []) in
        let value =
          List.fold_left (Eval.apply core)
            (Eval.eval core [] (Term.Def id))
            [ rigid a; rigid x; rigid u ]
        in
        let domain_matches domain =
          match Eval.force core domain with
          | Term.VRigid (slot, []) -> slot = depth - x - 1
          | _ -> false
        in
        match Eval.force core value with
        | Term.VPi (_, domain, closure) when domain_matches domain -> (
            let body =
              Eval.instantiate core closure (Term.VRigid (depth, []))
            in
            match Eval.force core body with
            | Term.VSort (Term.VUniverse level) ->
                Eval.quote core (depth + 1) level = Term.Var (u + 1)
            (* A family of predicates may return a record of propositions
               at the written level. Its checked signature fixes the sort. *)
            | Term.VDef (record, ([ Term.EApp _; Term.EApp level ] as args))
              when record >= 0 -> (
                match
                  ( Session.datatype_of e record,
                    Eval.force core (Eval.force_operand core level) )
                with
                | ( Some
                      {
                        Term.record = true;
                        defined = true;
                        parameters = 2;
                        indices = 0;
                        _;
                      },
                    Term.VRigid (slot, []) )
                  when slot = depth - u - 1 -> (
                    match
                      Session.spine_type e (Term.global core record).type_value
                        (Eval.eval core [] (Term.Def record))
                        (List.rev args)
                    with
                    | Some (Term.VSort (Term.VUniverse l)) ->
                        not
                          (Eval.readback_has_meta core (depth + 1)
                             (fun _ -> true)
                             l)
                    | _ -> false)
                | _ -> false)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  (* A saturated indexed family has the sort declared after its final
     index. Require a variable for every argument, including inferred
     parameters, and trace a variable result level to its actual binder. *)
  let applied depth application =
    let rec result arguments type_ rest =
      Term.tick e.Session.core;
      match (type_, rest) with
      | Term.Pi (_, _, body), Term.Var i :: rest when i >= 0 && i < depth ->
          result (i :: arguments) body rest
      | Term.Sort (Term.Universe (Term.Def zero)), [] -> zero = Term.level_zero
      | Term.Sort (Term.Universe (Term.Var level)), [] when level >= 0 -> (
          match List.nth_opt arguments level with
          | Some i -> level_parameter (depth - i - 1) term
          | None -> false)
      | _ -> false
    in
    match Term.spine_view [] application with
    | Term.Def id, args when id >= 0 && id < e.core.global_count -> (
        let family = Term.global e.core id in
        match family.definition with
        | Term.Datatype { defined = true; parameters; indices; _ }
          when indices > 0
               && List.compare_length_with args (parameters + indices) = 0 ->
            result [] family.type_ args
        | Term.Function _ -> predicate depth id args
        | _ -> false)
    | _ -> false
  in
  let rec explicit depth = function
    | Term.Def id -> id = Term.level_type
    | Term.Sort (Term.Universe (Term.Var _)) -> true
    | Term.Sort (Term.Universe (Term.Def id)) -> id = Term.level_zero
    | Term.Var index -> carrier (depth - index - 1) term
    (* A completed datatype with type [{u : Level} → Set u → Set u]
       fixes the sort of [D A] at the level of the carrier A. *)
    | Term.App (Term.App (Term.Def id, Term.Var u), Term.Var a)
      when id >= 0 && id < e.core.global_count && u > a && u < depth -> (
        let d = Term.global e.core id in
        match (d.definition, d.type_) with
        | ( Term.Datatype { defined = true; parameters = 2; indices = 0; _ },
            Term.Pi
              ( _,
                Term.Def level,
                Term.Pi
                  ( _,
                    Term.Sort (Term.Universe (Term.Var 0)),
                    Term.Sort (Term.Universe (Term.Var 1)) ) ) ) ->
            level = Term.level_type && carrier (depth - a - 1) term
        (* For [R u v] the record signature determines the result sort.
           The second parameter may have a closed named type such as
           Nat. Require that exact domain in the generalized telescope. *)
        | ( Term.Datatype
              { defined = true; record = true; parameters = 2; indices = 0; _ },
            Term.Pi
              ( _,
                Term.Def first,
                Term.Pi (_, Term.Def second, Term.Sort (Term.Universe _)) ) ) ->
            first = Term.level_type
            && level_parameter (depth - u - 1) term
            && declared
                 (function Term.Def id -> id = second | _ -> false)
                 (depth - a - 1)
                 term
        | _ -> false)
    (* In [∀ a → R a a] both arguments of R determine the same
       carrier. Check the generalized relation and the inferred domain
       together, accounting for the binder added by each Pi. *)
    | Term.Pi
        ( _,
          Term.Pi
            ( _,
              Term.Var x,
              Term.Pi (_, Term.Var y, Term.Sort (Term.Universe (Term.Var _))) ),
          Term.Pi
            ( _,
              Term.Var a,
              Term.App (Term.App (Term.Var 1, Term.Var 0), Term.Var 0) ) ) ->
        y = x + 1 && a = y && carrier (depth - x - 1) term
    (* A homogeneous path has a rigid level, carrier and endpoints. *)
    | Term.App
        ( Term.App
            ( Term.App (Term.App (Term.Def id, Term.Var _), Term.Var _),
              Term.Var _ ),
          Term.Var _ ) ->
        Session.builtin e "PATH" = Some id
    (* A closed named domain such as the interval has a checked
       sort even when the codomain generalizes a level. *)
    | Term.Pi
        ( _,
          (Term.Def _ | Term.Sort (Term.Universe (Term.Var _)) | Term.Var _),
          body ) ->
        explicit (depth + 1) body
    (* In [(x : A) → B x → Set ℓ] the generalized telescope also
       binds [B : A → Set ℓ′]. Its application to x has a fixed sort. *)
    | Term.Pi
        ( _,
          Term.Pi (_, Term.Var _, Term.Sort (Term.Universe (Term.Var _))),
          body )
    | Term.Pi (_, Term.App (Term.Var _, Term.Var 0), body) ->
        explicit (depth + 1) body
    | Term.App _ as application -> applied depth application
    | _ -> false
  in
  let named ?(inferred = false) (binder : Parse.binding) =
    binder.visibility = Parse.Explicit
    && (not binder.irrelevant) && binder.erasure = None && binder.pattern = None
    && binder.tactic = None && binder.local = None
    &&
    match (binder.names, binder.type_) with
    | [ _ ], Some { form = Ident; _ } -> true
    | [ _ ], None -> inferred
    | _ -> false
  in
  let rec written (expr : Parse.expr) =
    match expr.form with
    (* An underscore in a universe application stands for a level.
       A bare underscore could still require generalizing a sort. *)
    | Ident
    | Raw_app [ { form = Ident; _ }; { form = Ident | Underscore; _ } ]
    | Raw_app [ { form = Ident; _ }; { form = Ident; _ }; { form = Ident; _ } ]
      ->
        true
    | Arrow ({ form = Ident; _ }, body)
    | Arrow
        ( { form = Raw_app [ { form = Ident; _ }; { form = Ident; _ } ]; _ },
          body ) ->
        written body
    | Pi ([ binder ], ({ form = Raw_app [ _; _; _ ]; _ } as body)) ->
        named ~inferred:true binder && written body
    | Pi ([ binder ], { form = Arrow (domain, body); _ }) when named binder -> (
        match domain.form with
        | Raw_app [ { form = Ident; _ }; { form = Ident; _ } ] -> written body
        | _ -> false)
    | _ -> false
  in
  written type_ && explicit 0 term

(* Read back opened projections and check the sort of the full telescope. *)
let fixed_family e ctx (source : Parse.expr) term =
  let core = e.Session.core in
  let known_sort ~large value =
    match Session.type_of e ctx value with
    | Some (Term.VSort (Term.VUniverse u)) ->
        not (Eval.readback_has_meta core ctx.level (fun _ -> true) u)
    | Some (Term.VSort (Term.VOmega _)) -> large
    | _ -> false
  in
  let rec applied value depth term =
    Term.tick core;
    match term with
    | Term.Pi
        ( _,
          Term.Def id,
          Term.Pi
            ( _,
              Term.Proj (Term.Var _, _, _),
              Term.Sort (Term.Universe (Term.Var 1)) ) )
      when id = Term.level_type ->
        known_sort ~large:true value
    | Term.Pi (_, (Term.Proj _ | Term.App _), body) ->
        applied value (depth + 1) body
    | Term.Pi (_, Term.Def id, body) when id = Term.level_type ->
        applied value (depth + 1) body
    | Term.Pi
        ( _,
          Term.Pi
            ( _,
              Term.Sort (Term.Universe (Term.Var _)),
              Term.Sort (Term.Universe (Term.Var _)) ),
          body ) ->
        applied value (depth + 1) body
    | Term.App _ -> (
        let head, args = Term.spine_view [] term in
        Term.charge core (List.length args);
        List.for_all
          (function Term.Var i -> i >= 0 && i < depth | _ -> false)
          args
        &&
        match head with
        | Term.Def id when id >= 0 -> (
            match Session.datatype_of e id with
            | Some d when d.Term.record && d.defined && d.indices = 0 ->
                List.compare_length_with args d.parameters = 0
                && known_sort ~large:true value
            | _ -> false)
        | Term.Proj (Term.Var _, _, _) -> known_sort ~large:false value
        | _ -> false)
    | _ -> false
  in
  match source.form with
  | Raw_app [ { form = Ident; _ }; { form = Ident; _ } ]
  | Raw_app [ { form = Ident; _ }; { form = Ident; _ }; { form = Ident; _ } ]
    -> (
      let value = Session.eval e ctx term in
      match Eval.force core value with
      | Term.VRigid (_, [ Term.EProj _ ]) -> known_sort ~large:false value
      | _ -> applied value ctx.level (Session.quote e ctx value))
  | _ -> false

let variables e ctx inner =
  List.iter
    (fun (inner : Parse.declaration) ->
      match inner.decl with
      | Parse.Signature
          { names; type_; visibility; irrelevant; erasure; tactic } ->
          Definitions.refuse_tactic e tactic;
          (* A variable can go unused. Check the shared type now,
             before any of the names enter scope. Each later use
             still needs fresh parameters for its dependencies. *)
          let mark = Term.meta_count e.core in
          let term, _, _ = Generalization.signature ~variable:"_" e ctx type_ in
          (* Agda's computeGeneralization looks for fresh open sort
             metas. A type such as [I → Level] can be checked without
             creating any metas, even when the sorts differ. *)
          if
            Term.meta_count e.core > mark
            && Warnings.fatal
                 (Options.warning_mode e.options)
                 CantGeneralizeOverSorts
            && (not (explicit_level_sort e type_ term))
            && not (fixed_family e ctx type_ term)
          then Session.undecided e inner.token CantGeneralizeOverSorts;
          Metas.finish_declaration e mark;
          let erased = Option.is_some erasure in
          let visibility =
            match visibility with
            | Parse.Instance -> Term.Instance
            | Explicit | Implicit -> Term.Implicit
          in
          List.iter
            (fun name ->
              Definitions.declare_variable e ctx ~visibility ~irrelevant ~erased
                name type_)
            names
      | _ ->
          Session.fail e inner.token
            "only type signatures can declare generalizable variables")
    inner

let instance_members (e : Session.state) ~local (inner : Parse.declaration list)
    =
  let nested (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Block (Parse.Instance_block, _) -> true
    | _ -> false
  in
  (* An inline let can place the next instance keyword inside the implicit
     layout block of the preceding one. Its declarations use the same scope. *)
  let[@tail_mod_cons] rec flatten pending
      (declarations : Parse.declaration list) =
    match declarations with
    | [] -> (
        match pending with [] -> [] | rest :: pending -> flatten pending rest)
    | { decl = Parse.Block (Parse.Instance_block, children); _ } :: rest ->
        Term.tick e.core;
        flatten (rest :: pending) children
    | declaration :: rest ->
        Term.tick e.core;
        declaration :: flatten pending rest
  in
  let inner =
    if local && List.exists nested inner then flatten [] inner else inner
  in
  let member (d : Parse.declaration) =
    Term.tick e.core;
    match d.decl with
    | Parse.Signature _ | Parse.Clause _ -> true
    | Parse.Pragma -> (
        match Pragmas.pragma_words (Pragmas.pragma_body e d.token) with
        | ("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") :: _ :: _
          ->
            true
        | _ -> false)
    | _ -> false
  in
  let opaque (d : Parse.declaration) =
    match d.decl with
    | Parse.Unfolding _ -> true
    | Parse.Block (Parse.Private, members) -> List.for_all member members
    | _ -> member d
  in
  List.iter
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Signature _ | Parse.Clause _ | Parse.Open _ | Parse.Import _ -> ()
      | Parse.Module _ when not local -> ()
      | Parse.Unquote { kind = Parse.Unquote_decl; _ } when not local -> ()
      (* Sealing controls reduction. Signatures still register instances
         at the enclosing nesting level, including during unfolding. *)
      | Parse.Block (Parse.Opaque, body)
        when (not local) && List.for_all opaque body ->
          ()
      (* A private member registers at the enclosing instance nesting.
         The private block still owns visibility at the module boundary. *)
      | Parse.Block (Parse.Private, members)
        when (not local)
             && List.for_all
                  (fun (d : Parse.declaration) ->
                    match d.decl with
                    | Parse.Module _ | Parse.Signature _ | Parse.Clause _ ->
                        true
                    | _ -> false)
                  members ->
          ()
      | Parse.Block (Parse.Postulate, _) -> ()
      (* An overlap pragma may follow the instance it marks, as in Agda's
         Overlap1. *)
      | Parse.Pragma -> ()
      | _ ->
          Session.unsupported e declaration.token
            "this declaration in an instance block")
    inner;
  inner

(* A later right-hand side in the same let block can already use a
   completed instance. Keep named candidates subject to shadowing and
   avoid registering the same definition again at the block boundary. *)
let register_binding (e : Session.state) (ctx : Session.ctx) ~local name token
    id =
  if local then (
    let name = if name = "_" then None else Some name in
    Instances.register_scoped e ctx token name id ctx.level;
    if Option.is_some name then e.instance_declared <- id :: e.instance_declared)
  else if name = "_" && not (List.mem id e.instance_declared) then
    Instances.register ~prefix:ctx.level e token id

let register_instances (e : Session.state) (ctx : Session.ctx) token ~local
    ~pending names =
  (* A mutual block declares the signatures of its instance blocks first. *)
  if
    List.exists
      (fun (id, _) ->
        (not (Session.is_pending e id)) && not (List.mem id e.instance_declared))
      pending
  then
    Session.unsupported e token "an instance with a signature outside its block";
  List.iter
    (fun name ->
      match Scope.find e.scope name with
      | Some
          {
            entity =
              Session.Global { id; parameters = 0; reexported = false; _ };
            _;
          }
        when local && Session.is_pending e id ->
          Session.fail e token ("missing definition of instance " ^ name)
      | Some
          {
            entity =
              Session.Global { id; prefix; parameters = 0; reexported = false };
            _;
          }
        when local ->
          if not (List.mem id e.instance_declared) then
            Instances.register_scoped e ctx token (Some name) id prefix
      | Some
          {
            entity =
              Session.Global { id; prefix; parameters = 0; reexported = false };
            _;
          }
        when prefix = ctx.level ->
          if not (List.mem id e.instance_declared) then
            Instances.register ~prefix e token id
      | _ -> Session.unsupported e token "this name in an instance block")
    names
