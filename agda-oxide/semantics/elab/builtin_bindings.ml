let bind_builtin e token builtin name =
  let core = e.Session.core in
  let once builtin ~own ~session =
    if own || (session && not (Session.library_module e)) then
      Session.fail e token ("duplicate binding for builtin " ^ builtin);
    if session then raise (Session.Duplicate_builtin builtin)
  in
  let bind builtin id =
    once builtin
      ~own:(Interface.bound e.session.view builtin <> None)
      ~session:(Session.builtin e builtin <> None);
    (match e.Session.navigation with
    | None -> ()
    | Some m -> Resolutions.pragma_name m token name (Resolutions.Global id));
    Session.happened e (Interface.Bound (builtin, id))
  in
  let set_zero = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in
  let arrow domain codomain = Core.Pi (Core.explicit "_", domain, codomain) in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).Core.type_value
      (Core.eval core [] expected)
  in
  let function_ kind =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Core.global core id).Core.definition with
        | Core.Function fn ->
            Builtin_signatures.verify_builtin e token kind id;
            bind builtin id;
            fn.Core.builtin <- Some kind
        | _ -> Session.fail e token "this builtin must be a defined function")
    | _ -> Session.fail e token ("not in scope: " ^ name)
  in
  let constructor () =
    match Scope.find e.scope name with
    | Some
        { entity = Session.Constructors [ { Session.constructor = id; _ } ]; _ }
      ->
        id
    | _ -> Session.fail e token ("expected a constructor: " ^ name)
  in
  let datatype () =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when Session.datatype_of e id <> None ->
        (id, Option.get (Session.datatype_of e id))
    | _ -> Session.fail e token ("expected a datatype: " ^ name)
  in
  (* A datatype builtin with [count] constructors, which Agda orders by their
     numbers of fields before giving them their roles. *)
  let data count =
    let id, info = datatype () in
    if info.Core.record || Array.length info.constructors <> count then
      Session.fail e token
        (Printf.sprintf "%s needs exactly %s constructors" builtin
           (if count = 2 then "two" else string_of_int count));
    let constructors = Array.copy info.constructors in
    Array.stable_sort
      (fun left right ->
        Int.compare (Session.constructor_of e left).Core.fields
          (Session.constructor_of e right).Core.fields)
      constructors;
    (id, info, constructors)
  in
  let closed (info : Core.datatype) id =
    info.Core.parameters = 0 && info.indices = 0 && has_type id set_zero
  in
  (* Agda's inductiveCheck inspects the reduced head of a type
     synonym. Keep the original name for INTEGER. Its representation
     alone grants neither integer constructor a primitive role. *)
  let integer_alias () =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; prefix = 0; parameters = 0; _ }; _ }
      when (match Core.global core id with
           | {
            Core.definition =
              Core.Function { Core.tree = Some _; Core.builtin = None; _ };
            Core.sealed = false;
            _;
           } ->
               true
           | _ -> false)
           && has_type id set_zero -> (
        match Core.force core (Core.eval core [] (Core.Def id)) with
        | Core.VDef (data, spine) when not (Core.global core data).Core.sealed
          -> (
            match Session.datatype_of e data with
            | Some
                {
                  Core.defined = true;
                  Core.record = false;
                  Core.constructors = [| _; _ |];
                  Core.parameters;
                  Core.indices;
                  _;
                }
              when List.compare_length_with spine (parameters + indices) = 0
                   && List.for_all
                        (function Core.EApp _ -> true | Core.EProj _ -> false)
                        spine ->
                Some id
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* Agda.Primitive is preloaded even with --no-import-sorts. *)
  let preloaded previous =
    Session.fail e token
      ("Duplicate binding for built-in thing " ^ builtin
     ^ ", previous binding to " ^ previous)
  in
  match builtin with
  | "TYPE" -> preloaded "Set"
  | "PROP" -> preloaded "Prop"
  | "STRICTSET" -> preloaded "SSet"
  | "SETOMEGA" -> preloaded "Setω"
  | "PROPOMEGA" -> preloaded "Propω"
  | "STRICTSETOMEGA" -> preloaded "SSetω"
  | "LEVELUNIV" -> preloaded "LevelUniv"
  | "LEVEL" -> preloaded "Agda.Primitive.Level"
  | "LEVELZERO" -> preloaded "Agda.Primitive.lzero"
  | "LEVELSUC" -> preloaded "Agda.Primitive.lsuc"
  | "LEVELMAX" -> preloaded "Agda.Primitive._⊔_"
  | "INFINITY" | "SHARP" | "FLAT" ->
      Builtin_datatypes.musical e token builtin name bind has_type
  | "SIZEUNIV" | "SIZE" | "SIZELT" | "SIZESUC" | "SIZEINF" | "SIZEMAX" ->
      Builtin_datatypes.sized e token builtin name bind
  | "FROMNAT" | "FROMNEG" | "FROMSTRING" -> (
      let kind =
        match builtin with
        | "FROMNAT" -> Interface.From_nat
        | "FROMNEG" -> Interface.From_neg
        | _ -> Interface.From_string
      in
      match Scope.find e.scope name with
      | Some
          { entity = Session.Global { id; prefix = 0; parameters = 0; _ }; _ }
        ->
          once builtin
            ~own:(Interface.literal_converter e.session.view kind >= 0)
            ~session:(Interface.literal_converter e.session.loaded kind >= 0);
          Session.note_literal_name e id name;
          Session.happened e (Interface.Literal_converter (kind, id))
      | Some { entity = Session.Global _; _ } ->
          Session.unsupported e token
            "a literal converter with module parameters"
      | _ -> Session.fail e token ("expected a defined name: " ^ name))
  | "NATURAL" ->
      let id, info, constructors = data 2 in
      let zero = constructors.(0) and suc = constructors.(1) in
      let nat = Core.Def id in
      if
        not (closed info id && has_type zero nat && has_type suc (arrow nat nat))
      then
        Session.fail e token
          "NATURAL needs zero and successor constructors of a datatype in Set";
      bind "NATURAL" id;
      bind "ZERO" zero;
      bind "SUC" suc;
      Core.bind_naturals core ~zero ~suc;
      Session.happened e (Interface.Naturals { zero; suc })
  | "NATPLUS" -> function_ Core.Nat_plus
  | "NATMINUS" -> function_ Core.Nat_minus
  | "NATTIMES" -> function_ Core.Nat_times
  | "NATEQUALS" -> function_ Core.Nat_equal
  | "NATLESS" -> function_ Core.Nat_less
  | "NATDIVSUCAUX" -> function_ Core.Nat_div_helper
  | "NATMODSUCAUX" -> function_ Core.Nat_mod_helper
  | "INTEGER" -> (
      match integer_alias () with
      | Some id -> bind builtin id
      | None ->
          let id, info = datatype () in
          let nat =
            match Session.builtin e "NATURAL" with
            | Some nat -> nat
            | None -> Session.fail e token "INTEGER needs the NATURAL builtin"
          in
          if
            info.Core.parameters <> 0 || info.indices <> 0 || info.record
            || Array.length info.constructors <> 2
            || (not (has_type id set_zero))
            || not
                 (Array.for_all
                    (fun constructor ->
                      has_type constructor (arrow (Core.Def nat) (Core.Def id)))
                    info.constructors)
          then
            Session.fail e token "INTEGER needs two constructors from NATURAL";
          bind builtin id)
  | "INTEGERPOS" | "INTEGERNEGSUC" ->
      let id = constructor () in
      (match Session.builtin e "INTEGER" with
      | Some integer when (Session.constructor_of e id).Core.datatype = integer
        ->
          ()
      | _ -> Session.fail e token (builtin ^ " needs a constructor of INTEGER"));
      let other =
        if builtin = "INTEGERPOS" then "INTEGERNEGSUC" else "INTEGERPOS"
      in
      if Session.builtin e other = Some id then
        Session.fail e token
          "INTEGERPOS and INTEGERNEGSUC need different constructors";
      bind builtin id
  | "CHAR" | "STRING" | "WORD64" -> (
      let primitive =
        if builtin = "WORD64" then Core.Word_type
        else
          Core.Text_type
            (if builtin = "CHAR" then Core.Character_type else Core.String_type)
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } -> (
          match Core.force core (Core.eval core [] (Core.Def id)) with
          | Core.VDef (id, [])
            when (Core.global core id).Core.definition
                 = Core.Primitive primitive ->
              bind builtin id
          | _ when (Core.global core id).Core.definition = Core.Axiom ->
              if not (has_type id set_zero) then
                Session.fail e token (builtin ^ " needs a postulate of type Set");
              bind builtin id
          | _ -> Session.fail e token (builtin ^ " needs its primitive type"))
      | _ -> Session.fail e token ("expected a type: " ^ name))
  | "BOOL" ->
      let id, info, constructors = data 2 in
      if
        not
          (closed info id
          && Array.for_all
               (fun constructor -> has_type constructor (Core.Def id))
               constructors)
      then
        Session.fail e token
          "BOOL needs exactly two constant constructors in Set";
      bind builtin id
  | "TRUE" | "FALSE" ->
      let id = constructor () in
      let other = if builtin = "TRUE" then "FALSE" else "TRUE" in
      (match Session.builtin e "BOOL" with
      | Some bool when (Session.constructor_of e id).Core.datatype = bool -> ()
      | _ -> Session.fail e token (builtin ^ " needs a constructor of BOOL"));
      if Session.builtin e other = Some id then
        Session.fail e token "TRUE and FALSE need different constructors";
      bind builtin id;
      let value = builtin = "TRUE" in
      Core.bind_boolean core ~value id;
      Session.happened e (Interface.Boolean { value; constructor = id })
  | "LIST" ->
      let id, info, constructors = data 2 in
      let element = Core.Var 0 in
      if
        not
          (Builtin_datatypes.element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow element (arrow (applied 1) (applied 2)));
             ])
      then
        Session.fail e token
          "LIST needs [] : List A and _∷_ : A → List A → List A for List {a} \
           (A : Set a) : Set a or List (A : Set) : Set";
      bind builtin id
  | "MAYBE" ->
      let id, info, constructors = data 2 in
      if
        not
          (Builtin_datatypes.element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow (Core.Var 0) (applied 1));
             ])
      then
        Session.fail e token
          "MAYBE needs nothing : Maybe A and just : A → Maybe A for Maybe {a} \
           (A : Set a) : Set a or Maybe (A : Set) : Set";
      bind builtin id
  | "UNIT" ->
      let id, info = datatype () in
      (match info.Core.constructors with
      | [| unit |]
        when info.record && closed info id
             && (Session.constructor_of e unit).Core.fields = 0 ->
          ()
      | _ ->
          Session.fail e token "UNIT needs a record type in Set with no fields");
      bind builtin id
  | "SIGMA" ->
      let id, info = datatype () in
      let hidden name domain body =
        Core.Pi
          ( { (Core.explicit name) with Core.visibility = Core.Implicit },
            domain,
            body )
      in
      let level = Core.Def Core.level_type in
      let set index = Core.Sort (Core.Universe (Core.Var index)) in
      let sigma_type =
        hidden "a" level
          (hidden "b" level
             (Core.Pi
                ( Core.explicit "A",
                  set 1,
                  Core.Pi
                    ( Core.explicit "B",
                      arrow (Core.Var 0) (set 2),
                      Core.Sort
                        (Core.Universe
                           (Core.App
                              ( Core.App (Core.Def Core.level_max, Core.Var 3),
                                Core.Var 2 ))) ) )))
      in
      (match info.Core.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Session.constructor_of e pair).Core.fields = 2
             && has_type id sigma_type ->
          ()
      | _ ->
          Session.fail e token
            "SIGMA needs a record type with two fields of type {a b : Level} \
             (A : Set a) → (A → Set b) → Set (a ⊔ b)");
      bind builtin id
  | "EQUALITY" -> (
      let id, info = datatype () in
      if Array.length info.Core.constructors <> 1 then
        Session.fail e token
          "EQUALITY needs a datatype with exactly one constructor";
      match Builtin_datatypes.equality_problem e id info with
      | Some problem -> Session.fail e token problem
      | None ->
          bind builtin id;
          bind "REFL" info.constructors.(0))
  | "CUBEINTERVALUNIV" | "INTERVAL" | "IZERO" | "IONE" | "ISONE" | "PARTIAL"
  | "PARTIALP" | "SUB" ->
      Builtin_datatypes.interval_builtin e token builtin name
  | "IO" -> (
      (* Type checking never runs an action, so the postulate needs no
         behaviour here: binding it only records which one it is. Agda
         checks the name against [Set → Set] after inserting its hidden
         arguments, so a level-polymorphic postulate is accepted too. *)
      let set level = Core.Sort (Core.Universe level) in
      let monomorphic =
        Core.Pi
          ( Core.explicit "_",
            set (Core.Def Core.level_zero),
            set (Core.Def Core.level_zero) )
      in
      let polymorphic =
        Core.Pi
          ( { (Core.explicit "a") with Core.visibility = Core.Implicit },
            Core.Def Core.level_type,
            Core.Pi (Core.explicit "_", set (Core.Var 0), set (Core.Var 1)) )
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom ->
          if not (has_type id monomorphic || has_type id polymorphic) then
            Session.fail e token "IO needs a postulate of type Set → Set";
          bind builtin id
      | _ ->
          Session.fail e token
            "The argument to BUILTIN IO must be a postulated name")
  | "ITISONE" | "ISONE1" | "ISONE2" | "ISONEEMPTY" | "PATHP" | "SUBIN" ->
      Builtin_datatypes.cubical_postulate e token builtin name
  | "TRANSPPROOF" | "EQUIV" | "EQUIVFUN" | "EQUIVPROOF" -> (
      Builtin_signatures.require_embedded e token builtin
        (if builtin = "TRANSPPROOF" then "Agda.Builtin.Cubical.HCompU"
         else "Agda.Builtin.Cubical.Equiv");
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } ->
          bind builtin id;
          if builtin = "TRANSPPROOF" then core.Core.transp_proof <- true
      | _ -> Session.fail e token ("not in scope: " ^ name))
  | "PATH" -> (
      (* Agda.Builtin.Cubical.Path, embedded verbatim, defines [_≡_] as
         [PathP (λ i → A)]. *)
      if Options.cubical e.options = `None then
        Session.fail e token
          "the PATH builtin needs --cubical or --erased-cubical";
      if not (String.equal e.qualifier "Agda.Builtin.Cubical.Path") then
        Session.unsupported e token
          "a PATH builtin outside Agda.Builtin.Cubical.Path";
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } -> bind builtin id
      | _ -> Session.fail e token ("not in scope: " ^ name))
  | _ when List.mem_assoc builtin Reflection_builtins.reflection_data ->
      let id, info = datatype () in
      let shape = List.assoc builtin Reflection_builtins.reflection_data in
      let count =
        match shape with
        | Reflection_builtins.Wrapper _ -> 1
        | Reflection_builtins.Closed roles -> List.length roles
      in
      if info.Core.record || Array.length info.constructors <> count then
        Session.fail e token
          (Printf.sprintf "%s needs a datatype with exactly %d constructors"
             builtin count);
      (if not (Builtin_datatypes.builtin_module e) then
         match shape with
         | Reflection_builtins.Wrapper (_, annotation) ->
             Reflection_builtins.reflection_container e token builtin id info
               annotation
         | Reflection_builtins.Closed roles ->
             if not (info.defined && closed info id) then
               Session.fail e token (builtin ^ " needs a closed datatype in Set");
             let arities =
               Array.to_list info.constructors
               |> List.map (fun c -> (Session.constructor_of e c).Core.fields)
             in
             let expected =
               List.map (fun (_, fields) -> List.length fields) roles
             in
             if List.sort Int.compare arities <> List.sort Int.compare expected
             then
               Session.unsupported e token
                 (builtin ^ " has unexpected constructor arities"));
      bind builtin id
  | _ when List.mem_assoc builtin Reflection_builtins.reflection_roles -> (
      let parent, signature =
        List.assoc builtin Reflection_builtins.reflection_roles
      in
      let candidates =
        match Scope.find e.scope name with
        | Some { entity = Session.Constructors uses; _ } ->
            Session.constructor_ids uses
        | _ -> []
      in
      match
        List.filter
          (fun id ->
            Some (Session.constructor_of e id).Core.datatype
            = Session.builtin e parent)
          candidates
      with
      | [ id ] ->
          (match signature with
          | Some signature when not (Builtin_datatypes.builtin_module e) ->
              let info = Session.constructor_of e id in
              let fields =
                List.map
                  (Reflection_builtins.reflection_field e token builtin)
                  signature
              in
              if
                info.fields <> List.length fields
                || not
                     (has_type id
                        (List.fold_right arrow fields (Core.Def info.datatype)))
              then
                Session.fail e token
                  (builtin ^ " needs its declared constructor type")
          | _ -> ());
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a constructor of " ^ parent)
      )
  (* Nothing computes by these types, so any postulate in Set will do, as in
     Agda. *)
  | "QNAME" | "AGDAMETA" | "FLOAT" -> (
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom
             && has_type id set_zero ->
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate of type Set"))
  | _
    when builtin = "AGDATCM"
         || List.mem builtin Reflection_builtins.reflection_operations -> (
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom ->
          if
            not
              (has_type id
                 (Reflection_builtins.reflection_operation e token builtin))
          then
            Session.fail e token
              (builtin ^ " needs its type-checking monad signature");
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate"))
  | _ -> Session.unsupported e token ("builtin " ^ builtin)
