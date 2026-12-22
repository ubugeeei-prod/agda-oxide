(* Only the embedded equivalence proof supplies the extension used
   to compute a transport with a partial Glue endpoint. *)
let bind_kan (e : Session.state) token name id =
  Session.happened e (Interface.Bound (name, id));
  match e.core.universe_kit with
  | Some kit
    when name = "prim^unglue" && e.qualifier = "Agda.Builtin.Cubical.Glue" -> (
      let known = Builtin_signatures.cubical_id e token in
      let sigma = known "SIGMA" in
      match (Term.datatype_info e.core sigma).constructors with
      | [| pair |] ->
          let extension =
            Some
              {
                Term.unglue = id;
                sub_out = known "primSubOut";
                equiv_proof = known "EQUIVPROOF";
                sigma;
                pair;
              }
          in
          e.core.universe_kit <- Some { kit with extension }
      | _ -> Session.fail e token "prim^unglue needs the standard SIGMA shape")
  | _ -> ()

let bind_builtin e token builtin name =
  let module BuiltinData = Builtin_datatypes in
  let module Signatures = Builtin_signatures in
  let module Reflection = Reflection_builtins in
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
  let set_zero = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let arrow domain codomain = Term.Pi (Term.explicit "_", domain, codomain) in
  let has_type id expected =
    Unify.convertible core 0 (Term.global core id).Term.type_value
      (Eval.eval core [] expected)
  in
  let function_ kind =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Term.global core id).Term.definition with
        | Term.Function fn ->
            Signatures.verify_builtin e token kind id;
            bind builtin id;
            fn.Term.builtin <- Some kind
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
    if info.Term.record || Array.length info.constructors <> count then
      Session.fail e token
        (Printf.sprintf "%s needs exactly %s constructors" builtin
           (if count = 2 then "two" else string_of_int count));
    let constructors = Array.copy info.constructors in
    Array.stable_sort
      (fun left right ->
        Int.compare (Session.constructor_of e left).Term.fields
          (Session.constructor_of e right).Term.fields)
      constructors;
    (id, info, constructors)
  in
  let closed (info : Term.datatype) id =
    info.Term.parameters = 0 && info.indices = 0 && has_type id set_zero
  in
  (* Agda's inductiveCheck inspects the reduced head of a type
     synonym. Keep the original name for INTEGER. Its representation
     alone grants neither integer constructor a primitive role. *)
  let integer_alias () =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; prefix = 0; parameters = 0; _ }; _ }
      when (match Term.global core id with
           | {
            Term.definition =
              Term.Function { Term.tree = Some _; Term.builtin = None; _ };
            Term.sealed = false;
            _;
           } ->
               true
           | _ -> false)
           && has_type id set_zero -> (
        match Eval.force core (Eval.eval core [] (Term.Def id)) with
        | Term.VDef (data, spine) when not (Term.global core data).Term.sealed
          -> (
            match Session.datatype_of e data with
            | Some
                {
                  Term.defined = true;
                  Term.record = false;
                  Term.constructors = [| _; _ |];
                  Term.parameters;
                  Term.indices;
                  _;
                }
              when List.compare_length_with spine (parameters + indices) = 0
                   && List.for_all
                        (function Term.EApp _ -> true | Term.EProj _ -> false)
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
      BuiltinData.musical e token builtin name bind has_type
  | "SIZEUNIV" | "SIZE" | "SIZELT" | "SIZESUC" | "SIZEINF" | "SIZEMAX" ->
      BuiltinData.sized e token builtin name bind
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
      let nat = Term.Def id in
      if
        not (closed info id && has_type zero nat && has_type suc (arrow nat nat))
      then
        Session.fail e token
          "NATURAL needs zero and successor constructors of a datatype in Set";
      bind "NATURAL" id;
      bind "ZERO" zero;
      bind "SUC" suc;
      Term.bind_naturals core ~zero ~suc;
      Session.happened e (Interface.Naturals { zero; suc })
  | "NATPLUS" -> function_ Term.Nat_plus
  | "NATMINUS" -> function_ Term.Nat_minus
  | "NATTIMES" -> function_ Term.Nat_times
  | "NATEQUALS" -> function_ Term.Nat_equal
  | "NATLESS" -> function_ Term.Nat_less
  | "NATDIVSUCAUX" -> function_ Term.Nat_div_helper
  | "NATMODSUCAUX" -> function_ Term.Nat_mod_helper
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
            info.Term.parameters <> 0 || info.indices <> 0 || info.record
            || Array.length info.constructors <> 2
            || (not (has_type id set_zero))
            || not
                 (Array.for_all
                    (fun constructor ->
                      has_type constructor (arrow (Term.Def nat) (Term.Def id)))
                    info.constructors)
          then
            Session.fail e token "INTEGER needs two constructors from NATURAL";
          bind builtin id)
  | "INTEGERPOS" | "INTEGERNEGSUC" ->
      let id = constructor () in
      (match Session.builtin e "INTEGER" with
      | Some integer when (Session.constructor_of e id).Term.datatype = integer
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
        if builtin = "WORD64" then Term.Word_type
        else
          Term.Text_type
            (if builtin = "CHAR" then Term.Character_type else Term.String_type)
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } -> (
          match Eval.force core (Eval.eval core [] (Term.Def id)) with
          | Term.VDef (id, [])
            when (Term.global core id).Term.definition
                 = Term.Primitive primitive ->
              bind builtin id
          | _ when (Term.global core id).Term.definition = Term.Axiom ->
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
               (fun constructor -> has_type constructor (Term.Def id))
               constructors)
      then
        Session.fail e token
          "BOOL needs exactly two constant constructors in Set";
      bind builtin id
  | "TRUE" | "FALSE" ->
      let id = constructor () in
      let other = if builtin = "TRUE" then "FALSE" else "TRUE" in
      (match Session.builtin e "BOOL" with
      | Some bool when (Session.constructor_of e id).Term.datatype = bool -> ()
      | _ -> Session.fail e token (builtin ^ " needs a constructor of BOOL"));
      if Session.builtin e other = Some id then
        Session.fail e token "TRUE and FALSE need different constructors";
      bind builtin id;
      let value = builtin = "TRUE" in
      Term.bind_boolean core ~value id;
      Session.happened e (Interface.Boolean { value; constructor = id })
  | "LIST" ->
      let id, info, constructors = data 2 in
      let element = Term.Var 0 in
      if
        not
          (BuiltinData.element_container e id info constructors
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
          (BuiltinData.element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow (Term.Var 0) (applied 1));
             ])
      then
        Session.fail e token
          "MAYBE needs nothing : Maybe A and just : A → Maybe A for Maybe {a} \
           (A : Set a) : Set a or Maybe (A : Set) : Set";
      bind builtin id
  | "UNIT" ->
      let id, info = datatype () in
      (match info.Term.constructors with
      | [| unit |]
        when info.record && closed info id
             && (Session.constructor_of e unit).Term.fields = 0 ->
          ()
      | _ ->
          Session.fail e token "UNIT needs a record type in Set with no fields");
      bind builtin id
  | "SIGMA" ->
      let id, info = datatype () in
      let hidden name domain body =
        Term.Pi
          ( { (Term.explicit name) with Term.visibility = Term.Implicit },
            domain,
            body )
      in
      let level = Term.Def Term.level_type in
      let set index = Term.Sort (Term.Universe (Term.Var index)) in
      let sigma_type =
        hidden "a" level
          (hidden "b" level
             (Term.Pi
                ( Term.explicit "A",
                  set 1,
                  Term.Pi
                    ( Term.explicit "B",
                      arrow (Term.Var 0) (set 2),
                      Term.Sort
                        (Term.Universe
                           (Term.App
                              ( Term.App (Term.Def Term.level_max, Term.Var 3),
                                Term.Var 2 ))) ) )))
      in
      (* The fields must be the pair that [primStringUncons] builds. *)
      let pair_type id =
        let sigma =
          List.fold_left
            (fun fn index -> Term.App (fn, Term.Var index))
            (Term.Def id) [ 5; 4; 3; 2 ]
        in
        hidden "a" level
          (hidden "b" level
             (hidden "A" (set 1)
                (hidden "B"
                   (arrow (Term.Var 0) (set 2))
                   (Term.Pi
                      ( Term.explicit "x",
                        Term.Var 1,
                        arrow (Term.App (Term.Var 1, Term.Var 0)) sigma )))))
      in
      (match info.Term.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Session.constructor_of e pair).Term.fields = 2
             && has_type id sigma_type
             && has_type pair (pair_type id) ->
          ()
      | _ ->
          Session.fail e token
            "SIGMA needs a record type with two fields of type {a b : Level} \
             (A : Set a) → (A → Set b) → Set (a ⊔ b)");
      bind builtin id
  | "EQUALITY" -> (
      let id, info = datatype () in
      if Array.length info.Term.constructors <> 1 then
        Session.fail e token
          "EQUALITY needs a datatype with exactly one constructor";
      match BuiltinData.equality_problem e id info with
      | Some problem -> Session.fail e token problem
      | None ->
          bind builtin id;
          bind "REFL" info.constructors.(0))
  | "CUBEINTERVALUNIV" | "INTERVAL" | "IZERO" | "IONE" | "ISONE" | "PARTIAL"
  | "PARTIALP" | "SUB" ->
      BuiltinData.interval_builtin e token builtin name
  | "IO" -> (
      (* Type checking never runs an action, so the postulate needs no
         behaviour here: binding it only records which one it is. Agda
         checks the name against [Set → Set] after inserting its hidden
         arguments, so a level-polymorphic postulate is accepted too. *)
      let set level = Term.Sort (Term.Universe level) in
      let monomorphic =
        Term.Pi
          ( Term.explicit "_",
            set (Term.Def Term.level_zero),
            set (Term.Def Term.level_zero) )
      in
      let polymorphic =
        Term.Pi
          ( { (Term.explicit "a") with Term.visibility = Term.Implicit },
            Term.Def Term.level_type,
            Term.Pi (Term.explicit "_", set (Term.Var 0), set (Term.Var 1)) )
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Term.global core id).Term.definition = Term.Axiom ->
          if not (has_type id monomorphic || has_type id polymorphic) then
            Session.fail e token "IO needs a postulate of type Set → Set";
          bind builtin id
      | _ ->
          Session.fail e token
            "The argument to BUILTIN IO must be a postulated name")
  | "ITISONE" | "ISONE1" | "ISONE2" | "ISONEEMPTY" | "PATHP" | "SUBIN" ->
      BuiltinData.cubical_postulate e token builtin name
  | "TRANSPPROOF" | "EQUIV" | "EQUIVFUN" | "EQUIVPROOF" ->
      let owner =
        if builtin = "TRANSPPROOF" then "Agda.Builtin.Cubical.HCompU"
        else "Agda.Builtin.Cubical.Equiv"
      in
      let id =
        match Scope.find e.scope name with
        | Some { entity = Session.Global { id; prefix = 0; _ }; _ } -> id
        | Some { entity = Session.Global _; _ } ->
            Session.fail e token
              "The BUILTIN pragma cannot appear inside a bound context"
        | _ -> Session.fail e token ("not in scope: " ^ name)
      in
      if String.equal e.qualifier owner then
        Signatures.require_embedded e token builtin owner
      else (
        if Options.cubical e.options = `None then
          Session.fail e token (builtin ^ " requires cubical mode");
        let required =
          match builtin with
          | "EQUIV" -> Signatures.equivalence_type e token `Relation
          | "EQUIVFUN" -> Signatures.equivalence_type e token `Forward
          | "EQUIVPROOF" -> Signatures.equivalence_type e token `Proof
          | _ -> Signatures.transport_proof_type e token
        in
        let matches =
          if builtin = "EQUIVFUN" && Session.Ids.mem e.session.fields id then
            Signatures.equivalence_projection e id required
          else has_type id required
        in
        if not matches then
          Session.fail e token
            (builtin ^ " does not have the type of the builtin");
        match (Term.global core id).definition with
        | Term.Function { tree = Some _; _ }
          when not
                 (Session.Ids.mem e.session.irrelevant id
                 || Session.Ids.mem e.session.erased id) ->
            ()
        | _ -> Session.fail e token (builtin ^ " needs a checked function"));
      bind builtin id;
      if builtin = "TRANSPPROOF" then (
        core.Term.transp_proof <- true;
        if String.equal e.qualifier owner then
          let known = Signatures.cubical_id e token in
          let sigma = Term.datatype_info core (known "SIGMA") in
          match sigma.Term.projections with
          | [| fibre_point; fibre_path |] ->
              core.universe_kit <-
                Some
                  {
                    Term.witness = id;
                    unglue_u = known "prim^unglueU";
                    sub_in = known "SUBIN";
                    fibre_point;
                    fibre_path;
                    extension = None;
                  }
          | _ ->
              Session.fail e token "transpProof needs the standard SIGMA shape")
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
  | _ when List.mem_assoc builtin Reflection.reflection_data ->
      let id, info = datatype () in
      let shape = List.assoc builtin Reflection.reflection_data in
      let count =
        match shape with
        | Reflection.Wrapper _ -> 1
        | Reflection.Closed roles -> List.length roles
      in
      if info.Term.record || Array.length info.constructors <> count then
        Session.fail e token
          (Printf.sprintf "%s needs a datatype with exactly %d constructors"
             builtin count);
      (if not (BuiltinData.builtin_module e) then
         match shape with
         | Reflection.Wrapper (_, annotation) ->
             Reflection.reflection_container e token builtin id info annotation
         | Reflection.Closed roles ->
             if not (info.defined && closed info id) then
               Session.fail e token (builtin ^ " needs a closed datatype in Set");
             let arities =
               Array.to_list info.constructors
               |> List.map (fun c -> (Session.constructor_of e c).Term.fields)
             in
             let expected =
               List.map (fun (_, fields) -> List.length fields) roles
             in
             if List.sort Int.compare arities <> List.sort Int.compare expected
             then
               Session.unsupported e token
                 (builtin ^ " has unexpected constructor arities"));
      bind builtin id
  | _ when List.mem_assoc builtin Reflection.reflection_roles -> (
      let parent, signature = List.assoc builtin Reflection.reflection_roles in
      let candidates =
        match Scope.find e.scope name with
        | Some { entity = Session.Constructors uses; _ } ->
            Session.constructor_ids uses
        | _ -> []
      in
      match
        List.filter
          (fun id ->
            Some (Session.constructor_of e id).Term.datatype
            = Session.builtin e parent)
          candidates
      with
      | [ id ] ->
          (match signature with
          | Some signature when not (BuiltinData.builtin_module e) ->
              let info = Session.constructor_of e id in
              let fields =
                List.map (Reflection.reflection_field e token builtin) signature
              in
              if
                info.fields <> List.length fields
                || not
                     (has_type id
                        (List.fold_right arrow fields (Term.Def info.datatype)))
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
        when (Term.global core id).Term.definition = Term.Axiom
             && has_type id set_zero ->
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate of type Set"))
  | _
    when builtin = "AGDATCM"
         || List.mem builtin Reflection.reflection_operations -> (
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Term.global core id).Term.definition = Term.Axiom ->
          if not (has_type id (Reflection.reflection_operation e token builtin))
          then
            Session.fail e token
              (builtin ^ " needs its type-checking monad signature");
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate"))
  | _ -> Session.unsupported e token ("builtin " ^ builtin)
