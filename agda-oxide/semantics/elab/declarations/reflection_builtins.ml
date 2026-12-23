(* The field types of Agda.Builtin.Reflection. Resolve names at the role
   pragma, after the mutually recursive datatypes have been bound. *)
type field =
  | Builtin of string
  | Container of string * field
  | Pair of field * field

type shape = Wrapper of string * string | Closed of (string * field list) list

let data =
  let enum names = Closed (List.map (fun name -> (name, [])) names) in
  let list t = Container ("LIST", t) and arg t = Container ("ARG", t) in
  let nat = Builtin "NATURAL"
  and name = Builtin "QNAME"
  and meta = Builtin "AGDAMETA" in
  let term = Builtin "AGDATERM" and pattern = Builtin "AGDAPATTERN" in
  let clause = Builtin "AGDACLAUSE" and literal = Builtin "AGDALITERAL" in
  let arguments = list (arg term) and abstraction = Container ("ABS", term) in
  let telescope = list (Pair (Builtin "STRING", arg term)) in
  let patterns = list (arg pattern) in
  let blockers = list (Builtin "AGDABLOCKER") in
  [
    ("ASSOC", enum [ "ASSOCLEFT"; "ASSOCRIGHT"; "ASSOCNON" ]);
    ( "PRECEDENCE",
      Closed [ ("PRECRELATED", [ Builtin "FLOAT" ]); ("PRECUNRELATED", []) ] );
    ( "FIXITY",
      Closed [ ("FIXITYFIXITY", [ Builtin "ASSOC"; Builtin "PRECEDENCE" ]) ] );
    ("HIDING", enum [ "VISIBLE"; "HIDDEN"; "INSTANCE" ]);
    ("RELEVANCE", enum [ "RELEVANT"; "IRRELEVANT" ]);
    ("QUANTITY", enum [ "QUANTITY-0"; "QUANTITY-ω" ]);
    ( "MODALITY",
      Closed
        [
          ("MODALITY-CONSTRUCTOR", [ Builtin "RELEVANCE"; Builtin "QUANTITY" ]);
        ] );
    ( "ARGINFO",
      Closed [ ("ARGARGINFO", [ Builtin "HIDING"; Builtin "MODALITY" ]) ] );
    ("ARG", Wrapper ("ARGARG", "ARGINFO"));
    ( "AGDABLOCKER",
      Closed
        [
          ("AGDABLOCKERANY", [ blockers ]);
          ("AGDABLOCKERALL", [ blockers ]);
          ("AGDABLOCKERMETA", [ meta ]);
        ] );
    ("ABS", Wrapper ("ABSABS", "STRING"));
    ( "AGDALITERAL",
      Closed
        [
          ("AGDALITNAT", [ nat ]);
          ("AGDALITWORD64", [ Builtin "WORD64" ]);
          ("AGDALITFLOAT", [ Builtin "FLOAT" ]);
          ("AGDALITCHAR", [ Builtin "CHAR" ]);
          ("AGDALITSTRING", [ Builtin "STRING" ]);
          ("AGDALITQNAME", [ name ]);
          ("AGDALITMETA", [ meta ]);
        ] );
    ( "AGDATERM",
      Closed
        [
          ("AGDATERMVAR", [ nat; arguments ]);
          ("AGDATERMCON", [ name; arguments ]);
          ("AGDATERMDEF", [ name; arguments ]);
          ("AGDATERMMETA", [ meta; arguments ]);
          ("AGDATERMLAM", [ Builtin "HIDING"; abstraction ]);
          ("AGDATERMEXTLAM", [ list clause; arguments ]);
          ("AGDATERMPI", [ arg term; abstraction ]);
          ("AGDATERMSORT", [ Builtin "AGDASORT" ]);
          ("AGDATERMLIT", [ literal ]);
          ("AGDATERMUNSUPPORTED", []);
        ] );
    ( "AGDASORT",
      Closed
        [
          ("AGDASORTSET", [ term ]);
          ("AGDASORTLIT", [ nat ]);
          ("AGDASORTPROP", [ term ]);
          ("AGDASORTPROPLIT", [ nat ]);
          ("AGDASORTINF", [ nat ]);
          ("AGDASORTUNSUPPORTED", []);
        ] );
    ( "AGDAPATTERN",
      Closed
        [
          ("AGDAPATCON", [ name; patterns ]);
          ("AGDAPATDOT", [ term ]);
          ("AGDAPATVAR", [ nat ]);
          ("AGDAPATLIT", [ literal ]);
          ("AGDAPATPROJ", [ name ]);
          ("AGDAPATABSURD", [ nat ]);
        ] );
    ( "AGDACLAUSE",
      Closed
        [
          ("AGDACLAUSECLAUSE", [ telescope; patterns; term ]);
          ("AGDACLAUSEABSURD", [ telescope; patterns ]);
        ] );
    ( "AGDADEFINITION",
      Closed
        [
          ("AGDADEFINITIONFUNDEF", [ list clause ]);
          ("AGDADEFINITIONDATADEF", [ nat; list name ]);
          ("AGDADEFINITIONRECORDDEF", [ name; list (arg name) ]);
          ("AGDADEFINITIONDATACONSTRUCTOR", [ name; Builtin "QUANTITY" ]);
          ("AGDADEFINITIONPOSTULATE", []);
          ("AGDADEFINITIONPRIMITIVE", []);
        ] );
    ( "AGDAERRORPART",
      Closed
        [
          ("AGDAERRORPARTSTRING", [ Builtin "STRING" ]);
          ("AGDAERRORPARTTERM", [ term ]);
          ("AGDAERRORPARTPATT", [ pattern ]);
          ("AGDAERRORPARTNAME", [ name ]);
        ] );
  ]

(* A wrapper's only constructor is checked with its parameter telescope
   when binding the parent. *)
let roles =
  List.concat_map
    (function
      | parent, Wrapper (role, _) -> [ (role, (parent, None)) ]
      | parent, Closed roles ->
          List.map (fun (role, fields) -> (role, (parent, Some fields))) roles)
    data

(* The postulated operations of the TC monad that Agda 2.8.0 declares. *)
let operations =
  [
    "AGDATCMRETURN";
    "AGDATCMBIND";
    "AGDATCMUNIFY";
    "AGDATCMTYPEERROR";
    "AGDATCMINFERTYPE";
    "AGDATCMCHECKTYPE";
    "AGDATCMNORMALISE";
    "AGDATCMREDUCE";
    "AGDATCMCATCHERROR";
    "AGDATCMQUOTETERM";
    "AGDATCMUNQUOTETERM";
    "AGDATCMQUOTEOMEGATERM";
    "AGDATCMGETCONTEXT";
    "AGDATCMEXTENDCONTEXT";
    "AGDATCMINCONTEXT";
    "AGDATCMFRESHNAME";
    "AGDATCMDECLAREDEF";
    "AGDATCMDECLAREPOSTULATE";
    "AGDATCMDECLAREDATA";
    "AGDATCMDEFINEDATA";
    "AGDATCMDEFINEFUN";
    "AGDATCMGETTYPE";
    "AGDATCMGETDEFINITION";
    "AGDATCMBLOCK";
    "AGDATCMCOMMIT";
    "AGDATCMISMACRO";
    "AGDATCMPRAGMAFOREIGN";
    "AGDATCMPRAGMACOMPILE";
    "AGDATCMWITHNORMALISATION";
    "AGDATCMWITHRECONSTRUCTED";
    "AGDATCMWITHEXPANDLAST";
    "AGDATCMWITHREDUCEDEFS";
    "AGDATCMASKNORMALISATION";
    "AGDATCMASKRECONSTRUCTED";
    "AGDATCMASKEXPANDLAST";
    "AGDATCMASKREDUCEDEFS";
    "AGDATCMFORMATERRORPARTS";
    "AGDATCMDEBUGPRINT";
    "AGDATCMNOCONSTRAINTS";
    "AGDATCMWORKONTYPES";
    "AGDATCMRUNSPECULATIVE";
    "AGDATCMGETINSTANCES";
    "AGDATCMSOLVEINSTANCES";
    "AGDATCMCHECKFROMSTRING";
    "AGDATCMEXEC";
  ]

(* The type of a constructor field, at level zero. *)
let rec field_type (request : Builtin_request.t) field =
  let zero = Signature_terms.zero in
  let known role =
    match Session.builtin request.state role with
    | Some id -> id
    | None -> Builtin_request.fail request (request.builtin ^ " needs " ^ role)
  in
  match field with
  | Builtin role -> Term.Def (known role)
  | Container (role, item) ->
      let id = known role in
      (* LIST also admits a monomorphic declaration. *)
      let monomorphic =
        (Term.datatype_info request.state.core id).Term.parameters = 1
      in
      let levels = if monomorphic then [] else [ zero ] in
      Signature_terms.apply (Term.Def id) (levels @ [ field_type request item ])
  | Pair (left, right) ->
      let sigma = Term.Def (known "SIGMA") in
      Signature_terms.product sigma (field_type request left)
        (field_type request right)

(* A TC postulate fixes both the universe arguments consumed by the
   interpreter and the type of its result. Check the whole signature,
   including for operations that cannot yet be executed. *)
let operation_type (request : Builtin_request.t) =
  let var, set, level, zero = Signature_terms.(var, set, level, zero) in
  let arrow = Signature_terms.arrow in
  let hidden domain body = Signature_terms.implicit "_" domain body in
  let field = field_type request in
  let list t = Container ("LIST", t) and arg t = Container ("ARG", t) in
  let nat = Builtin "NATURAL" and name = Builtin "QNAME" in
  let term = Builtin "AGDATERM" and unit = Builtin "UNIT" in
  let bool = Builtin "BOOL" and string = Builtin "STRING" in
  let errors = list (Builtin "AGDAERRORPART") in
  let telescope = list (Pair (string, arg term)) in
  let reduce_defs = Pair (bool, list name) in
  let args fields body =
    List.fold_right (fun item body -> arrow (field item) body) fields body
  in
  let tc level type_ =
    Signature_terms.apply (field (Builtin "AGDATCM")) [ level; type_ ]
  in
  let plain fields result = args fields (tc zero (field result)) in
  (* Under {a : Level} {A : Set a} and [n] further binders. *)
  let poly body = hidden level @@ hidden (set (var 0)) @@ body in
  let action n = tc (var (n + 1)) (var n) in
  let under fields =
    let n = List.length fields in
    poly (args fields (arrow (action n) (action (n + 1))))
  in
  match request.builtin with
  | "AGDATCM" -> hidden level @@ arrow (set (var 0)) @@ set (var 1)
  | "AGDATCMRETURN" -> poly (arrow (var 0) (action 1))
  | "AGDATCMBIND" ->
      (* {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B *)
      let result = tc (var 4) (var 2) in
      let continuation = arrow (var 2) result in
      hidden level @@ hidden level
      @@ hidden (set (var 1))
      @@ hidden (set (var 1))
      @@ arrow (tc (var 3) (var 1))
      @@ arrow continuation result
  | "AGDATCMUNIFY" -> plain [ term; term ] unit
  | "AGDATCMTYPEERROR" -> poly (arrow (field errors) (action 1))
  | "AGDATCMINFERTYPE" | "AGDATCMNORMALISE" | "AGDATCMREDUCE" ->
      plain [ term ] term
  | "AGDATCMCHECKTYPE" -> plain [ term; term ] term
  | "AGDATCMCATCHERROR" -> poly (arrow (action 0) (arrow (action 1) (action 2)))
  | "AGDATCMQUOTETERM" -> poly (arrow (var 0) (plain [] term))
  | "AGDATCMUNQUOTETERM" -> poly (arrow (field term) (action 1))
  | "AGDATCMQUOTEOMEGATERM" ->
      hidden (Term.Sort (Term.Omega 0)) (arrow (var 0) (plain [] term))
  | "AGDATCMGETCONTEXT" -> plain [] telescope
  | "AGDATCMEXTENDCONTEXT" -> under [ string; arg term ]
  | "AGDATCMINCONTEXT" -> under [ telescope ]
  | "AGDATCMFRESHNAME" -> plain [ string ] name
  | "AGDATCMDECLAREDEF" | "AGDATCMDECLAREPOSTULATE" ->
      plain [ arg name; term ] unit
  | "AGDATCMDECLAREDATA" -> plain [ name; nat; term ] unit
  | "AGDATCMDEFINEDATA" ->
      plain [ name; list (Pair (name, Pair (Builtin "QUANTITY", term))) ] unit
  | "AGDATCMDEFINEFUN" -> plain [ name; list (Builtin "AGDACLAUSE") ] unit
  | "AGDATCMGETTYPE" -> plain [ name ] term
  | "AGDATCMGETDEFINITION" -> plain [ name ] (Builtin "AGDADEFINITION")
  | "AGDATCMBLOCK" -> poly (arrow (field (Builtin "AGDABLOCKER")) (action 1))
  | "AGDATCMCOMMIT" | "AGDATCMSOLVEINSTANCES" -> plain [] unit
  | "AGDATCMISMACRO" -> plain [ name ] bool
  | "AGDATCMPRAGMAFOREIGN" -> plain [ string; string ] unit
  | "AGDATCMPRAGMACOMPILE" -> plain [ string; name; string ] unit
  | "AGDATCMWITHNORMALISATION" | "AGDATCMWITHRECONSTRUCTED"
  | "AGDATCMWITHEXPANDLAST" ->
      under [ bool ]
  | "AGDATCMWITHREDUCEDEFS" -> under [ reduce_defs ]
  | "AGDATCMASKNORMALISATION" | "AGDATCMASKRECONSTRUCTED"
  | "AGDATCMASKEXPANDLAST" ->
      plain [] bool
  | "AGDATCMASKREDUCEDEFS" -> plain [] reduce_defs
  | "AGDATCMFORMATERRORPARTS" -> plain [ errors ] string
  | "AGDATCMDEBUGPRINT" -> plain [ string; nat; errors ] unit
  | "AGDATCMNOCONSTRAINTS" | "AGDATCMWORKONTYPES" -> under []
  | "AGDATCMRUNSPECULATIVE" ->
      let pair =
        Signature_terms.(
          apply (field (Builtin "SIGMA"))
            [ var 1; zero; var 0; constant (field bool) ])
      in
      poly (arrow (tc (var 1) pair) (action 1))
  | "AGDATCMGETINSTANCES" -> plain [ Builtin "AGDAMETA" ] (list term)
  | "AGDATCMCHECKFROMSTRING" -> plain [ string; term ] term
  | "AGDATCMEXEC" ->
      plain [ string; list string; string ] (Pair (nat, Pair (string, string)))
  | builtin ->
      Session.unsupported request.state request.token ("builtin " ^ builtin)

(* Reflected arguments and abstractions store one closed annotation before
   the payload. The constructor quantifies both parameters implicitly. *)
let require_wrapper request id (info : Term.datatype) annotation =
  let payload = Term.Var 1 in
  let constructor applied =
    Signature_terms.arrow (field_type request (Builtin annotation))
    @@ Signature_terms.arrow payload
    @@ applied 2
  in
  let standard =
    info.defined && info.parameters = 2
    && Builtin_datatypes.element_container request id info info.constructors
         [ constructor ]
  in
  if not standard then
    Builtin_request.fail request
      (Printf.sprintf "%s needs a universe-polymorphic wrapper with a %s field"
         request.builtin annotation)

let require_closed (request : Builtin_request.t) id (info : Term.datatype) roles
    =
  let sorted = List.sort Int.compare in
  let expected = List.map (fun (_, fields) -> List.length fields) roles in
  let actual =
    Array.to_list info.constructors
    |> List.map (Builtin_datatypes.constructor_fields request)
  in
  if not (info.defined && Builtin_request.closed_in_set request id info) then
    Builtin_request.fail request
      (request.builtin ^ " needs a closed datatype in Set");
  if sorted actual <> sorted expected then
    Session.unsupported request.state request.token
      (request.builtin ^ " has unexpected constructor arities")

(* The embedded builtin modules declare every type and role verbatim. *)
let embedded (request : Builtin_request.t) =
  Builtin_request.in_embedded_module request.state

let bind_data request shape =
  let id, info = Builtin_request.datatype request in
  let count =
    match shape with Wrapper _ -> 1 | Closed roles -> List.length roles
  in
  if info.Term.record || Array.length info.constructors <> count then
    Builtin_request.fail request
      (Printf.sprintf "%s needs a datatype with exactly %d constructors"
         request.builtin count);
  (if not (embedded request) then
     match shape with
     | Wrapper (_, annotation) -> require_wrapper request id info annotation
     | Closed roles -> require_closed request id info roles);
  Builtin_request.bind request id

(* A constructor of [parent] takes this role. The scope may offer several
   constructors of the same name. *)
let bind_role (request : Builtin_request.t) (parent, fields) =
  let e = request.state in
  let data = Session.builtin e parent in
  let candidates =
    match Builtin_request.entity request with
    | Some (Session.Constructors uses) -> Session.constructor_ids uses
    | _ -> []
  in
  let owned id = Some (Session.constructor_of e id).Term.datatype = data in
  match List.filter owned candidates with
  | [ id ] ->
      let has_fields fields =
        let info = Session.constructor_of e id in
        let domains = List.map (field_type request) fields in
        info.fields = List.length fields
        && Builtin_request.has_type request id
             (List.fold_right Signature_terms.arrow domains
                (Term.Def info.datatype))
      in
      (match fields with
      | Some fields when not (embedded request || has_fields fields) ->
          Builtin_request.fail request
            (request.builtin ^ " needs its declared constructor type")
      | _ -> ());
      Builtin_request.bind request id
  | _ ->
      Builtin_request.fail request
        (request.builtin ^ " needs a constructor of " ^ parent)

let bind_operation request =
  let id =
    Builtin_request.postulate request
      ~otherwise:(request.builtin ^ " needs a postulate")
  in
  if not (Builtin_request.has_type request id (operation_type request)) then
    Builtin_request.fail request
      (request.builtin ^ " needs its type-checking monad signature");
  Builtin_request.bind request id

let is_operation builtin =
  String.equal builtin "AGDATCM" || List.mem builtin operations
