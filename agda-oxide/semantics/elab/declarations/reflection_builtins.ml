(* The field types of Agda.Builtin.Reflection. Resolve names at the role
   pragma, after the mutually recursive datatypes have been bound. *)
type reflection_field =
  | Builtin of string
  | Container of string * reflection_field
  | Pair of reflection_field * reflection_field

type reflection_shape =
  | Wrapper of string * string
  | Closed of (string * reflection_field list) list

let reflection_data =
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
let reflection_roles =
  List.concat_map
    (function
      | parent, Wrapper (role, _) -> [ (role, (parent, None)) ]
      | parent, Closed roles ->
          List.map (fun (role, fields) -> (role, (parent, Some fields))) roles)
    reflection_data

(* The postulated operations of the TC monad that Agda 2.8.0 declares. *)
let reflection_operations =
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

(* Reflected arguments and abstractions store one closed annotation before
   the payload. The constructor quantifies both parameters implicitly. *)
let reflection_container e token builtin id (info : Term.datatype) annotation =
  let field =
    match Session.builtin e annotation with
    | Some id -> Term.Def id
    | None -> Session.fail e token (builtin ^ " needs " ^ annotation)
  in
  let arrow domain body = Term.Pi (Term.explicit "_", domain, body) in
  if
    not
      (info.defined && info.parameters = 2
      && Builtin_datatypes.element_container e id info info.constructors
           [ (fun applied -> arrow field (arrow (Term.Var 1) (applied 2))) ])
  then
    Session.fail e token
      (builtin ^ " needs a universe-polymorphic wrapper with a " ^ annotation
     ^ " field")

let reflection_field e token builtin field =
  let known name =
    match Session.builtin e name with
    | Some id -> id
    | None -> Session.fail e token (builtin ^ " needs " ^ name)
  in
  let zero = Term.Def Term.level_zero in
  let rec resolve = function
    | Builtin name -> Term.Def (known name)
    | Container (name, item) ->
        let id = known name in
        (* LIST also admits a monomorphic declaration. *)
        let head =
          if (Term.datatype_info e.Session.core id).Term.parameters = 1 then
            Term.Def id
          else Term.App (Term.Def id, zero)
        in
        Term.App (head, resolve item)
    | Pair (left, right) ->
        let sigma =
          Term.App (Term.App (Term.Def (known "SIGMA"), zero), zero)
        in
        Term.App
          ( Term.App (sigma, resolve left),
            Term.Lam (Term.explicit "_", resolve right) )
  in
  resolve field

(* A TC postulate fixes both the universe arguments consumed by the
   interpreter and the type of its result. Check the whole signature,
   including for operations that cannot yet be executed. *)
let reflection_operation e token builtin =
  let field = reflection_field e token builtin in
  let list t = Container ("LIST", t) and arg t = Container ("ARG", t) in
  let nat = Builtin "NATURAL" and name = Builtin "QNAME" in
  let term = Builtin "AGDATERM" and unit = Builtin "UNIT" in
  let bool = Builtin "BOOL" and string = Builtin "STRING" in
  let errors = list (Builtin "AGDAERRORPART") in
  let telescope = list (Pair (string, arg term)) in
  let reduce_defs = Pair (bool, list name) in
  let level = Term.Def Term.level_type and zero = Term.Def Term.level_zero in
  let var n = Term.Var n in
  let set n = Term.Sort (Term.Universe (var n)) in
  let hidden domain body =
    Term.Pi
      ( { (Term.explicit "_") with Term.visibility = Term.Implicit },
        domain,
        body )
  in
  let arrow domain body = Term.Pi (Term.explicit "_", domain, body) in
  let args fields body =
    List.fold_right (fun item body -> arrow (field item) body) fields body
  in
  let tc l a = Term.App (Term.App (field (Builtin "AGDATCM"), l), a) in
  let plain fields result = args fields (tc zero (field result)) in
  (* Under {a : Level} {A : Set a} and [n] further binders. *)
  let poly body = hidden level (hidden (set 0) body) in
  let action n = tc (var (n + 1)) (var n) in
  let under fields =
    let n = List.length fields in
    poly (args fields (arrow (action n) (action (n + 1))))
  in
  match builtin with
  | "AGDATCM" -> hidden level (arrow (set 0) (set 1))
  | "AGDATCMRETURN" -> poly (arrow (var 0) (action 1))
  | "AGDATCMBIND" ->
      (* {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B *)
      let result = tc (var 4) (var 2) in
      let continuation = arrow (var 2) result in
      hidden level
        (hidden level
           (hidden (set 1)
              (hidden (set 1)
                 (arrow (tc (var 3) (var 1)) (arrow continuation result)))))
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
      let sigma = Term.App (Term.App (field (Builtin "SIGMA"), var 1), zero) in
      let pair =
        Term.App
          (Term.App (sigma, var 0), Term.Lam (Term.explicit "_", field bool))
      in
      poly (arrow (tc (var 1) pair) (action 1))
  | "AGDATCMGETINSTANCES" -> plain [ Builtin "AGDAMETA" ] (list term)
  | "AGDATCMCHECKFROMSTRING" -> plain [ string; term ] term
  | "AGDATCMEXEC" ->
      plain [ string; list string; string ] (Pair (nat, Pair (string, string)))
  | _ -> Session.unsupported e token ("builtin " ^ builtin)
