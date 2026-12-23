(* Blocks that contain only type signatures: [postulate], [primitive] and
   [variable]. *)

(* An embedded builtin module postulates what its BUILTIN pragmas then
   define, as Agda.Builtin.Coinduction does. *)
let forbid_postulates (e : Session.state) token =
  if
    Options.safe e.options
    && not (String.starts_with ~prefix:"<builtin>/" e.path)
  then Session.fail e token "postulates are not allowed with --safe"

(* Postulated instances, named or not, are registered as they are declared;
   a pragma may follow them. *)
let rec postulates (e : Session.state) (ctx : Session.ctx) mode declarations =
  let check (declaration : Parse.declaration) =
    let token = declaration.token in
    match declaration.decl with
    | Parse.Signature { names; type_; irrelevant; erasure; tactic; _ } ->
        let declared id =
          if mode = `Instance_block then
            e.instance_declared <- id :: e.instance_declared;
          if mode <> `Ordinary then
            Instances.register ~prefix:ctx.level e token id
        in
        Definitions.refuse_tactic e tactic;
        List.iter
          (fun name ->
            Definitions.declare_signature ~irrelevant
              ~erased:(Option.is_some erasure) ~declared e ctx ~postulate:true
              name type_)
          names
    | Parse.Block (Parse.Instance_block, members) ->
        let mode = if mode = `Ordinary then `Instance else mode in
        postulates e ctx mode members
    | Parse.Block (Parse.Private, members) ->
        let private_ = e.private_ in
        e.private_ <- true;
        postulates e ctx mode members;
        e.private_ <- private_
    | Parse.Pragma -> (
        match Declaration_warnings.pragma_words e token with
        | "POLARITY" :: _ ->
            Session.fail e token
              "A `postulate` block can only contain type signatures, possibly \
               under keywords `instance` and `private`"
        | _ -> Pragmas.pragma e ctx token)
    | _ -> Session.fail e token "only type signatures can be postulated"
  in
  List.iter check declarations

(* Later checks find some primitives by the role that they are bound to. *)
let bind_primitive (e : Session.state) token name id primitive =
  let bind role = Session.happened e (Interface.Bound (role, id)) in
  match primitive with
  | Term.Word_operation Term.Word_to_nat -> bind "WORD64TONAT"
  | Term.Float_operation (Term.Float_to_word _) -> bind "primFloatToWord64"
  | Term.Text_operation Term.Char_to_nat -> bind "CHARTONAT"
  | Term.Text_operation (Term.String_to_list _) -> bind "STRINGTOLIST"
  | Term.Text_operation (Term.String_from_list _) -> bind "STRINGFROMLIST"
  (* Negation names the connections it produces. *)
  | Term.Interval_min -> bind "primIMin"
  | Term.Interval_max -> bind "primIMax"
  | Term.Interval_negation _ -> bind "primINeg"
  | Term.Sub_out _ -> bind "primSubOut"
  | Term.Partial_union _ ->
      e.core.faces <- { e.core.faces with union = id };
      bind "primPOr"
  | Term.Kan (Term.Transport, _) ->
      e.core.faces <- { e.core.faces with transport = id };
      bind "primTransp"
  | Term.Kan (Term.Homogeneous_composition, names) ->
      e.core.faces <- { e.core.faces with hcomp = id };
      bind "primHComp";
      Pragmas.complete_composition e names ~composition:id
  | Term.Kan
      ( ( Term.Glue_universe _ | Term.Unglue_universe _ | Term.Face_forall
        | Term.Glue_type _ | Term.Glue _ | Term.Unglue _ ),
        _ ) ->
      Pragmas.bind_kan e token name id
  (* A property module finds the conversion it states
     the injectivity of by its name. *)
  | Term.Name_to_words -> bind name
  | Term.Unevaluated when name = "primMetaToNat" || name = "primComp" ->
      bind name
  | _ -> ()

let declare_primitive (e : Session.state) (ctx : Session.ctx) type_ token =
  let name = Session.text e token in
  Session.fresh e token name Session.Definition;
  let mark = Term.meta_count e.core in
  let type_ =
    (* Only the embedded Agda.Primitive.Cubical declares
       the Kan operations, and it leaves the sort of an
       unused interval binder to upstream's type. *)
    match Pragmas.kan_type e token name with
    | Some expected -> expected
    | None ->
        let type_, _, _ = Generalization.signature e ctx type_ in
        type_
  in
  Metas.finish_declaration e mark;
  let definition = Pragmas.primitive e token name (Session.eval e ctx type_) in
  let id = Session.add_function e ctx name type_ in
  (Term.global e.core id).definition <- definition;
  (match definition with
  | Term.Primitive primitive -> bind_primitive e token name id primitive
  | _ -> ());
  Session.declare e name (Session.global_entity id 0 0)

let primitives e (ctx : Session.ctx) token declarations =
  if ctx.level <> 0 then
    Session.unsupported e token
      "primitive declarations in a parameterized context";
  let check (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Signature
        {
          names;
          type_;
          irrelevant = false;
          visibility = Parse.Explicit;
          erasure = None;
          tactic = None;
        } ->
        List.iter (declare_primitive e ctx type_) names
    | _ ->
        Session.fail e declaration.token
          "only explicit relevant type signatures can declare primitives"
  in
  List.iter check declarations

(* A variable can go unused. Check the shared type before any of the names
   enter scope. Each later use still needs fresh parameters for its
   dependencies. *)
let check_generalizable_type (e : Session.state) ctx token type_ =
  let mark = Term.meta_count e.core in
  let term, _, _ = Generalization.signature ~variable:"_" e ctx type_ in
  (* Agda's computeGeneralization looks for fresh open sort
     metas. A type such as [I → Level] can be checked without
     creating any metas, even when the sorts differ. *)
  if
    Term.meta_count e.core > mark
    && Warnings.fatal (Options.warning_mode e.options) CantGeneralizeOverSorts
    && not (Declared_sorts.is_fixed e ctx type_ term)
  then Session.undecided e token CantGeneralizeOverSorts;
  Metas.finish_declaration e mark

let variables e ctx declarations =
  let check (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Signature { names; type_; visibility; irrelevant; erasure; tactic }
      ->
        Definitions.refuse_tactic e tactic;
        check_generalizable_type e ctx declaration.token type_;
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
        Session.fail e declaration.token
          "only type signatures can declare generalizable variables"
  in
  List.iter check declarations
