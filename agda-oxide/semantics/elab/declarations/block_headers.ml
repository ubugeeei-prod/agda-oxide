(* Declare the signatures and datatype headers of a mutual block before its
   bodies, which may use a name whose signature comes later. *)

(* As in Agda's [mkOldMutual], a module or a nested mutual block in a
   mutual block is refused: its position would be confusing. *)
let rec refuse_nested (e : Session.state) (declaration : Parse.declaration) =
  let fail message = Session.fail e declaration.token message in
  match declaration.decl with
  | Parse.Module _ ->
      fail "module definitions in mutual blocks are not supported"
  | Parse.Block ((Parse.Mutual | Parse.Interleaved), _) ->
      fail "mutual blocks in mutual blocks are not supported"
  | Parse.Block (_, inner) -> List.iter (refuse_nested e) inner
  | _ -> ()

let is_signature (declaration : Parse.declaration) =
  match declaration.decl with Parse.Signature _ -> true | _ -> false

(* The name that a bare definition [name = value] defines. *)
let bare_definition (clause : Parse.clause) =
  match clause with
  | {
   lhs = { form = Parse.Ident; first; last };
   rhs = Some _;
   where_ = None;
   withs = [];
   rewrites = [];
   using_ = [];
   with_patterns = [];
   catchall = None;
   _;
  }
    when first = last ->
      Some first
  | _ -> None

(* Agda gives a bare definition an inferred signature in an old
   mutual block. Earlier bodies can then constrain its type. *)
let declare_inferred (e : Session.state) ctx clause =
  match bare_definition clause with
  | Some name
    when e.sealing = Session.Transparent
         && Option.is_none (Scope.find e.scope (Session.text e name)) ->
      Definitions.declare_signature e ctx ~postulate:false name
        { Parse.first = name; last = name; form = Parse.Underscore }
  | _ -> ()

let declare_datatype (e : Session.state) ctx token ~is_record ~erasure name
    params signature =
  let id =
    Session.erased_position e (Option.is_some erasure) (fun () ->
        Datatypes.data_header ~is_record e ctx token name params signature)
  in
  e.headers <- id :: e.headers

(* Declare what [inner] announces with [declare], in source order, and return
   the declarations that remain to be checked. As Agda's nicifier distributes
   [private] and [abstract] over the declarations of such a block, the
   signatures and headers inside one take part too, declared with the block's
   access and sealing. *)
let rec declare (e : Session.state) ctx ~declare:declare_one inner =
  let header (declaration : Parse.declaration) =
    let token = declaration.token in
    let within kind inner =
      let rest = declare e ctx ~declare:declare_one inner in
      Some { declaration with decl = Parse.Block (kind, rest) }
    in
    match declaration.decl with
    | Parse.Signature _ ->
        declare_one declaration;
        None
    (* A plain postulate block contributes signatures, not bodies.
       Leave blocks containing pragmas or instance actions in place. *)
    | Parse.Block (Parse.Postulate, signatures)
      when List.for_all is_signature signatures ->
        declare_one declaration;
        None
    | Parse.Clause clause ->
        declare_inferred e ctx clause;
        Some declaration
    | Parse.Data { erasure; name; params; signature = Some signature; _ } ->
        declare_datatype e ctx token ~is_record:false ~erasure name params
          signature;
        Some declaration
    | Parse.Record { erasure; name; params; signature = Some signature; _ } ->
        declare_datatype e ctx token ~is_record:true ~erasure name params
          signature;
        Some declaration
    | Parse.Block (Parse.Private, inner) ->
        let private_ = e.private_ in
        e.private_ <- true;
        let rest = within Parse.Private inner in
        e.private_ <- private_;
        rest
    | Parse.Block (Parse.Abstract, inner) ->
        let rest = ref None in
        Sealed_blocks.check e Session.Sealing_abstract (fun () ->
            rest := within Parse.Abstract inner);
        !rest
    (* A signature of a top-level instance block registers its instance as
       it is declared, so that a body before it in the block can use it. *)
    | Parse.Block (Parse.Instance_block, inner)
      when e.nesting = 0 && not e.private_ ->
        Block_instances.within e
          (Some { Session.block_nesting = 0; block_local = false })
          (fun () -> within Parse.Instance_block inner)
    | _ -> Some declaration
  in
  List.filter_map header inner

(* Cumulative level constraints can be solved across the whole block. *)
let sharing_levels (e : Session.state) check =
  if not (Options.cumulativity e.options) then check ()
  else
    let start = Term.meta_count e.core in
    let outer = e.cumulative_mutual in
    e.cumulative_mutual <- Some start;
    Fun.protect ~finally:(fun () -> e.cumulative_mutual <- outer) check;
    Metas.finish_declaration e start
