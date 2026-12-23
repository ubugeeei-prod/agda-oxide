(* The declarations of an [instance] block and the instances they define. *)

let is_instance_block (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Block (Parse.Instance_block, _) -> true
  | _ -> false

(* An inline let can place the next instance keyword inside the implicit
   layout block of the preceding one. Its declarations use the same scope. *)
let flatten (e : Session.state) declarations =
  let[@tail_mod_cons] rec flatten outer (declarations : Parse.declaration list)
      =
    match declarations with
    | [] -> ( match outer with [] -> [] | rest :: outer -> flatten outer rest)
    | { decl = Parse.Block (Parse.Instance_block, members); _ } :: rest ->
        Term.tick e.core;
        flatten (rest :: outer) members
    | declaration :: rest ->
        Term.tick e.core;
        declaration :: flatten outer rest
  in
  flatten [] declarations

let is_overlap_pragma e token =
  match Pragmas.pragma_words (Pragmas.pragma_body e token) with
  | ("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") :: _ :: _ ->
      true
  | _ -> false

let is_signature_or_clause (e : Session.state) (declaration : Parse.declaration)
    =
  Term.tick e.core;
  match declaration.decl with
  | Parse.Signature _ | Parse.Clause _ -> true
  | Parse.Pragma -> is_overlap_pragma e declaration.token
  | _ -> false

let is_opaque_member e (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Unfolding _ -> true
  | Parse.Block (Parse.Private, members) ->
      List.for_all (is_signature_or_clause e) members
  | _ -> is_signature_or_clause e declaration

let is_private_member (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Module _ | Parse.Signature _ | Parse.Clause _ -> true
  | _ -> false

let is_supported e ~local (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature _ | Parse.Clause _ | Parse.Open _ | Parse.Import _
  | Parse.Block (Parse.Postulate, _)
  (* An overlap pragma may follow the instance it marks, as in Agda's
     Overlap1. *)
  | Parse.Pragma ->
      true
  | Parse.Module _ | Parse.Unquote { kind = Parse.Unquote_decl; _ } -> not local
  (* Sealing controls reduction. Signatures still register instances
     at the enclosing nesting level, including during unfolding. *)
  | Parse.Block (Parse.Opaque, members) ->
      (not local) && List.for_all (is_opaque_member e) members
  (* A private member registers at the enclosing instance nesting.
     The private block still owns visibility at the module boundary. *)
  | Parse.Block (Parse.Private, members) ->
      (not local) && List.for_all is_private_member members
  | _ -> false

let members (e : Session.state) ~local declarations =
  let declarations =
    if local && List.exists is_instance_block declarations then
      flatten e declarations
    else declarations
  in
  List.iter
    (fun (declaration : Parse.declaration) ->
      if not (is_supported e ~local declaration) then
        Session.unsupported e declaration.token
          "this declaration in an instance block")
    declarations;
  declarations

let is_registered (e : Session.state) id = List.mem id e.instance_declared

(* A later right-hand side in the same let block can already use a
   completed instance. Keep named candidates subject to shadowing and
   avoid registering the same definition again at the block boundary. *)
let register_binding (e : Session.state) (ctx : Session.ctx) ~local name token
    id =
  let is_anonymous = name = "_" in
  if local then (
    let name = if is_anonymous then None else Some name in
    Instances.register_scoped e ctx token name id ctx.level;
    if not is_anonymous then e.instance_declared <- id :: e.instance_declared)
  else if is_anonymous && not (is_registered e id) then
    Instances.register ~prefix:ctx.level e token id

let register_name (e : Session.state) (ctx : Session.ctx) token ~local name =
  match Scope.find e.scope name with
  | Some
      {
        entity =
          Session.Global { id; prefix; parameters = 0; reexported = false };
        _;
      }
    when local || prefix = ctx.level ->
      if local && Session.is_pending e id then
        Session.fail e token ("missing definition of instance " ^ name);
      if not (is_registered e id) then
        if local then
          Instances.register_scoped e ctx token (Some name) id prefix
        else Instances.register ~prefix e token id
  | _ -> Session.unsupported e token "this name in an instance block"

(* Register the [names] that a block defined. [pending] are the signatures
   that were open before it. *)
let register (e : Session.state) (ctx : Session.ctx) token ~local ~pending names
    =
  (* A mutual block declares the signatures of its instance blocks first. *)
  let completes_outer_signature (id, _) =
    not (Session.is_pending e id || is_registered e id)
  in
  if List.exists completes_outer_signature pending then
    Session.unsupported e token "an instance with a signature outside its block";
  List.iter (register_name e ctx token ~local) names

(* Run [check] as a part of the instance block at the nesting [block]. *)
let within (e : Session.state) block check =
  let outer = e.instance_block in
  e.instance_block <- block;
  Fun.protect ~finally:(fun () -> e.instance_block <- outer) check
