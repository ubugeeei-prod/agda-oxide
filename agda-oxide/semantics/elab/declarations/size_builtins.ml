(* Sized types. The size builtins have no definition: the pragma declares
   the name, as Agda's [bindBuiltinNoDef] does, with the type Agda gives it.
   [SizeUniv] is the sort itself; the others are postulates, so sizes are
   rigid and only the size comparisons of [Sizes] relate them. *)

type role =
  | Size_universe
  | Size
  | Smaller_size
  | Successor
  | Infinity
  | Maximum

let signature request role =
  let arrow = Signature_terms.arrow in
  let universe = Term.Sort Term.Size_universe in
  let size () = Term.Def (Builtin_request.known request "SIZE") in
  match role with
  | Size_universe -> Term.Sort (Term.Omega 0)
  | Size -> universe
  | Smaller_size -> arrow (size ()) universe
  | Successor -> arrow (size ()) (size ())
  | Infinity -> size ()
  | Maximum -> arrow (size ()) @@ arrow (size ()) @@ size ()

let definition = function
  | Size_universe ->
      Term.Function
        {
          tree = None;
          constant = Some (Term.VSort Term.VSize_universe);
          builtin = None;
        }
  | Size | Smaller_size | Successor | Infinity | Maximum -> Term.Axiom

let declare (request : Builtin_request.t) role =
  let e = request.state in
  let core = e.core in
  if not (Options.sized_types e.options) then
    Builtin_request.fail request
      ("Option --sized-types needed to declare size BUILTIN " ^ request.builtin);
  let type_ = signature request role in
  Session.fresh e request.token request.name Session.Definition;
  let id =
    Term.add_global core
      ~name:(Session.qualified e request.name)
      ~type_ ~type_value:(Eval.eval core [] type_) (definition role)
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  Builtin_request.bind request id;
  (match role with
  | Successor -> core.size_suc <- id
  | Infinity -> core.size_inf <- id
  | Size_universe | Size | Smaller_size | Maximum -> ());
  Session.declare e request.name (Session.global_entity id 0 0)
