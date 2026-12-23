(* Agda.TypeChecking.Rewriting turns a proof of [rel us lhs rhs] into
   [lhs ↦ rhs] for stuck applications. Decision 0567 describes the
   supported first-order fragment and warnings for illegal rules. *)

let bind_relation = Rewriting_relations.bind

let warn_not_a_rule e token name =
  Session.warn e token NotARewriteRule
    (name
   ^ " is not a legal rewrite rule, since the left-hand side is neither a \
      defined symbol nor a constructor")

let rule e ctx token name =
  if (not (String.contains name '.')) && Context.lookup ctx name >= 0 then (
    warn_not_a_rule e token name;
    None)
  else
    match Rewriting_relations.resolve e name with
    | None ->
        Session.warn e token NotInScope ("Not in scope: " ^ name);
        None
    | Some
        {
          entity =
            ( Session.Global { id; _ }
            | Session.Constructors [ { constructor = id; _ } ] );
          _;
        } -> (
        Rewriting_relations.require_option e token;
        try Some (Rewriting_rules.check e token name id)
        with Rewriting_rules.Ignored -> None)
    | Some { entity = Session.Synonym _; _ } ->
        warn_not_a_rule e token name;
        None
    | Some _ -> Session.unsupported e token ("a rewrite rule named " ^ name)

(* A [REWRITE] pragma: Agda resolves its names when it checks scope, and
   [addRewriteRules] checks every rule before adding any of them, so no rule
   of the pragma rewrites another's left-hand side. *)
let add_rules e ctx token names =
  if names = [] then
    Session.warn e token EmptyRewritePragma "Empty REWRITE pragma"
  else List.filter_map (rule e ctx token) names |> Session.add_rewrite_rules e
