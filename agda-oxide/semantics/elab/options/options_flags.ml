(* The boolean pragma options of Agda 2.8.0
   (Agda.Interaction.Options.Types). Each is unset until an option assigns it,
   and an unset option takes Agda's default. *)
type flag =
  | Show_implicit
  | Show_irrelevant
  | Show_identity_substitutions
  | Unicode
  | Allow_unsolved_metas
  | Allow_incomplete_matches
  | Positivity_check
  | Termination_check
  | Type_in_type
  | Omega_in_omega
  | Cumulativity
  | Prop
  | Level_universe
  | Two_level
  | Sized_types
  | Cohesion
  | Flat_split
  | Polarity
  | Guardedness
  | Injective_type_constructors
  | Universe_polymorphism
  | Irrelevant_projections
  | Experimental_irrelevance
  | Without_k
  | Cubical_compatible
  | Copatterns
  | Pattern_matching
  | Exact_split
  | Hidden_argument_puns
  | Eta_equality
  | Forcing
  | Projection_like
  | Erasure
  | Erased_matches
  | Erase_record_parameters
  | Rewriting
  | Guarded
  | Lossy_unification
  | Require_unique_meta_solutions
  | Postfix_projections
  | Keep_pattern_variables
  | Infer_absurd_clauses
  | Backtracking_instance_search
  | Qualified_instances
  | Safe
  | Double_check
  | Main
  | Caching
  | Count_clusters
  | Auto_inline
  | Print_pattern_synonyms
  | Fast_reduce
  | Call_by_name
  | Import_sorts
  | Load_primitives
  | Allow_exec
  | Save_metas
  | Keep_covering_clauses
  | Large_indices
  | Forced_argument_recursion
  | Experimental_lazy_instances

(* The options that [pragmaFlag] declares: [--name] assigns true and
   [--no-name] assigns false. Their order is Agda's [pragmaOptions]. *)
let switches =
  [
    ("show-implicit", Show_implicit);
    ("show-irrelevant", Show_irrelevant);
    ("show-identity-substitutions", Show_identity_substitutions);
    ("unicode", Unicode);
    ("allow-unsolved-metas", Allow_unsolved_metas);
    ("allow-incomplete-matches", Allow_incomplete_matches);
    ("positivity-check", Positivity_check);
    ("termination-check", Termination_check);
    ("type-in-type", Type_in_type);
    ("omega-in-omega", Omega_in_omega);
    ("cumulativity", Cumulativity);
    ("prop", Prop);
    ("level-universe", Level_universe);
    ("two-level", Two_level);
    ("sized-types", Sized_types);
    ("cohesion", Cohesion);
    ("flat-split", Flat_split);
    ("polarity", Polarity);
    ("guardedness", Guardedness);
    ("injective-type-constructors", Injective_type_constructors);
    ("universe-polymorphism", Universe_polymorphism);
    ("irrelevant-projections", Irrelevant_projections);
    ("experimental-irrelevance", Experimental_irrelevance);
    ("copatterns", Copatterns);
    ("pattern-matching", Pattern_matching);
    ("hidden-argument-puns", Hidden_argument_puns);
    ("eta-equality", Eta_equality);
    ("forcing", Forcing);
    ("projection-like", Projection_like);
    ("erasure", Erasure);
    ("erased-matches", Erased_matches);
    ("erase-record-parameters", Erase_record_parameters);
    ("rewriting", Rewriting);
    ("guarded", Guarded);
    ("lossy-unification", Lossy_unification);
    ("require-unique-meta-solutions", Require_unique_meta_solutions);
    ("postfix-projections", Postfix_projections);
    ("keep-pattern-variables", Keep_pattern_variables);
    ("infer-absurd-clauses", Infer_absurd_clauses);
    ("backtracking-instance-search", Backtracking_instance_search);
    ("qualified-instances", Qualified_instances);
    ("double-check", Double_check);
    ("main", Main);
    ("caching", Caching);
    ("count-clusters", Count_clusters);
    ("auto-inline", Auto_inline);
    ("print-pattern-synonyms", Print_pattern_synonyms);
    ("fast-reduce", Fast_reduce);
    ("call-by-name", Call_by_name);
    ("import-sorts", Import_sorts);
    ("load-primitives", Load_primitives);
    ("allow-exec", Allow_exec);
    ("save-metas", Save_metas);
    ("keep-covering-clauses", Keep_covering_clauses);
    ("large-indices", Large_indices);
    ("forced-argument-recursion", Forced_argument_recursion);
    ("experimental-lazy-instances", Experimental_lazy_instances);
  ]

(* Keep command-line order in [switches]. Reading an unset flag during
   checking should not scan the command-line spellings on each access. *)
let default_of = function
  | Unicode | Positivity_check | Termination_check | Universe_polymorphism
  | Copatterns | Pattern_matching | Eta_equality | Forcing | Projection_like
  | Erased_matches | Require_unique_meta_solutions | Postfix_projections
  | Keep_pattern_variables | Infer_absurd_clauses | Qualified_instances | Main
  | Caching | Print_pattern_synonyms | Fast_reduce | Import_sorts
  | Load_primitives | Forced_argument_recursion ->
      true
  | Show_implicit | Show_irrelevant | Show_identity_substitutions
  | Allow_unsolved_metas | Allow_incomplete_matches | Type_in_type
  | Omega_in_omega | Cumulativity | Prop | Level_universe | Two_level
  | Sized_types | Cohesion | Flat_split | Polarity | Guardedness
  | Injective_type_constructors | Irrelevant_projections
  | Experimental_irrelevance | Hidden_argument_puns | Erasure
  | Erase_record_parameters | Rewriting | Guarded | Lossy_unification
  | Backtracking_instance_search | Double_check | Count_clusters | Auto_inline
  | Call_by_name | Allow_exec | Save_metas | Keep_covering_clauses
  | Large_indices | Experimental_lazy_instances | Without_k | Cubical_compatible
  | Exact_split | Safe ->
      false
