# Decision records

Each record states one decision: what was chosen, why, the evidence, and the
questions still open. Implementation documentation stays beside the code; a
record explains how the repository came to its current state.

Name a record `NNNN_snake_case_title.md`. The full filename identifies it. Link
to records by filename, as in
[`0107_test_only_dependencies`](0107_test_only_dependencies.md).

## Take the next free number after rebasing

1. Rebase onto `origin/main` immediately before the push that adds the record.
2. Take the number one greater than the highest number on `origin/main`. Leave
   gaps from abandoned or renumbered records unused.
3. If the push is rejected and the rebase brings in a record with the same
   number, renumber your own record and every reference to it in one commit,
   then push again.

A record that is already on `main` keeps its number. Renumbering a pushed
record breaks links in commit messages, benchmark history, and other lanes'
work in progress, and two lanes renumbering at once can collide again.
[Decision 0451](0451_decision_record_numbers.md) explains the choice.

## Numbers that two records share

Parallel lanes have occasionally published records with the same number.
Both records of each pair stay where they are. When you cite one of these
numbers, name the file.

| Number | Records |
| --- | --- |
| 0035 | [`0035_native_check_entrypoint`](0035_native_check_entrypoint.md), [`0035_opam_cache_inputs`](0035_opam_cache_inputs.md) |
| 0036 | [`0036_shared_formatting_and_linting`](0036_shared_formatting_and_linting.md), [`0036_x64_upstream_oracle`](0036_x64_upstream_oracle.md) |
| 0051 | [`0051_checked_datatype_declarations`](0051_checked_datatype_declarations.md), [`0051_continuous_agda_benchmarks`](0051_continuous_agda_benchmarks.md) |
| 0052 | [`0052_deferred_lossless_tree`](0052_deferred_lossless_tree.md), [`0052_dependent_induction`](0052_dependent_induction.md) |
| 0334 | [`0334_reach_ninety_percent_branch_coverage`](0334_reach_ninety_percent_branch_coverage.md), [`0334_resolve_mixfix_lambda_patterns`](0334_resolve_mixfix_lambda_patterns.md) |
| 0339 | [`0339_dump_checked_clif_from_agx`](0339_dump_checked_clif_from_agx.md), [`0339_fast_development_checks`](0339_fast_development_checks.md) |
| 0342 | [`0342_parallelize_pinned_source_tests`](0342_parallelize_pinned_source_tests.md), [`0342_refresh_verified_dashboard`](0342_refresh_verified_dashboard.md) |
| 0343 | [`0343_run_development_checks_incrementally`](0343_run_development_checks_incrementally.md), [`0343_solve_partial_function_telescopes`](0343_solve_partial_function_telescopes.md) |
| 0345 | [`0345_generate_agx_specification_checks_with_dune`](0345_generate_agx_specification_checks_with_dune.md), [`0345_preserve_fixity_on_operator_renames`](0345_preserve_fixity_on_operator_renames.md) |
| 0352 | [`0352_incremental_io_boundary_lint`](0352_incremental_io_boundary_lint.md), [`0352_refine_dependent_constructor_indices`](0352_refine_dependent_constructor_indices.md) |
| 0355 | [`0355_expected_carrier_in_applications`](0355_expected_carrier_in_applications.md), [`0355_link_checked_native_entries`](0355_link_checked_native_entries.md) |
| 0362 | [`0362_rotate_serial_import_candidates`](0362_rotate_serial_import_candidates.md), [`0362_synchronize_editor_ranges`](0362_synchronize_editor_ranges.md) |
| 0395 | [`0395_inline_with_siblings`](0395_inline_with_siblings.md), [`0395_sections_with_outer_holes`](0395_sections_with_outer_holes.md) |
| 0424 | [`0424_float_literals`](0424_float_literals.md), [`0424_project_applied_fields`](0424_project_applied_fields.md) |
| 0460 | [`0460_builtin_shape_order`](0460_builtin_shape_order.md), [`0460_module_names_match_files`](0460_module_names_match_files.md) |
| 0468 | [`0468_binder_patterns`](0468_binder_patterns.md), [`0468_literal_split_fallback`](0468_literal_split_fallback.md) |
| 0483 | [`0483_instance_search`](0483_instance_search.md), [`0483_literal_views`](0483_literal_views.md) |
| 0493 | [`0493_builtins_once_per_session`](0493_builtins_once_per_session.md), [`0493_overloaded_projections`](0493_overloaded_projections.md) |
| 0506 | [`0506_generalize_record_telescopes`](0506_generalize_record_telescopes.md), [`0506_large_heap_space_overhead`](0506_large_heap_space_overhead.md) |
| 0526 | [`0526_quantity_soundness`](0526_quantity_soundness.md), [`0526_warning_on_usage`](0526_warning_on_usage.md) |
| 2322 | [`2322_agda_examples_sweep`](2322_agda_examples_sweep.md), [`2322_declaration_checkpoints`](2322_declaration_checkpoints.md) |
| 3801 | [`3801_categories_upstream_checks`](3801_categories_upstream_checks.md), [`3801_termination_rings`](3801_termination_rings.md) |
