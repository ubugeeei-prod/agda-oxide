# Separate corpus collection from comparison

Put Git inventory, checker execution, outcome accounting, and snapshot
writing in the collection module. The corpus command still exposes the
same types, functions, and subcommands. Snapshot comparison uses the
same outcome definitions and collection helpers.

The existing corpus rows test executable registers the same cases in
the same order. Its mock checker still runs in that executable. The
colocated Agda specifications separate exit classification from the
completeness property over collected outcomes.

The two focused native suites and formatting checks passed. Their
named cases and group summaries matched the reference run. Pinned
Agda 2.8.0 checked both colocated specifications.
