# Separate LSP tests and synchronization proofs by responsibility

Keep handwritten LSP files within 666 physical lines. The original
`lsp_test.ml` had 1,368 lines, `sync_test.ml` had 843 and `sync.agda`
had 783. Separate the suites at existing case boundaries and keep the
protocol fixtures in a test-only module. The production libraries and
the executable's protocol code stay unchanged.

| Test suite | Responsibility | Cases |
| --- | --- | ---: |
| `lsp_test` | Session lifecycle, diagnostics and failures | 17 |
| `lsp_outline_test` | Symbols, folds, import links and selection ranges | 11 |
| `lsp_edits_test` | Formatting and checked proof actions | 8 |
| `lsp_editor_imports_test` | Open imports and cached editor queries | 3 |
| `sync_test` | Notifications, versions, budgets and dependencies | 16 |
| `sync_utf16_test` | Differential replay of range edits | 2 |
| `sync_recheck_test` | Differential rechecks of import graphs | 1 |

All 58 names and case bodies are preserved. Dune builds separate
executables and keeps the original snapshot inputs. The scoped native
run still executes 123 LSP cases and the CLI tooling suite passes all
27 cases. The same 15 framed sessions exercise 1,382 responses, including
the semantic token ranges measured in decision 1577.

Keep the version, batch and budget model in `sync.agda`. The sibling
`sync_utf16.agda` imports the three equality lemmas it uses from `sync`.
Install both sources. The two proof bodies concatenate to the original
apart from a comment naming the new differential test. Upstream Agda
2.8.0 double-checks both with `--safe --without-K`. The four `ag2o`
evaluation modes accept 81 and 111 definitions respectively, matching
the original 192. These are specification proofs of the models.
