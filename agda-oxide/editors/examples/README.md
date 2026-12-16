# Interactive proving examples

Agda modules with holes, each with a short guided narrative in its comments.
Open one in an editor set up with `ag2o editor setup`, put the cursor in a
hole, and follow the comment above it: read the goal, then give, refine,
case split or ask auto. The same modules are the playground's *Interactive
proving* examples.

Every module is a test. [`examples_test.ml`](examples_test.ml) drives each
hole through the language server as an editor does. For every hole it records
the goal and context that `ag2o/goals` reports and the result of the command
that the narrative asks for. It also records what `ag2o/fills` (auto) finds.
Each record is compared with pinned Agda 2.8.0. The suite fails when a
documented solution stops checking or a narrated command fails. It also fails
when auto no longer fills a hole that [`examples.json`](examples.json) claims it fills.
The observations are snapshots in [`.snap/`](.snap/), with a scoreboard
against Agda's auto in [`.snap/summary.snap`](.snap/summary.snap).

## The examples

Basics, in order:

| Module | Topic |
| --- | --- |
| [`holes_and_give`](holes_and_give.agda) | Read a goal and its context; give, refine and introduce. |
| [`case_split_on_nat`](case_split_on_nat.agda) | Split numbers and booleans into their constructors. |
| [`case_split_on_lists`](case_split_on_lists.agda) | Split lists and recurse on the tail. |
| [`absurd_patterns`](absurd_patterns.agda) | Let a split find that no constructor fits. |
| [`records_and_copatterns`](records_and_copatterns.agda) | Record constructors, fields and copatterns. |
| [`dependent_pairs`](dependent_pairs.agda) | Witnesses and evidence in Σ types. |
| [`vectors_and_fin`](vectors_and_fin.agda) | Splits that lengths in types keep possible. |
| [`equality_proofs`](equality_proofs.agda) | `refl`, `sym`, `trans`, `cong` and induction. |
| [`list_induction`](list_induction.agda) | Append and length laws by induction. |
| [`decidable_equality`](decidable_equality.agda) | `Dec`, absurd patterns and `with`. |
| [`matching_on_results`](matching_on_results.agda) | `with` in programs and in proofs about them. |

Proof search:

| Module | Topic |
| --- | --- |
| [`auto_programs`](auto_programs.agda) | Auto writes programs whose types leave no choice. |
| [`auto_logic`](auto_logic.agda) | Tautologies of intuitionistic logic. |
| [`auto_lemmas`](auto_lemmas.agda) | Lemmas in scope, applied at the right arguments. |
| [`auto_functor_laws`](auto_functor_laws.agda) | Split, then auto closes each case. |
| [`cubical_paths`](cubical_paths.agda) | Paths given by hand, guided by boundaries. |
| [`auto_limits`](auto_limits.agda) | Goals auto cannot fill, and what each needs. |

## Keys

| Command | VS Code and Emacs | Neovim (local leader) | Helix |
| --- | --- | --- | --- |
| Goal and context | `C-c C-,` | `,` | the infoview, `space A i` |
| Give | `C-c C-SPC` | `<Space>` | code action, `space a` |
| Refine | `C-c C-r` | `r` | code action, `space a` |
| Case split | `C-c C-c` | `c` | code action, `space a` |
| Auto | `C-c C-a` | `a` | fill code action, `space a` |

Put an expression or variable names between `{!` and `!}` before give,
refine or case split; an empty hole asks for a refine by introduction, or
a split that binds the goal's arguments.

## Solutions and expectations

[`examples.json`](examples.json) lists, for every hole in source order:

- `command`: what the narrative asks for (`give`, `refine`, `caseSplit` or
  `auto`), and `expression` when it is not the hole's contents.
- `solution` replaces the hole, or `clauses` replaces its clause's line. The
  suite fills every hole of a module this way and requires the result to
  check.
- `auto`: `true` when auto must keep filling the hole. The snapshot shows
  which fills it finds, beside the documented solution.
- `gap`: a command ag2o cannot run yet where Agda can. The suite expects it
  to fail until the gap closes.
- `agda`: Agda 2.8.0's goal, context and auto result. These are recorded
  with `agda --interaction-json`, using `Cmd_goal_type_context Simplified`
  and `Cmd_autoOne AsIs` after `Cmd_load`.

When the proof search or the goal display improves, the snapshots change:
review them with `./x snap review` and accept each one with `./x snap accept`.
Add a claimed `auto` fill when a new fill should be kept. To check the
solutions with Agda as well, set `AGX_EXAMPLES_SOLVED` to a directory: the
suite writes each solved module there.
