# Emacs client

`ag2o-mode` edits Agda with `ag2o lsp` through Emacs's built-in `eglot`.
It needs Emacs 29.1 or later and only the libraries Emacs ships: `eglot`,
`jsonrpc`, `quail` and `transient`.

## Install

Copy these files into one directory on `load-path`. `ag2o editor setup
emacs` does this.

```
~/.emacs.d/ag2o/
  ag2o.el            major mode, eglot server, keys
  ag2o_protocol.el   ag2o/ requests, capabilities, UTF-16 positions
  ag2o_display.el    Display values with faces and definition buttons
  ag2o_goals.el      goal list, overlays, navigation
  ag2o_infoview.el   the *ag2o-info* buffer
  ag2o_commands.el   interaction commands, completion, eldoc, menu
  ag2o_input.el      the `ag2o` quail input method and symbol picker
  ag2o_lens.el       the server's code lenses above declarations
  abbreviations.json bundled Unicode input table
```

Then, in the init file:

```elisp
(add-to-list 'load-path "~/.emacs.d/ag2o")
(require 'ag2o)
```

`.agda` and `.lagda.md` files open in `ag2o-mode`, which starts eglot when
`ag2o` is on `exec-path`. The options are in `M-x customize-group RET
ag2o`. They are `ag2o-program`, `ag2o-include-directories`,
`ag2o-auto-start`, `ag2o-input-method`, `ag2o-infoview-auto-open`,
`ag2o-infoview-diff`, `ag2o-goal-show-types`,
`ag2o-browser-infoview-in-xwidget` and the `ag2o-faces` group.
Byte-compiling the directory is optional.

The `test/` directory, `dune` and this README are not needed at runtime.

## Features

| Feature | How |
| --- | --- |
| Diagnostics, hover, definition, highlights, symbols, formatting, code actions | eglot (Flymake, eldoc, xref) |
| Inlay hints | `eglot-inlay-hints-mode`, which eglot enables when the server advertises them |
| Code lenses | Eglot has none. `ag2o_lens.el` shows the server's lenses, such as `✓ checks` or `◯ 2 goals`, on a line above each declaration after every check. A lens with a command is a button. `ag2o-code-lenses` turns them off. |
| Highlighting | `font-lock` keywords and a syntax table for nested `{- -}` and `--` comments |
| Infoview | `*ag2o-info*` follows point. It shows the goal, its context above `⊢ type` and the term type. It also shows diagnostics, messages and the last query result. Names are buttons that visit their definitions, including builtin modules through `agx/virtualDocument`. Entries that changed since the goal's previous state are highlighted with a `+`, `~` or `-` prefix. Hidden entries and long sections fold with `TAB`. |
| Goals | Each hole has an overlay with `?id : type` after it. The mode line shows `Agda ?3`, or `Agda ✓` when no goal is left. Away from a goal, the infoview lists every goal as a button to its hole. |
| Interaction commands | Give, refine, case split, infer, normalize, auto and elaborate-and-give run through `workspace/executeCommand`. Eglot applies the returned edit without asking. |
| Unicode input | The `ag2o` quail input method. Keys with several symbols cycle like Agda's. `C-c C-u` picks a symbol by name. |
| Completion | In a goal, `completion-at-point` offers the context, ranked by how well each type fits the goal. A server with `synthesis` completes goals itself with checked fills through eglot. Other completion falls through to eglot. |
| Proof search | With `synthesis`, `C-c C-x f` lists the checked fills of `ag2o/fills` with their costs and gives the chosen one |
| eldoc | The goal at point and its type |
| Menu | `C-c C-x m` opens a `transient` menu of every command |
| Browser infoview | `C-c C-x w` asks the server for the [shared web infoview](../infoview/README.md). It opens in an xwidget when Emacs has them, otherwise with `browse-url`. Point is then sent as `ag2o/cursor`. |

Without `capabilities.experimental.ag2o`, holes are found lexically. The
infoview then shows hover and the line's Flymake diagnostics.

## Keys

Every key is in `ag2o-mode-map` under `C-c`, as in Agda's mode. Motion,
editing and `M-` keys are never rebound. A `C-u` prefix selects Agda's
display mode: one `C-u` is instantiated, two normalised and three head
normal.

| Key | Command | Key | Command |
| --- | --- | --- | --- |
| `C-c C-l` | load (save and refresh) | `C-c C-a` | auto: give the cheapest checked fill |
| `C-c C-,` | goal type and context | `C-c C-m` | elaborate and give |
| `C-c C-SPC` | give | `C-c C-f` | next goal |
| `C-c C-r` | refine | `C-c C-b` | previous goal |
| `C-c C-c` | case split | `C-c C-?` | choose a goal |
| `C-c C-d` | infer type | `C-c C-i` | toggle the infoview |
| `C-c C-n` | normalize | `C-c C-u` | insert a symbol |
| `C-c C-x m` | command menu | `C-c C-x w` | browser infoview |
| `C-c C-s` | solve: give the only checked fill | `C-c C-x f` | choose a proof search fill |

In the infoview, `RET` or a click visits a definition, `n` and `p` move
between names, `c` case splits on the context variable at point, `g SPC`
gives it, `H` shows hidden entries, `TAB` folds a section and `q` quits.

## Try the examples

`ag2o editor examples ~/ag2o-examples` copies the
[interactive proving examples](../examples/README.md) into a folder:
modules with holes and guided comments, from give and case split to
induction and proof search. Open `holes_and_give.agda` first.

## Tests

```
emacs --batch -Q -l test/run.el
```

The runner byte-compiles every file with warnings as errors, then runs the
ERT suites against a stub that stands in for eglot's server. The suites
cover UTF-16 positions, feature detection, Display buttons, and infoview
rendering, folds and differences. They also cover command arguments and
modes, hole scanning, goal overlays and navigation, give, query results,
the cursor-following infoview, completion ranking, typed Unicode input,
that every key is under `C-c`, the declared client capabilities and the
browser infoview. `test/server_test.el` drives the real `ag2o lsp` named by
`AG2O` through eglot: diagnostics, hover, the server's table and goals.
They pass on Emacs 29.3 and 31.1. `dune build @runtest` runs them with the
built server when `emacs` is on `PATH`.
