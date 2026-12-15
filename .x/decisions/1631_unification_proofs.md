# Group unification specifications by judgment

Keep the public `unify` module and its examples of inference, eta equality
and blocked equations. Move the other proof groups into adjacent safe
modules under `agda-oxide/semantics/core/`. Public imports preserve the
existing names. In particular, the evaluator uses `unify.trans`,
`unify.LevelOrder`, `unify.LevelCompleteness` and
`unify.LevelNormalCompleteness`. The four-element interval lattice now
supplies the laws used in path conversion. Dune installs the entire group.

At `de08e1652`, Ag2O reported 1,148 definitions in the original 3,933-line
source and the same total across the 15 files after the split. The longest
file is 650 lines. All definitions and proof bodies were retained. The
models' assumptions and scope remain unchanged. No runtime code changed.

After the evaluator split at `97b81afd2`, Agda 2.8.0 double-checked
`eval_levels.agda` and `eval.agda` with the new unification modules.
Both consumers and all 15 unification sources also passed Ag2O in
reference, cached, native and projection modes. Every installed
unification specification matched its source byte for byte.
