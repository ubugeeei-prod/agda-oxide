# Reject test modules that never run

Dune links a test from its root modules and what they refer to. A module that
a `test` stanza lists but no root reaches is left out without a warning. Its
file, stanza entry and colocated specification all exist, so the missing-tests
check passes while its cases never run. Commit 629ae7b90 disabled the
reflection suites this way.

`verify test-modules` reads every `test` and `tests` stanza and rejects the
modules that no root reaches. `@lint` runs it through a generated rule whose
dependencies are the Dune files and the listed sources, so `./x check` does
too. Pinned fixture trees are left out.

- Stanzas are read with the reader of the dependency policy. A stanza must list
  its modules by name, as all of them do. Another form, or a module without a
  source or a rule that writes it, is an error: the audit never guesses.
- References come from the compiler's `Depend`, the analysis of `ocamldep`,
  which Dune uses to choose the linked modules. Comments, strings and local
  modules of the same name are no references.
- The references of a generated module are unknown, so nothing is reached
  through it. The one such module, `emitted_test`, needs none.

`test_modules.agda` proves that the visit finds exactly the modules a root
reaches. The reader and the references are covered by executable cases.

A linked module can still define a `register` function that no root calls. The
audit does not detect that.
