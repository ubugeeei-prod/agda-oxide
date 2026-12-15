# Local names in expression and notation elaboration

Give the application planner three local names for the operations it
combines. `Order`, `Operands` and `Elimination` refer to `Head_order`,
`Head_operands` and `Head_elimination` in the same function. Use compound
names such as `SynonymTerms` where the distinction from `Synonyms` matters.
These files have inferred interfaces. A top-level alias would expose a
new module to clients, including through the existing includes in `Heads`.
Keep short forwarding definitions in `Expression` directly qualified to
avoid a separate binding in every wrapper.

Annotate the input or one field to establish the record type. Let the
other fields use that type. Keep the original module filenames, matching
Agda names, public types and call sites for allocation-sensitive operations.

## Evidence

Compare the two directories at `7ca405bf9` with the edited sources using
OxCaml 5.4.0-ox9 on macOS arm64. For each of the 24 modules, compare
`ocamlopt -i` with the library's include paths and wrapper, then compare
the native object's `__TEXT,__text` dump with `otool -t`. All 24 signatures
and all 376,488 bytes of instruction sections matched. This comparison
covers the emitted code before linking.

The 15 focused test executables produced the same ordered progress
traces for 322 cases before the directory move at `5897a64ab` and after
the change. The move alone also preserved all 24 signatures and
instruction sections. The scoped formatting and 666-line checks passed.
