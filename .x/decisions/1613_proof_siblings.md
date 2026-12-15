# Check every Agda proof beside an implementation

A long specification can split definitions into sibling modules. Keep
the implementation's matching `.agda` and test mandatory. Put each new
`--safe --without-K` module in the same directory, use a descriptive
lowercase filename such as `json_scalar.agda`, and include the source
in the owning library's install stanza. Use explicit `using` lists and
re-export declarations from the original module where callers need them.

The former [inventory](1294_self_hosting_inventory.md) derived a single
proof path from each implementation. A sibling could be imported by
upstream Agda yet have no independent check, no import audit and no
source in the self-check sandbox.

Enumerate direct `.agda` files once per implementation directory and
in the shared proof prelude. Check the safe declaration on each. Dune
rules take those same files through one nonrecursive glob per directory.
Keep the original paths as required dependencies outside the named
source list. This makes a new sibling visible without regenerating the
rule and avoids duplicate checker inputs. The generator needs no scan
of the external fixtures. Agda libraries retain their own file and
dependency rules.

The existing stamp hashes each included directory, so editing a
transitive sibling invalidates all importers in that directory. The
proof progress count includes sibling files. The dashboard continues
to count implementations with specifications.

The new verifier case first failed on `3790a7088`. A separate sandbox
using the generated rules checked a three-file import chain, reused all
three stamps and rechecked all three after editing the leaf. Adding an
unreferenced fourth module with a missing name and a broad import failed
both `@self` and `@lint`. Correcting it passed both aliases and all four
upstream proofs. The verifier also rejects an unsafe sibling, a missing
matched proof and a missing test.
