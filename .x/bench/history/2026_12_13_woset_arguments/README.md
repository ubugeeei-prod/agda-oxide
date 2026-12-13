# Sharing dependent arguments in Woset

Measure the domain of the function inside the equivalence returned by
`WosetPath (B ↓ q) (B ↓ p)` at Simulation.agda:694. Write M for B ↓ q
and N for B ↓ p. The [observer](observe.patch) runs after hidden
argument insertion, before subtyping. It never installs a solution.
See the [design and open question](../../../decisions/1028_woset_arguments.md).

## What is reachable?

The first [observation](observations.txt) gives the meta, context level,
solved count and syntax visits for the call, the declared domain and
the domain with the arguments substituted. The 13 visits in the domain
cover the application `WosetEquiv v3 v2 v3 v2 v1 v0`. Substituting the
arguments of the 109-visit call gives 137 visits counting repetitions.

Graph rows give the root, distinct physical values, visits including
repeats, closures, environment slots, slots selected and conservative
full masks. Walk value edges without forcing, expanding globals or
following meta solutions. Count the slots selected by closure_slots
and use a full mask for tactics, open transport levels or scan limits.
Only the live row drops unselected edges. Abort at one million visits,
depth above 2,048 or a chain above 8,192 in 16,384 buckets.

| Root | Distinct values | Slots | Selected |
| --- | ---: | ---: | ---: |
| Original domain | 3,222 | 3,588 | 1,966 |
| Domain following selected slots | 3,180 | 3,248 | 1,698 |
| M | 3,158 | 3,488 | 1,880 |
| N | 58 | 86 | 72 |
| q | 3,103 | 3,402 | 1,808 |

The roots overlap. Values are neither heap bytes nor syntax visits.
Dropping unused environment edges here saves 42 distinct values.
Keeping M alone reaches 98% of the original count.

## How much does sharing change a comparison?

Each probe has a private fork with one million steps. Rows record
name, outcome and steps. A limit leaves the result unknown. Evaluating
the four fresh arguments once costs 23,236 steps, including 23,193 for
M. Instantiating the declared domain with ready arguments and forcing
its head costs nine. The following probes include instantiation and
read-only conversion against the original domain. They exclude fresh
argument setup. Original arguments come from this specific closure,
guarded by the source shape and closure body identity.

| Original values reused | Outcome | Steps |
| --- | --- | ---: |
| None | Limit | 1,000,000 |
| Both levels only | Limit | 1,000,000 |
| N only | Limit | 1,000,000 |
| q only, including rebuilding M | Equal | 29,282 |
| M only | Equal | 946 |
| M and N | Equal | 22 |
| M, N and both levels | Equal | 16 |

In a separate control, two new instantiations over the **same fresh**
arguments and their mutual comparison take 25 steps in total.
Wrapping the substituted term in six lambdas and applying it to the
current context takes 23,245 steps through head forcing. Including a
comparison with the original domain exhausts the fork. Separate
pending-meta, quotation and full renaming probes on the original each
exhaust their own fork. These are isolated queries. They do not show
which queries the checker would eventually need or a file speedup.

## Replay

Use a disposable checkout at 0449aa66 with the pinned OxCaml and
UPSTREAM set to Cubical f92da774dd687f717fd0db4e095768e1b73c7a8f.
Set OBSERVER to the absolute path of observe.patch. The token and
meta guard are specific to this input and build.

```sh
git apply "$OBSERVER"
dune build --profile release agda-oxide/bin/agx.exe
AGX=_build/default/agda-oxide/bin/agx.exe
FILE="$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
"$AGX" check --jobs 1 --max-steps 8000000 --include "$UPSTREAM" "$FILE"
```

Two release processes emitted the same site, graph and probe lines
on stderr. Both root checks exhausted their normal step budget with
exit status 3. All observations precede the attempted assignment.
