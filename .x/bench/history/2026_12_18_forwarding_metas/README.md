# Checking Cubical Woset through forwarding metas

[Decision 2459](../../../decisions/2459_forwarding_metas.md) describes
the conversion rule and its lifetime. The input is
[Cubical Woset Simulation](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda).
The root budget excludes imports. Process counters cover the CLI,
imports, root and shutdown.

## Completed check

| Plain native process | Base | Checked |
| --- | ---: | ---: |
| Exit | 3, resource limit | 0, 288 definitions |
| Root steps | 1,400,000,000 budget exhausted | 488,885,099 |
| Instructions retired | 1,725,679,517,818 | 1,051,009,948,010 |
| Maximum resident bytes | 1,061,306,368 | 938,033,152 |

The checked process completed with 39.10% fewer instructions than
the unsuccessful process. The endpoints differ. No time to complete
or equal-output speedup can be inferred for base. With the probes
removed, native succeeded at a limit of 488,885,099 and exhausted
the budget at 488,885,098. At 1.4 billion steps the reference,
cached, projection and native modes printed identical output.

Agda 2.8.0 also accepted the original source. In a fresh source tree
append these lines, including a blank line before the import.

```agda
open import Agda.Builtin.Nat using (zero; suc)
reject-after-simulation : zero ≡ suc zero
reject-after-simulation = refl
```

Both Agda and the checked native CLI rejected the added proof at
934:27. The CLI returned a typing error with exit 1. This tests the
end of the module as well as the earlier reduction in work.

## What made the difference

The [preceding run](../2026_12_18_body_pairs/README.md) counted
applications of a Glue partial element to erased evidence at source
token 15,690. Call each such application an image. In base, 173
gaps between groups of images 1,108 through 2,492 contain 12,751
failed graph comparisons followed by 6,132,642 opening ticks. The
innermost mismatch is always slot 4 and both operands are flexible.
Scanning just the syntax of each lambda body at limits of 64, 512
and 4,096 nodes gives the same split.

| First apparent unused slot | Misses | Opening steps |
| --- | ---: | ---: |
| Outer lambda | 10,316 | 264,706 |
| Nested lambda | 2,435 | 5,867,936 |

These masks leave out binder metadata. Using them alone would
miss dependencies. The sampled values revealed a four-argument
forward from meta 69,962 to 69,959, with both spines containing the
same rigid levels. This permits comparing all arguments directly.

Each [short trial](prefix.csv) below agrees with base on the 2,492
image records excluding costs and the 280 sampled assignment records
excluding fuel and allocation. The counter-only runs use the same
cut. All step counts include the prefix before the first image.

| Variant | Change from base | Root steps at image 2,492 |
| --- | --- | ---: |
| stock | Unchanged | 612,056,063 |
| first | Skip unused slots with closed or unknown transport levels | 612,896,649 |
| levels | Include open transport levels in a 64-node scan | 642,989,243 |
| memo | Cache four 1,024-node masks for flexible mismatches after syntax reuse | 612,801,226 |
| alias | Follow a saturated forward once | 765,884,696 |
| alone | Remember pairs that used an existing solved projection | 612,019,159 |

In the alias run, 7,032 successful graph walks using projections or
forwards cost 55,028,558 steps in the sampled gaps. Another 2,829
failed syntax comparisons each reached 4,096 ticks. These costs can
overlap. Retaining only pairs independent of solutions made successful
subgraphs expensive to revisit.

With both changes the checker completes **before producing any
images at this site**. Base produces 25,675 and exhausts its budget.
The first 280 assignment samples through count 65,569 agree on
origin, assigned meta, rolling digest, meta count, depth, pending
count and retractions. The checked process records four more samples
through 65,573. The rolling digest is diagnostic evidence only.
Across the checked session, 6 comparisons succeed through a forward,
3 at count 65,569. The shared table admits 1,656 solution-dependent
pairs and serves 2,815 hits, including projection-dependent matches.

## Remaining root work

The root issues 469,564,662 individual ticks and 19,320,437 steps
in explicit charges. Their sum agrees with the budget boundary.
The origin is the active source token at each charge.

| Token | Line | Individual ticks | Charged steps | Total |
| ---: | ---: | ---: | ---: | ---: |
| 11,452 | 676 | 210,053,343 | 9,103,920 | 219,157,263 |
| 11,570 | 684 | 215,130,239 | 9,289,668 | 224,419,907 |
| 15,690 | 930 | 58,394 | 0 | 58,394 |

Lines 676 and 684 apply `≺RespectsEquiv` in opposite directions in
`isWeaklyExtensional≺`. Together they take 90.73% of root steps.
Sample individual ticks separately at each origin, starting at
131,073 and then every 262,147 ticks. The two runs with and without
stack sampling agree on every origin count and assignment sample
including fuel. Of 1,622 stacks, 1,604 include `Unify.retry`, 1,057
include `compare_faces` and 963 include `unify_composition_system`.
These counts overlap. In 1,483 samples the assignment count is
64,654. This does not establish that two retry inputs are equal.

| First caller of Term.tick | Line 676 | Line 684 |
| --- | ---: | ---: |
| Conversion | 247 | 237 |
| Clause body | 172 | 159 |
| Restrict face operand | 74 | 91 |
| Walk a bound | 73 | 67 |
| Project copattern | 56 | 51 |
| Reduce transport | 38 | 50 |
| Other | 141 | 166 |
| Total | 801 | 821 |

## Completed controls

All 30 plain processes exited zero with identical output per root.
Use independent medians of [three runs](controls.csv) for both
metrics. A separate diagnostic run saw no successful forward,
dependent admission or dependent hit in any of these five sessions.

| Key | Root under Cubical | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | -0.187% | -0.181% |
| sn | HITs/Sn/Multiplication | +0.063% | -0.324% |
| nat | Data/Nat/Root | +0.048% | +0.423% |
| join | HITs/Join/Properties | +0.611% | +3.824% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.020% | +0.538% |

Summing the five instruction medians gives 381,501,647,167 for
base and 381,675,740,307 for checked (+0.046%). That weighting
only describes these five inputs. Join's resident set median rose
from 382,189,568 to 396,804,096 bytes. Allocation in the separate
instrumented processes rose from 5,208,767,544 to 5,210,971,376
bytes. The instrumentation differs and no cause is established.

## Reproduction

Use the pinned OxCaml 5.4.0+ox on macOS arm64. Start from clean
trees at base (`85000d26dee3d7f1d7cf533212b31c70aaa4137c`)
and checked (`7ccb4cce3679047453c2b97d1d4496106d48202b`).
Set `UPSTREAM` to Cubical `f92da774dd687f717fd0db4e095768e1b73c7a8f`.
For plain runs use the following command, changing the mode and
limit for boundary checks. For controls use 100,000,000 and the
corresponding path from the table with the `.agda` suffix.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
/usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For each Agda check use a fresh copy without interfaces and run
from its root.

```sh
agda --no-libraries --safe --cubical --no-import-sorts \
  -WnoUnsupportedIndexedMatch --guardedness -i . \
  Cubical/Relation/Binary/Order/Woset/Simulation.agda
```

For diagnostics follow the [previous tracing recipe](../2026_12_18_body_pairs/README.md#reproduction)
through wide logging on either tree before building. Use
`SOLVE23=65586` and `READ28=2492` for short Woset runs. For long
and checked use `READ28=32768`. For control diagnostics leave
`SOLVE23` unset. Use separate builds for each variant.

1. On traced base, stock and long use the two limits. For the other
   short trials apply [first](first.patch), [levels](levels.patch),
   [memo](memo.patch), [alias](alias.patch) or [alone](alone.patch)
   individually. These are experimental patches. The shipped version
   shares the saturated lambda walk and distinguishes independent
   and dependent pairs with separate constructors.
2. For census apply [the mismatch probe](census.patch) to traced
   base. In `miss38`, the first two fields give the attempted flag
   and opening cost. Each path entry after the hash gives three
   read flags, slot and operand tags. Group attempted rows by the
   first position with a zero read flag. The last entry is always
   `000,4,2,2`. To inspect the forward, read the two meta IDs and
   the source solution at this mismatch.
3. For syntax apply [the extra counters](syntax.patch) after alias.
   Sum the second field of `proj38` for successes and inspect
   `syntax38` for failures at the local limit.
4. On traced checked apply [the origin counters](origins.patch).
   `finish38` reports root flag, module steps, assignments, metas,
   retractions, pending count after leaving the module, dependent
   admissions, dependent hits, forwards and forwards at count
   65,569. `origin38` reports token, line, ticks, charges and sum.
   For stacks add [the sampler](frames.patch). Count each named
   frame once per `sample38` block for inclusive totals and use the
   first `Called from` line for the caller table.

The prefix CSV uses the first ten fields and face map after
`read28` and the first eight fields after `point23` for matching.
Subtract fuel after each image from 1.4 billion for cumulative
steps. Sum differences between the previous end and the next
start at group changes for gap costs. The long row stops its image
accounting at the last completed image. Empty cells indicate an
unreached cut or an unmeasured process counter. Allocation includes
diagnostic overhead.
