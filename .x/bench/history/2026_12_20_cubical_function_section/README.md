# Apply the result of a higher inductive recursor after composition

The [recursor rule](../../../decisions/2859_function_section.md) checks a seven-definition source example
and rejects a different final argument. Agda 2.8.0 and all four
release modes agree. The earlier build stopped at the positive
example's endpoint. Reference mode retains all 55 definitions
of Cubical/Talks/EPA2020.agda at
f92da774dd687f717fd0db4e095768e1b73c7a8f. No ledger change.

[Alternating controls](controls.tsv) checked 34 definitions of
Cubical/HITs/KleinBottle/Properties.agda using pinned OxCaml,
release, reference mode, compact diagnostics and one job. Mean user
time rose from 2.5075 seconds on a988f2fab to 2.5175 on B. Peak RSS
fell from 315506688 to 315080704 bytes. Other checks ran concurrently.
