# Separate JavaScript names, runtime and emission

Keep the public `Js_emit` interface and the order of module emission.
`Js_names` chooses JavaScript identifiers and export names and writes
the TypeScript declarations. `Js_runtime` holds the runtime source,
Unicode tables and literal representations. Expression and statement
emission, inlining and assembly remain in the 622-line driver.

Keep the executable's sample and fixture modes. All seven original
sample cases run in order with Node 24.22.2. Two new cases cover
reserved and Unicode names and the distinct exports of `a-b` and `a_b`.
Run the owned `nat`, `recursive_nat`, `opened_fields` and
`candidate_constructors` snapshots through the fixture entry point.
The original samples and a 1,024-function program emit identical ES
modules and TypeScript declarations, 249,412 bytes across six files.

The constructor object model stays in `js_emit.agda`. Re-export the
number and bigint results from `js_runtime.agda`. The new name model
proves the first unoccupied position is fresh for a finite sequence of
candidate spellings. Upstream Agda and all four checker modes accept
these three files. Dune installs them together. Remove the two previous
migration ceilings.

[Measurements](../bench/history/2026_12_15_javascript_emission/README.md)
