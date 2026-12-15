# Projection copies and six more package roots

The [previous ledger](../2026_12_15_logical_relation/README.md)
plus [Class.Group](../2026_12_15_instance_projection_captures/additions.txt),
[four ReflexiveGraphs roots](../2026_12_15_type_topology_reflexive_graphs/additions.txt)
and [Reflexivity](additions.txt) gives 3,494 unique paths, all in the
same 9,424-entry manifest. The respective project totals are 94/98,
436/1,035 and 283/472.

Reflexivity at fbe73619 with standard library 2a5a0dec passed Agda 2.8.0
and all four evaluators at default limits with one job. The compact
outputs matched byte for byte (1,162 definitions). The prior checker
failed termination at line 44. Unary is still blocked at line 125.

## Checking existing direct opens

Repeat the mutual functions from the first termination shape test
250 times with fresh names and the same Tree and Branch declarations.
Agda and both development builds accepted all 756 definitions.
Eight alternating macOS time -lp process pairs per run compare 8a372226c
(tcbase) with this change (ft5) on the pinned compiler, one job and
compact diagnostics. Every pair gave identical output.

In the [first run](forwards.csv), one candidate process took 0.77 s.
Mean wall time increased from 0.025 to 0.1175 s and retired instructions
rose 1.14%. The [repeat](repeat.csv) measured 0.02875 to 0.0325 s and
+0.05% instructions. Mean user time was 0.01125 s for all four series.
Mean peak RSS fell 0.81% and 0.72% respectively. These short timings
do not establish a speedup.
