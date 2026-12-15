# Inductive record pattern binders

Repeat get and project from the new binder test 320 times with
fresh function names on the Nat field example, omitting the explicit
inductive directive so both checkers accept the input. Agda 2.8.0
and both pinned OxCaml development builds check 963 definitions.
Compare c22aa1a44 (base) and the new binder guard (ec2) using eight
alternating macOS time -lp pairs, check --jobs 1 --diagnostics compact.
Every pair produced identical stdout.

The [raw samples](binders.csv) give mean wall times of 32.5 and
26.25 ms and user times of 10 ms each. Mean peak RSS fell 0.13% and
retired instructions fell 2.33%. Process timing granularity and a
shared host limit interpretation. This measures the shared path. The
previous build rejected the inductive variant at the first binder.
