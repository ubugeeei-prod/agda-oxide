# Binary composition inference

Compare `f81a0c6a` with [producer-first planning](../../../decisions/0828_binary_composition.md)
on Darwin arm64 with the pinned OxCaml 5.4.0+ox development build.
Use fresh processes running `agx check --jobs 1 --include "$src" "$src/Data/Nat/Properties.agda"`
on the pinned standard library source directory. Check exit status and
exact output including 2,099 definitions on every run. Alternate which
executable runs first and discard two warm-up pairs.

The median of nine [elapsed times](times.csv) rises from 414.00 to
418.80 ms (+1.2%). Other builds ran concurrently. This is a control
for application checking overhead. The newly accepted rational proofs
have no successful baseline to time.
