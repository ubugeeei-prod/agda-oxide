# Inspecting checked signatures

Compare the 59f0b3c14 checker (rfinal) with the getType change on that
tree (gettype). Both are development builds using OxCaml 5.4.0+ox on
arm64 macOS. Run eight alternating pairs under `/usr/bin/time -lp`
with `check --jobs 1 --diagnostics compact RoundTrips.agda`.

Use the getType test's imports, Alias and value declarations with
`module RoundTrips where`. Replace the inspect function and everything
after it with the following group for each index from 0 through 149,
changing both suffixes together.

```agda
t0 : Set
t0 = unquote λ h → bindTC (getType (quote value)) (unify h)
p0 : t0 ≡ Nat
p0 = refl
```

Agda 2.8.0 double-checked the generated source. All 16 processes
reported 302 definitions with identical output. This measures clients
that could already pass a signature back to unify without inspecting it.
The [samples](samples.csv) include a large first pair. Median wall time
was 10 ms on both sides at 10 ms resolution. Five pairs retired more
instructions after the change, with differences under 1% in each of
those pairs. No throughput improvement is established.
