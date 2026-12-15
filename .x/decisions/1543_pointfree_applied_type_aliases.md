# Recover point-free unary signatures from applied aliases

After [decision 1539](1539_applied_unary_types.md), native admission
recognised `Unary Nat Nat` as a unary signature when
`Unary A B = A → B`. With `main = suc`, erasure still assigned zero
parameters and returned a closure. Native lowering refused the argument
count and WebAssembly exposed a zero-argument export. JavaScript could
apply the returned closure and read the expected values.

For a point-free definition, ask the checked Pi view to expose an applied
alias, including one reached through a visible nullary alias. Use the
existing erasure telescope when the domain and codomain reduce to closed
names, carrying forward the binder's visibility and erasure flags.
This gives classification and export metadata the same argument to pass.

The shape probe spends an erasure visit and uses the remaining alias bound
for each reference reduction. An exhausted probe leaves the written type
available to the existing closure and scalar lowering. The supported
JavaScript and WebAssembly constant `main : Iterate 2048 Nat; main = 5`
still returns 5. Native signature exhaustion continues to report status 3.

Agda 2.8.0 checks the natural and Boolean witnesses by reflexivity. For
inputs 0, 2 and 7, the JIT, linked AOT, JavaScript and WebAssembly return
1, 3 and 8 or false, true and true. The WebAssembly exports now take one
argument. Native admission still refuses the opaque, implicit and
dependent controls. The 17 files built by `@web/generated` have identical
SHA-256 digests before and after the change.
