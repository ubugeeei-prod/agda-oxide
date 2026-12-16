# Verify externally declared universe operations

Agda permits libraries to provide their own declarations for the
universe composition operations. An exact copy of the bundled library
is still required when processing its reserved module. Elsewhere in
Cubical mode, compare the elaborated declarations of `prim^glueU`,
`prim^unglueU` and `primFaceForall` with closed expected types. Use
the existing primitive conversion check. Match the level successor,
the partial family at both endpoints, the projection of the base
subtype and the application of homogeneous composition.

Build these constant-size types from identities in the module's
import view. Publish the subtype projection and all three operations
as interface bindings to detect collisions in either import order.
The bundled subtype projection now also requires the original source.

The external `TRANSPPROOF` binding requires a checked function with
a body. Match the dependent type of its boundary and the entire fiber,
including the target point and path orientation, before enabling the
transport rule. Other forms of witness remain unsupported.

The specifications are Agda's `Primitive/Cubical/HCompU.hs`,
`Primitive/Cubical.hs` and `Rules/Builtin.hs` in the pinned
`src/full/Agda/TypeChecking` tree.

[Verification and costs](../bench/history/2026_12_16_universe_primitives/README.md)
