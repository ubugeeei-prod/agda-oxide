# 1168. Check the equality erasure primitive under --without-K

Agda 2.8.0 [checks the declaration of primEraseEquality](https://github.com/agda/agda/blob/v2.8.0/src/full/Agda/TypeChecking/Primitive.hs#L540-L578)
even under `--without-K`. It warns that this combination is inconsistent.
With `--safe` it rejects the combination unconditionally. The agda-unimath
library opts out of the ordinary warning through its library flags.

Apply this policy where the declaration is checked. Route the ordinary
warning through the module's warning mode so it can be suppressed or
promoted. Raise the safe-mode error independently of that mode. Keep the
checks of the equality family, reflexivity constructor and full primitive
signature before installing the existing kernel operation.

Erasure still compares only supported untyped endpoints. Equal literals,
matching constructor trees and the same bare variable can reduce to
reflexivity. Unknown endpoints keep the primitive stuck. In particular
the primitive cannot return the incoming proof as a fallback. The
[function eta restriction](0664_delay_equality_erasure_until_eta_contraction.md)
still applies.

The [controls and timings](../bench/history/2026_12_14_equality_erasure/README.md)
cover the opt-out used by the library. Later dependencies still need
independent inference work.
