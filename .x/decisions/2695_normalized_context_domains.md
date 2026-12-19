# 2695. Reflect normalized domains in getContext

Agda Prelude's coprimality tactic requests normal forms and inspects
each hypothesis. Returning opaque domains under that request prevents
it from identifying even a closed type alias.

Normalize each variable's domain in the context preceding that binder.
Its de Bruijn indices refer to this prefix. Continue omitting solved
pattern slots. Keep domains opaque when normalization is off, reductions
are restricted, a domain contains withheld syntax or its normal form
cannot be represented.

Agda 2.8.0 and the release checker see Nat under a normalized alias and
index zero for the second binder's dependency on the first. Both reject
the alias head and index one under normalization. Without normalization
the checker reports unsupported inspection. The [replay](../bench/history/2026_12_19_normalized_context/README.md)
covers the prior examples. Numeric.Rational advances through the first
coprimality tactic on line 50. The following goal is still open when
the macro starts. Delaying all syntax arguments let a macro that
rejects open goals incorrectly succeed, so that approach was discarded.
