# Keep the arithmetic lessons self-contained

The JavaScript interpreter separates the three arithmetic and comparison
operations from the heap. They return a possible value. One proof covers
returning that value in the original heap or signalling a type error.
The three growth lemmas, fuel and property laws and executable examples
continue to use the same public operations.

Prime factorisation uses the Euclidean algorithm and its Bézout
coefficients. Five unrelated blocks of lemmas, including uniqueness
of the GCD, were also present verbatim in `gcd_bezout.agda`. That
lesson retains those proofs. The factorisation lesson still proves
existence, Euclid's lemma and uniqueness up to permutation.

The linear program builds a vector of the required length as it scales
fractions, carrying the product of preceding denominators. A negative
numerator or wrong length still rejects the certificate. The simplex
tableau reads a basic value by walking the basis and rows together.
Weak duality and the independent optimality checker are unchanged.

Each original file and menu entry still works alone. All three passed
Agda 2.8.0, each of the four Ag2O evaluation modes with one million steps,
the native Playground alias and the existing JavaScript and Wasm snapshots.
Chromium checked each selection after the page went offline.
