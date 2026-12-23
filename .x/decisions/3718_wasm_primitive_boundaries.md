# Exercise the extracted Wasm primitive operations

The split in 8d0922e47 left the primitive emitter without a
colocated test. Use the existing JavaScript comparison for both
string representations. Check the sign bit after negation and
subtraction, including a second negation. Pass values one full
Unicode range above both ends of the surrogate block and their
immediate neighbors through the character conversions.

The release Wasm suite ran under Node 26.13.1. These are backend
comparisons and add no package roots.
