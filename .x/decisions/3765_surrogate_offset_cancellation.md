# Cancel the two surrogate offsets symbolically

The workspace self-check stopped at the type of `combines` in
`wasm/surrogates.agda`. The standalone reference check at daec8fc8d
also exhausted the default budget. Adding 55296 or 56320 on the left
of a variable exposes thousands of successors before subtraction.

Put the variable on the left instead and prove cancellation for every
natural offset by induction. This changes how the two encoders reduce
on open terms. No other specification imports them. Their results on
natural inputs, the decoder, the unconstrained round trip statement
and the Wasm implementation stay the same.

Agda 2.8.0 accepted the safe specification. All four evaluators at
daec8fc8d checked its twelve definitions at default limits. Whether
the checker can handle the original reduction economically remains
open.
