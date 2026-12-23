# Check builtin requests at the declaration boundary

After 89b2b0846 the verification inventory stopped on missing
colocated tests. Keep the cases for six extracted responsibilities
in a separate source suite. Exercise the pragmas through the
checker, including prerequisites and invalid bindings. The
arithmetic and literal suites are being reorganized separately.

The eight cases cover duplicate roles, dependent pair signatures,
coinduction order and result types, size operations, the interval
endpoint and equivalences under a bound parameter. Agda 2.8.0
with `--double-check` agreed on acceptance and rejection of the
eleven inputs. The release build passed these cases, the 132
pragma cases and the primitive differential.

Two separate probes need care. A pair with a second field of
type A instead of B first passes Agda 2.8.0. Keep the check for
the dependent field that protects primitive users. Also, given
SIZELT named Smaller, Agda accepts `small i = Smaller i` at
`S → U` but rejects `small = Smaller` for unequal relevance.
The checker accepts both. How should it represent the non-strict
binder when the operation is passed as a value?

These checks add no package files.
