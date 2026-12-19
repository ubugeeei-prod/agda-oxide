# Allow a macro to test whether a signature exists

Agda 2.8.0's `tcGetType` calls `constInfo`, which raises
`Unquote.UnboundName` if lookup fails. Cubical Mini's show derivation
uses `catchTC` to decide whether to declare its instance. The same name
is reserved before the query and available after `declareDef`.

For `getType`, report a recoverable lookup failure for an entry in the
current generation's reservation table. Keep normal name checks after
declaration. Catching this error leaves all declaration and definition
obligations intact. Other unsupported uses of reserved names are unchanged.

Agda 2.8.0 and the release checker accepted the before-and-after query
and computed the generated natural number. A direct missing query fails
with the unbound name in both. Catching the error and returning without
declaring the name also fails the generated name check. The reflection,
quotation and elaboration suites passed. The next operation required by
the derivation is `formatErrorParts`.

[Release control](../bench/history/2026_12_19_reflected_name_lookup/README.md)
