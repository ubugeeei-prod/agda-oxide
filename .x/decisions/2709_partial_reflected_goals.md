# 2709. Preserve known arguments of a restricted goal

The HLevel derivation macro asks for the index of an excluded function.
The index is already fixed while the carrier and its universe await
the rest of the application. Quoting a normal form can unfold the
very definition that the macro excluded.

Keep a partial quotation of the checked application alongside the
withheld goal. Reuse it only in its original context under an exclusion
of that head. Preserve unknown arguments through the existing typed
stand-ins and their rollback table. Continue to check the result of
unquoting and require every implicit argument to be solved.

The first alternatives issue typeError with the reflected definition
as a message part. A catchTC handler gets no message. Mark the protected
computation lexically and omit rendering that part only there. Keep
escaping messages, debug output and formatErrorParts on their own paths.

Agda 2.8.0 and the checker recover the index 3, reject equality with 4
and reject an unsolved carrier. An uncaught attempt to show the withheld
term remains unsupported. See the [checks](../bench/history/2026_12_19_cubical_mini_hlevel/README.md).
