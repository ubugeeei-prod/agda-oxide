# Defer nested actions on dependent maps

The two whiskering operations in Meta.Variadic apply a map
under another map. The inserted implicit parameter has an open
type until the result of the outer application is checked. Instance
lookup must wait because that parameter could supply fields.
Checking the inner action immediately tries to apply a function
whose modality is still unknown.

In cubical mode postpone a binary operator operand when its
expected type has an implicit parameter of unknown type followed
by an explicit argument whose type is an open family applied to
that parameter. Keep the parsed tree. The operator token alone
would lose the operands and the original grouping. Replay under
the saved scope through the ordinary checker, including on forced
retry. Only checking as an operand can schedule this delay.

Agda 2.8.0 and the checker accept the nested map over natural
numbers and reject a Boolean map at that position. All 155
expression cases passed. The [package replay](../bench/history/2026_12_19_nested_actions/README.md)
checks both whiskering operations on the original source after
the [universe fixes](2613_variadic_levels.md). Other implicit
function shapes still use the ordinary insertion order.
