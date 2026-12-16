# Cubical module quantities and interval domains

[Decision 2196](../../../decisions/2196_cubical_domains.md)

Use pinned Mini, OxCaml 5.4.0+ox, one job, reference evaluation and
fresh processes in ABBA order. Both versions returned the same checked
paths and counts. Equiv.Base had 56 definitions, HLevel.Base 60 and
Isomorphism 66.

| Change | Module | Wall s A / B | Peak RSS bytes A / B | Retired instructions A / B |
| --- | --- | --- | --- | --- |
| Module | Equiv.Base | 0.22, 0.23 / 0.23, 0.23 | 37306368, 37289984 / 37306368, 37273600 | 2147261516, 2142295175 / 2142804523, 2142590316 |
| Module | HLevel.Base | 0.21, 0.21 / 0.21, 0.21 | 35520512, 35569664 / 35553280, 35520512 | 2003118602, 2004076678 / 2004184357, 2003927744 |
| Domain | Isomorphism | 0.55, 0.54 / 0.54, 0.54 | 61734912, 61767680 / 61718528, 61751296 | 5369094492, 5368566652 / 5368786361, 5368634970 |
| Domain | HLevel.Base | 0.22, 0.21 / 0.21, 0.21 | 35602432, 35422208 / 35602432, 35520512 | 2004138455, 2003571366 / 2003938037, 2003582594 |

The module comparison used 1dca7271 and the source change in 7c6f5519.
The domain comparison used ae15c4a9 and the source change in 557d4690.
Timing differences are at most one timer increment.

Agda 2.8.0 with double checking and all Ag2O modes agree on three
positive and four negative module controls including forbidden ordinary
uses of erased values. Agda accepts a separate repeated annotation
with a warning while the local parser rejects it. The interval controls
agree on three accepts and six rejections, including a shared domain,
a hidden binder, use at the wrong type and unresolved holes.
