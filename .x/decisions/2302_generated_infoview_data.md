# 2302. Distinguish the generated infoview data from authored modules

Dune's recursive glob sees the bridge's generated infoview_assets.ml in
the check-rule sandbox. A clean source tree does not contain that file.
The difference made lint request a nonexistent infoview_assets.agda.

Classify only the bridge rule's exact output as generated data in the
implementation list. Leave the source traversal and I/O checks intact.
Bridge tests compare the embedded strings to the actual page assets.
The inventory regression keeps bridge.ml and a same-named source in
another directory subject to the ordinary proof and test requirements.

The release lint alias, verification formatting, all four inventory
cases and the line limit audit passed.
