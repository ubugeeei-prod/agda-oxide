# Infer the arguments of quoted map

The [alternating controls](controls.tsv) checked Layered.Presheaf with
one job in reference mode using the mech-type-theories and standard library
source roots. All eight release runs reported 149 definitions. A used
`86ff1d4a7` with the presheaf fix. B also included the
[binder and quotation changes](../../../decisions/2644_quoted_map.md)
and intervening warning changes through `4971ed53c`. Mean user CPU was
1.1075 and 1.1100 seconds. Peak resident sizes were 198,524,928 and
199,344,128 bytes. This control does not isolate the cost of quotation.
