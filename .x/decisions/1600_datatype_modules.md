# 1600. Separate datatype headers and cubical constructor checks

The code that opens and reopens a datatype header and checks its
indices precedes the independent rules for recognizing constructor faces.
Give each group a module and expose both through Datatypes. The remaining
entry point checks the constructor levels and installs the declaration.
The three units retain the original definitions in order.

Keep the original proof controls in datatypes.agda. Add a closed level
model showing that the size exception preserves all other comparisons
and a model of the successor rule at the interval boundary. The safe
models passed Agda 2.8.0 double checking and all four Ag2O modes.

The six test modules share a single executable. Every registration kept
its place and the 82 progress lines match the baseline. All 17 proof
controls passed. The longest file is 625 lines.
[Timing and footprint](../bench/history/2026_12_15_datatype_modules/README.md)
include the repeatable increase in peak memory of the test executable.
