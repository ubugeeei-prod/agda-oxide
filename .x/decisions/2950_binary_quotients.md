# 2950. Check binary functoriality of set quotients independently

The quotient exponent module recorded in decision 2946 precedes a
chain of fourteen unrecorded paths. Use the dependency order to find
candidates, then rerun binary functoriality alone, starting a fresh
process for every mode. Its import tree checks without shared results
from any earlier root.

The exploration also reached checking budget exhaustion in
grothendieck-groups and quotient-groups. Both remain outside the
successful paths. Can sharing repeated renamings reduce their work? See the
[measurements](../bench/history/2026_12_21_binary_quotients/README.md).
