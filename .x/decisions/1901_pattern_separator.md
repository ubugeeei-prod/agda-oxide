# 1901. End a bare pattern directive at the record separator

Agda Core uses `pattern; no-eta-equality` in Reduce and TCM.TCM.
Agda 2.8.0 allows a lone pattern directive before another directive
in [the record grammar](../fixtures/git/agda/src/full/Agda/Syntax/Parser/Parser.y#L1823-L1843).
Use the same branch for the explicit semicolon and the layout boundary.
The block parser owns the separator. Other tokens still start a pattern
synonym and must supply the name.

The parser regression failed before this change. The new tests check
both directive tokens, comments, malformed input, and matching on a
recursive record. All 116 parser, 48 clause and 41 record cases passed.
Agda 2.8.0 and four Oxide modes agree on a no-eta Box with and without
the directive, on a malformed synonym, and on upstream Issue334b and
Issue2308. The two package files now reach the missing implicit argument
in Scope.Core at 66:7. Neither is counted as covered.

[Pattern synonym measurements](../bench/history/2026_12_15_pattern_separator/README.md)
