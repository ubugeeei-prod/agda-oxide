# Formatting service

Build source edits from the shared lossless token store and render them in one
forward build pass. The first rules trim trailing ASCII spaces/tabs and add a
final newline. Preserve indentation, line-ending spelling, literal bytes,
comments, and goal contents. Already canonical input returns its original
string.

Markup under `--html-syntax` is indented by its structure. A line inside
`html⟦ … ⟧` starts two columns per enclosing level right of the line that
holds `html⟦`. A closing tag stands at its element's level, and an attribute
on a later line of its tag stands one level deeper. `⟧` stands at the level
of the `html⟦` line. Only the blanks after a line end change, and trailing
blanks in markup text are removed. JSX drops both, so each text means the
same after formatting. Lines inside a splice keep their bytes, because a splice
is Agda with its own layout. Tests check the indentation, idempotence, and
that every text keeps its JSX value.

This is the initial formatting rule set, not a full Agda pretty-printer. It can
format lexically valid declarations beyond the currently checked subset without
treating them as checked code. Malformed lexical input is refused. Edit count
and output size are bounded; repeated substring replacement is not used.

Tests check idempotence, opaque token preservation, and continued checking of a
dependent identity. The safe model, over blanks, line ends, and other bytes,
proves that the output is canonical, that canonical text is exactly what
formatting leaves unchanged, that formatting twice equals formatting once, that
only blanks are deleted and at most one final line end added, and that the
output is at most one byte longer than the source. Those bounds hold for
sources without markup, because markup indentation can insert blanks. For
markup, the model takes lines that carry their levels. It proves that
indenting twice equals indenting once, that every line keeps its ink, and that
lines inside splices and comments are unchanged. It also proves that changing
the leading blanks of a text's later lines leaves the JSX reading unchanged,
and that removing trailing blanks twice equals removing them once. It does not
prove that the OxCaml code computes the levels from the tokens. It does not establish
complete Agda layout preservation or implementation refinement.
