# Split the parser by syntax form

Keep recursive expression and application parsing in Grammar. Its private
modules own token lookahead, individual atom forms, lambdas, statements and
markup. Parse delegates pattern synonyms and syntax declarations to
Notation. Each new module has a colocated specification and test file.
The new Agda models cover delimiter adjacency, clause ends, final matches,
markup roots and parameter labels. They describe these rules independently
of the native implementation.

The test executables still register the same cases in the same order. Share
the cursor and diagnostic helpers within each executable. The largest
implementation or test in the parser now has 628 lines.

## Checks against 206ffd917

- The inferred Grammar signature and the Parse interface matched the
  originals. Both executables emitted identical progress traces for the
  37 grammar and 55 parse cases. Their case bodies matched after ignoring
  whitespace and the final registration separator.
- Run the targeted parser, source and source-case tests serially. Check the
  six new Agda specifications with 2.8.0.2, `--safe --without-K --double-check`.
- Extend the [module comparison](1579_module_bodies.md) with 1,920 inputs
  covering six prefixes, forty expressions and eight suffixes, including
  malformed markup, lambdas and do blocks. Compare source bytes, tokens
  including EOF, diagnostics, concrete syntax and resource outcomes. All
  38,983 serialized results matched, with 10,292 successful parses, 28,689
  errors and two limits.
- For thirteen inputs vary depth from 0 to 10 and nodes from 0 to 64.
  Both builds returned 2,798 successes, 2,432 errors and 4,065 limits.

## Native measurements

An initial split captured callbacks on 1,405 inputs, increasing allocation
by 200,440 bytes across the corpus. Keep the idiom loop beside application
parsing and pass closed readers for layout clauses and statements. In the
final comparison no input allocated more. The 360 reductions totalled
88,864 bytes. In particular, a `λ where` clause saves a 32-byte partial
application. The intermediate split still cost 1.45% median CPU on the real
file. After `Cursor.kind` establishes a visible name, match its spelling
directly to avoid repeating the layout check.

Use OxCaml 5.4.0-ox9 with `-O3 -opaque` on an Apple M5 Pro. Link the old
and new parsers in one process and reuse the same scanned tokens. Warm
each eight times, collect the major heap before each pair, then alternate
the order over 20 batches of eight calls. The table shows CPU milliseconds
before/after and the change between medians, including the increases on
lambda and markup.

| Input | Work per parse | Bytes before | Bytes after |
| --- | --- | ---: | ---: |
| plain | 300 applications of `f g x` | 242,602 | 242,602 |
| lambda | 300 nested typed and untyped lambdas | 509,002 | 509,002 |
| atom | 300 records with named arguments and idiom brackets | 576,202 | 576,202 |
| block | 300 two-statement do blocks | 414,202 | 414,202 |
| markup | 300 elements with an attribute, splice and child | 368,706 | 368,706 |
| notation | 150 pattern synonyms and 150 syntax declarations | 161,602 | 161,602 |
| where | 300 one-clause `λ where` expressions | 193,402 | 183,802 |
| real | Pinned standard library `Data/List/Base.agda` | 424,842 | 424,842 |

| Input | Change | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| plain | -8.70% | 33.338/30.600 | 33.517/30.793 | 33.733/30.717 | 32.835/30.422 | 32.290/29.432 | 33.824/30.379 | 33.906/31.425 |
| lambda | +1.03% | 52.300/53.188 | 51.532/51.266 | 52.592/52.766 | 51.556/51.793 | 54.361/54.527 | 53.456/53.909 | 53.168/53.135 |
| atom | -1.12% | 89.454/87.625 | 87.364/86.630 | 87.527/86.059 | 87.062/86.320 | 87.085/85.909 | 85.108/84.360 | 86.593/86.112 |
| block | -3.81% | 57.446/55.143 | 55.006/52.768 | 56.316/54.363 | 56.596/54.173 | 56.156/54.151 | 56.012/54.089 | 56.989/54.709 |
| markup | +0.79% | 47.342/48.019 | 47.798/48.378 | 47.044/47.048 | 45.716/45.968 | 45.554/45.894 | 45.406/45.842 | 45.959/46.324 |
| notation | -1.00% | 31.907/31.531 | 31.880/31.652 | 32.526/31.752 | 31.972/31.617 | 31.170/30.529 | 32.290/31.768 | 32.557/31.811 |
| where | -3.90% | 27.177/26.699 | 27.263/26.116 | 27.839/27.447 | 28.017/26.974 | 26.379/25.869 | 26.575/25.675 | 26.437/25.956 |
| real | -4.23% | 61.994/59.718 | 65.172/61.091 | 64.306/61.200 | 63.739/58.966 | 63.553/60.862 | 61.822/57.112 | 63.374/61.433 |
