# Read unqualified declaration names in source order

Fixity and unquote declarations both consume consecutive visible `Lex.Name`
tokens. Share that loop in `unqualified_names`. Take each token before the
recursive call and use `[@tail_mod_cons]` to build the result in source order
without a reversed list. Keep `unfolding` separate because it accepts qualified
names.

The caller still decides whether an empty list is valid and which token to
report. Only `unquoteDecl data` takes one mandatory datatype name followed by
an optional `constructor` keyword and zero or more names. The existing parser
accepts an empty constructor list. This change leaves that behavior intact.

## Checks against 5022dd6e2

Run the old and new native parsers over 1,400 tracked Agda files under
`.x/fixtures/owned` and 5,400 combinations of six declaration prefixes, six
separators, fifteen name sequences and ten endings. These include comments,
layout boundaries, incomplete declarations, qualified names and invalid UTF-8.
Both runs parsed 1,870 inputs and rejected 4,930. A byte comparison of the
serialized source, token kinds and locations, lexical diagnostics and either
the concrete file fields or exact parser diagnostic matched. Successful
parses retained their input token owner.

Under `OCAMLRUNPARAM=l=32768`, a fixity and an unquote declaration each
retained 100,000 name tokens in order. The fixity used one node at depth one.
Setting either limit to zero still raised `Resource_exhausted`.

## Parser cost

On an Apple M5 Pro with OxCaml 5.4.0-ox9, repeat these lines 1,000 times,
scan once per process and reuse the tokens for `Parse.parse`. After eight
warmups and a full major collection, measure CPU seconds for 100 calls and
allocated bytes per call. Alternate which executable goes first in each
pair. All versions returned the same 4,000 declarations.

```agda
unquoteDecl f g = m
unquoteDef h = n
unquoteDecl data D constructor c d = o
infixr 5 _∷_ _++_
```

| Pair | Original | Shared loop with reversal | Original | Direct construction |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 0.194385 | 0.193899 | 0.207190 | 0.207436 |
| 2 | 0.189541 | 0.185020 | 0.199140 | 0.186893 |
| 3 | 0.186337 | 0.197218 | 0.211750 | 0.202819 |
| 4 | 0.189129 | 0.206426 | 0.208426 | 0.209285 |
| 5 | 0.186353 | 0.202661 | 0.209046 | 0.208413 |
| 6 | 0.183529 | 0.201172 | 0.204452 | 0.207622 |
| 7 | 0.197759 | 0.190656 | 0.205556 | 0.210773 |

The first trial saved 24,000 bytes per parse and increased median CPU time
by 4.3%. Direct construction reduced allocation from 1,348,201 to 1,156,201
bytes per parse. Its median time was 0.207622 s against 0.207190 s (+0.2%).
The allocation saving is repeatable. The timings do not establish a speedup.
