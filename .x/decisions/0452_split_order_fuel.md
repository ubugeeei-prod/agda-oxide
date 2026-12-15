# Clause-matrix evaluation needs no more fuel than its patterns

The split-order model in
[`clauses.agda`](../../agda-oxide/semantics/elab/clauses/clauses.agda) (record
0423) evaluates a clause matrix with fuel. `closed-first-match` showed
that, on closed arguments, both split orders return the first matching
clause unless the fuel runs out. Nothing bounded the fuel, so the
out-of-fuel case stayed open.

The new section measures a matrix by the number of constructor patterns
in all its rows. It proves:

- `split-size`, `step-size`: splitting a row never adds a constructor
  pattern. When the split cell holds a constructor pattern and a
  constructor value (`Opened`), the row is dropped or loses that pattern.
- `step-le`, `step-lt`: a matrix step never grows the measure and
  shrinks it when the first row's split cell is opened.
- `eta-size`, `cut-set`: eta expansion of a neutral record value changes
  values only and opens the split cell.
- `locate-cut`, `locate-con`: the cell `locate` finds is the one `cut`
  returns, and it holds a constructor pattern.
- `enough-fuel`: with fuel above the measure, `eval` never returns
  `out-of-fuel`, in either split order.
- `closed-total`: so on closed arguments, `eval` with that fuel equals
  `first-match`, with no out-of-fuel case.

The measure is about the model. It does not bound the case-tree
construction in `clauses.ml`, which has its own limits. Types, absurd
and literal patterns, and the case-tree data structure remain outside
the model, as before. This is a specification proof about the model, not
a refinement proof of `clauses.ml`.
