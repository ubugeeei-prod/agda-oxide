# Check unreachable absurd clauses

`Clauses.check_absurd_clauses` checks each absurd clause on its own
before coverage. It requires every absurd pattern to name an empty case.
It then restores the clause's `used` flag. When an earlier clause already
covers the case, coverage leaves the clause unused. The definition was
then refused as "unreachable and was not checked", although the absurd
check had passed:

```agda
g : (b : Bool) → b ≡ true → Bool
g false ()
g true refl = true
g false ()
```

Agda 2.8.0 accepts this with `UnreachableClauses` at 8:1. It rejects
`g true ()` in the same position with `ShouldBeEmpty`.

`check_unreachable_clauses` now runs the absurd check on an unused
absurd clause. A clause that passes is reported as unreachable at its
own position, and a clause that fails still raises the absurd-pattern
error. The check also covers the with-functions of
[`2271`](2271_unreachable_with_clauses.md).

## Evidence

* All four mutants from the differential run that made an absurd clause
  unreachable now match Agda. They come from `atom_forms`, `statements`,
  `incremental` and `markdown/escape`.
* The 3,000-case coverage differential
  ([`0651`](0651_check_unreachable_clause_bodies.md)) had tolerated 16
  unreachable-clause refusals of Agda-accepted inputs. With this change
  and 2271 there are none. The test now requires every case to agree with
  pinned Agda.
* A new reachable-rows case accepts the unreachable empty clause above
  and rejects `g true ()`.
