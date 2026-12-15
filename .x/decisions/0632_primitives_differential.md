# Primitives differential

The proof lane compares generated programs with pinned Agda 2.8.0. This
record covers the primitives on natural numbers, characters, strings,
integers, and words. Each one reduces by its own code, and a wrong
reduction accepts a false equation by `refl`.

## What is tested

The "primitives differential" case in
[`pragmas_test.ml`](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
generates 3,000 modules from seed 1. Each has one to five equations
proved by `refl`, drawn from sixteen templates. One time in four the
right-hand side has one mistake: a value off by one, a negated Boolean,
swapped strings, a reversed character list, or a wrong `Maybe`:

- `+`, `*`, and `-` below 200, `==` and `<`, and `div-helper` and
  `mod-helper` on arbitrary small arguments, against values computed by
  the generator;
- `primCharToNat` of eighteen characters, including escapes such as
  `'\DEL'`, `'\160'`, and `'\n'`, and letters outside Latin-1;
- `primNatToChar` at both sides of the surrogate range, at `0x10FFFF`,
  and above it, where Agda wraps modulo `0x110000` and replaces
  surrogates with `U+FFFD`;
- `primStringAppend`, `primStringToList`, `primStringFromList`,
  `primStringEquality`, `primCharEquality`, `primStringUncons`,
  `primShowNat`, and `primShowInteger` of `pos` and `negsuc`;
- `primWord64ToNat (primWord64FromNat n)` and `2ᵏ * 2 ≡ 2ᵏ + 2ᵏ` for
  k up to 39.

Two templates leave the answer to the oracle. One applies a character
class (`primIsLower`, `primIsDigit`, `primIsAlpha`, `primIsSpace`,
`primIsAscii`, `primIsLatin1`, `primIsPrint`, `primIsHexDigit`) to one
of the eighteen characters and states a random Boolean. The other applies
`primToUpper` or `primToLower` and states a random candidate. A third
gives `primShowChar` or `primShowString` either Haskell's escapes or the
text unchanged. Pinned Agda 2.8.0 shows `'λ'` and `"λ"` without
escaping them, keeps `ß` under `primToUpper`, does not count `'٣'` as a
digit, and counts `'\160'` as a space.

Pinned Agda 2.8.0 accepts 1,251 cases and rejects 1,749, all with
`UnequalTerms`. agx agrees on every case.

The test pins the verdicts and the digest of the sources.
`AGX_PRIMITIVES_DUMP`, `AGX_PRIMITIVES_SEED`, and
`AGX_PRIMITIVES_COUNT` write the cases of another seed to a directory
with agx's verdicts.

## What is left out

agx refuses floating-point literals ("unsupported: floating-point
literals"), and its `Float` primitives do not reduce:
`primFloatPlus (primNatToFloat 1) (primNatToFloat 2) ≡ primNatToFloat 3`
by `refl` is accepted by pinned Agda and rejected by agx. These are wrong
rejections, so `Float` is not generated. Natural literals from 2⁶² − 1
up are a resource error in agx (`literal is outside the supported
range`), and so are results that would overflow. That bound is a
documented refusal, not a semantic answer, so the generator keeps
numbers below it.

This is executable conformance evidence on generated inputs. It does not
cover `Float`, reflection's `Name` and `Meta` primitives, or
`primStringToListInjective` and the other injectivity primitives.
