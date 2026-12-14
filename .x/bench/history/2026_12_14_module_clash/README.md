# A duplicate module in Presheaf.More

[Decision 1270](../../../decisions/1270_module_clash.md) · [Reduced modules](cases.tsv) · [Samples](samples.tsv)

[More.agda](https://github.com/um-catlab/cubical-categorical-logic/blob/add2d472778c51a4b16d781a1ab71c4fae0550a1/Cubical/Categories/Presheaf/More.agda#L55)
declares `PresheafNotation` after opening
[Base.agda](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Categories/Presheaf/Base.agda#L51),
which already exports it. Agda 2.8.0 reported `ShadowedModule` at
55:8, citing Base at 51:8, in the [dependency comparison](../2026_12_14_project_dependencies/README.md).
The earlier Ag2O accepted it. The candidate rejects it at 55:8 with
`duplicate definition of module PresheafNotation`. This confirmation
changes no coverage count.

Set `LOGIC` and `CUBICAL` to checkouts of the two linked revisions and
run `ag2o check --jobs 1 --diagnostics compact --include "$LOGIC" --include "$CUBICAL" "$LOGIC/Cubical/Categories/Presheaf/More.agda"`.
The SHA-256 digests were
`d1b79829e19af48ec7cd149e5de4402d36a383be8274d1e5a99f7eed7479c344`
for More and
`70aeed44ad7f8dd507e04ed46cdb8df223c4018a5ad1df0255273d1b387c492d`
for Base.

## Differential checks

Agda 2.8.0 accepted 29 and rejected 32 reduced modules. The candidate
agreed on all 61 in all four modes with identical output across modes.
It corrected 29 false acceptances and two false rejections. The latter
are independently imported paths that previously disappeared when a
local section or alias shared the import prefix.

In the table, replace each literal `\n` in the last column by a line
break and add a final newline. Write each source to its target file.
Provide the following three dependencies as `Library.agda`, `Other.agda`
and `Pkg/File.agda`, respectively.

```agda
module Library where
module M (A : Set) where
  T : Set
  T = A
module N where
  t : Set₁
  t = Set
private
  module P where
    Nothing : Set₁
    Nothing = Set
value : Set₁
value = Set
```

```agda
module Other where
module M where
```

```agda
module Pkg.File where
module M where
```

Compare `agda --no-libraries --double-check -i . TARGET` with
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE --include . TARGET`
in reference, cached, native and projection modes. The table gives exit
codes and the candidate diagnostic. Both the original project baseline
and a build with the unrelated evaluator changes of decision 1263 gave
the same baseline statuses on these cases.

## Equal-output control

The paired binaries used OxCaml 5.4.0+ox on Apple M2 Max with the same
dependencies from `0888997f` and decision 1263. Only `declarations.ml`
differed. Compile it with `-O3 -opaque -zero-alloc-check all` and link
the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Start `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
```

Append the following for each suffix `N` from 0 through 149.

```agda
module BoxN (A : Set) where
  T : Set
  T = A
module WrapN (A : Set) = BoxN A
data DN : Set where
record RN : Set where
```

Agda double checked the control. Warm up each binary once, then run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`, repeating the order before, after,
after, before four times. Every process reported 750 definitions
eight times with identical stdout.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.145 | 0.130 |
| User seconds | 0.060 | 0.060 |
| Allocated bytes | 73,141,848 | 73,679,448 |
| Peak RSS bytes | 23,535,616 | 23,126,016 |
| Retired instructions | 1,117,256,506 | 1,123,607,505 |

On this declaration-heavy control allocation rose by 0.74% and
retired instructions by 0.57%. The elapsed times overlap across
samples. No speedup is inferred.

| Input | SHA-256 |
| --- | --- |
| Control | `ce843a09bc1fcb1f4ff01867dbdf872e3160af713380eca2131e52bd3bb5b775` |
| Paired baseline | `a3228d12ea277273b0eab0b8186f50ab9430a62af9ce7619bbdc3bb8fec30a33` |
| Paired change | `d1c93715e0f31e9039845ef0b279c7a1cf461a8ce000eeaf03c29070107293ae` |
| Project baseline | `990dda36195c1c01f9adbe1ca8d6dae22cd40cf450a51684e2bff224844f69f5` |
| Paired dependencies before the scope change | `b3fa799429a751d5f42990fd31600446c1363af1b0a19f10f53acd2773226b9a` |
| Scope candidate | `72c5d207e960062d8b0c4cbecf93534a0ede299fac419d5096cbf84d8804674e` |

## Primitive and filtered imports

A direct `import Agda.Primitive as L` also reserves the module name
`L`. Give the built-in scope the same identity as the source module.
Explicit import provides this binding even with `--no-import-sorts`.
That option continues to disable the implicit import. A `using` list
also keeps the original module identity and telescope even when the
selection is empty. This lets repeated selections of the same module
agree, preserves disjoint qualified lookups and rejects opening two
different modules through a shared alias.

The [additional cases](primitive.tsv) use the same procedure and
dependencies as the first table. Agda 2.8.0 accepted 23 and rejected
35. The earlier section check still accepted 32 of the latter. With
the primitive and filtered import changes, all four modes agree with
Agda's verdicts on the 58 cases, half with `--no-import-sorts`. The
combined binary also reproduced the verdicts for all 119 cases with
identical output across modes.

### Filtered import control

The [second measurement](primitive_samples.tsv) repeats the same
protocol with `viewcontrol.agda`. Use the earlier header with the
module name `viewcontrol` and append this group for each suffix `N`
from 0 through 319.

```agda
module BN where
  import Agda.Primitive as L using (Level)
  Universe : L.Level → Set₁
  Universe _ = Set
```

Agda double checked the control. Both builds used the section check on
`035bf148` with the same compiler settings. Only `elab.ml` and
`imports.ml` changed. Each process reported 320 definitions eight times.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.120 | 0.120 |
| User seconds | 0.050 | 0.050 |
| Allocated bytes | 63,242,552 | 63,243,128 |
| Peak RSS bytes | 22,896,640 | 22,953,984 |
| Retired instructions | 1,098,131,064.5 | 1,097,977,552.5 |

Allocation increased by 576 bytes for eight checks. Median peak RSS
rose by 57,344 bytes. Elapsed and user time were unchanged.

| Input | SHA-256 |
| --- | --- |
| Control | `cd2bbdb4e4d2ef8c2ed196036e6e45b46ce2ac9dfcd7da3ef430d5dcfe9231bf` |
| Paired baseline | `94db0991e726bda9c053c545df21504bb3fb1a2cde22f4021e3e9c9fbfce8324` |
| Paired change | `f1f78f9e4ef77527eaf6056fe7c6cfe72134286e8de95717044ecb948f07d848` |
| Differential baseline | `15dff05f298be53ac827e04ae6f9b00356a6d2c924a231154171427dd379ced4` |
| Differential change | `689ccb64f04e32aaabd343160510e3dbc431771c60ad3c031890bb123f2693a6` |
| Combined binary | `7452d882b07b54bb7a313cd6d8a69bb64c52324460bf9e3e3ad22c8204eb2aaa` |
