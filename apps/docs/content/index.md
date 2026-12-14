---
title: Documentation
description: Check your first Agda module with Ag2O, run the ag2o CLI, and explore the compiler and its proofs.
---

# Getting started

Ag<span class="formula-index">2</span>O is the short name for **agda-oxide**,
an Agda toolchain written in OxCaml. The name plays on Agda 2 and Ag<sub>2</sub>O, the
chemical formula for silver(I) oxide.

## Check your first module {#start}

Open the [playground](../playground/) and replace the editor contents with this
module. The checker runs in your browser.

```agda
module Example where

identity : {A : Set} → A → A
identity value = value
```

The function returns its argument for any type `A`. Replace the last
`value` with `_` to see the checker report an unsolved goal. Press
<kbd>F8</kbd> to jump to the diagnostic.

## Contents {#contents}

The documentation continues in five short pages.

1. [Run ag2o locally](cli/index.md): build the toolchain and check a file.
2. [Compiler and proofs](compiler/index.md): run and compile Agda functions, and read
   their proofs.
3. [Development progress](progress/index.md): the libraries `ag2o check`
   accepts.
4. [Agentic Trunk Based Development](development/index.md): how we build Ag<span class="formula-index">2</span>O together.
5. [Community](community/index.md): the maintainers and where to talk to them.
