---
title: Run ag2o locally
description: Build the Ag2O toolchain with Nix and check an Agda module with the ag2o command line.
---

# Run ag2o locally

The ag2o command checks, formats and lints Agda modules, searches for proofs, and serves
editors over the language server protocol.

## Build the toolchain {#build}

With Nix flakes enabled, build the toolchain from the repository root.

```sh
git clone https://github.com/ubugeeei-prod/agda-oxide.git
cd agda-oxide
nix run .#x -- setup
nix run .#x -- check
```

## Check a module {#check}

Save the module from [Getting started](../index.md) as `Example.agda` in that
directory. Run the freshly built checker.

```sh
_build/default/agda-oxide/bin/ag2o.exe check Example.agda
```

The installed command is `ag2o`. Existing scripts can also use `agx`.

## Commands {#commands}

<dl>
  <dt><code>ag2o check</code></dt>
  <dd>Check one or more modules and their imports.</dd>
  <dt><code>ag2o fmt</code></dt>
  <dd>Print formatted source.</dd>
  <dt><code>ag2o lint</code></dt>
  <dd>Report style issues and visible goals.</dd>
  <dt><code>ag2o prove</code></dt>
  <dd>Search for checked solutions to simple goals.</dd>
  <dt><code>ag2o lsp</code></dt>
  <dd>Start the language server over standard input and output.</dd>
</dl>

The
[CLI reference](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/bin/README.md)
describes every command and option.
