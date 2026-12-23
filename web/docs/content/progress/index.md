---
title: Development progress
description: How many modules of each pinned Agda library ag2o check accepts, how Cubical v0.9 compares, and how ag2o checks its own specifications.
---

# Development progress

A module counts when `ag2o check` accepts it with its imports. The ≥ sign marks a
lower bound. Each package links to its results.

The goal is 100% of the pinned modules that Agda 2.8.0 accepts. Some projects need
another Agda version or a fork, so Agda 2.8.0 rejects part of their code. For the
additional projects, the total leaves out 2,664 rejected files. Over all 9,424 files
the rate is 69.66%.

## Package coverage {#packages}

<table aria-label="Package coverage">
  <thead>
    <tr>
      <th scope="col">Package</th>
      <th scope="col">Checked</th>
      <th scope="col">Coverage</th>
    </tr>
  </thead>
  <tbody id="package-results"></tbody>
</table>

For the additional projects, we count a file once if it passes with any of three Cubical
versions. The linked report gives results for each version.

## Cubical v0.9 {#cubical}

<details>
  <summary>How does Cubical v0.9 compare?</summary>
  <p>
    Cubical v0.9 passed <strong id="cubical-release"></strong>. Every remaining check stops
    at the same
    <a href="https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/decisions/0705_square_endpoint_oracle.md">square endpoint</a>
    in <code>Equiv.Properties</code>. We track progress on the upstream revision that fixes
    it.
  </p>
</details>

## Self-hosting {#self-hosting}

ag2o checks the Agda specifications and proofs of its own implementation:
all 424 `.agda` files under `agda-oxide/` and `lib/`. It uses `--safe --without-K`,
except for six modules that postulate JavaScript bindings. CI checks every file
with each of the four type-checking evaluators. Pinned Agda 2.8.0 checks the
same files with `--double-check`.

We also broke the specifications on purpose. ag2o accepted none of the 8,306
mutants that Agda rejects, and its four evaluators always agreed. Checking the
331 specifications from source took 5.8 s of CPU time with ag2o and 86.9 s
with Agda. The natural-number specifications took 3.1 s against 8.9 s; one of
them, `natural`, is still within a factor of two of Agda.

This shows that ag2o accepts its own specifications as Agda does. It does not
show that the OCaml implementation refines them. The
[report](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_16_self_hosted_specifications/README.md)
gives the method, the mutation results, the timings and the data, and a
[later run](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_17_natural_specifications/README.md)
the current timings.

## Roadmap {#roadmap}

The
[roadmap](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/roadmap.md)
also covers native compilation and verification.
