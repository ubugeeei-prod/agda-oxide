---
title: Development progress
description: How many modules of each pinned Agda library ag2o check accepts, how Cubical v0.9 compares, and how ag2o checks its own specifications.
---

# Development progress

A module counts when `ag2o check` accepts it with its imports. The ≥ sign marks a
lower bound. Each package links to its results.

The goal is 100% of the pinned modules that Agda 2.8.0 accepts. Some projects need
another Agda version or a fork, so Agda 2.8.0 rejects part of their code. For the
additional projects, the total leaves out 2,685 rejected files. Over all 9,424 files
the rate is 70.45%.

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

## What is left {#bottlenecks}

On 2026-12-23, we rechecked the 373 remaining modules. The Limit column shows
how many ran out of time or checking budget in each group. The Other column
counts modules that stopped with a diagnostic.

<table aria-label="Where the remaining modules stop">
  <thead>
    <tr>
      <th scope="col">Group</th>
      <th scope="col">Limit</th>
      <th scope="col">Other</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <th scope="row">Cubical upstream</th>
      <td>184 of 187</td>
      <td>3</td>
    </tr>
    <tr>
      <th scope="row">agda-categories</th>
      <td>6 of 6</td>
      <td>0</td>
    </tr>
    <tr>
      <th scope="row">47 additional projects</th>
      <td>68 of 180</td>
      <td>112</td>
    </tr>
  </tbody>
</table>

Most of them stop on the cost of checking, so speed decides much of the remaining
coverage. Among the diagnostics, the largest known causes are one endpoint in Cubical
v0.9 (18 files) and reflection in the standard library's metaprogramming package (17).
A third, cohesion in agda-unimath (23), has been
[fixed](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_25_flat_arguments/README.md) since. The [report](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_23_refreshed_measurements/README.md#coverage) lists every file.

## Performance {#performance}

Median CPU seconds to check a module and its imports from source, on an AMD EPYC
machine:

<table aria-label="CPU seconds to check from source">
  <thead>
    <tr>
      <th scope="col">Module</th>
      <th scope="col">ag2o</th>
      <th scope="col">Agda 2.8.0</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <th scope="row"><code>Data.Nat.Properties</code></th>
      <td>0.27</td>
      <td>21.82</td>
    </tr>
    <tr>
      <th scope="row"><code>Data.Fin.Properties</code></th>
      <td>0.34</td>
      <td>28.61</td>
    </tr>
    <tr>
      <th scope="row"><code>Data.Nat.DivMod</code></th>
      <td>0.37</td>
      <td>31.11</td>
    </tr>
    <tr>
      <th scope="row"><code>Data.List.Properties</code></th>
      <td>0.47</td>
      <td>36.81</td>
    </tr>
    <tr>
      <th scope="row"><code>Categories.Morphism</code></th>
      <td>0.12</td>
      <td>9.32</td>
    </tr>
  </tbody>
</table>

Agda ignored its interface files here. When it can reuse them, it is much faster.

Across a sample of 314 files, evaluation takes at least 42% of CPU time and garbage
collection at least 23%. A few shapes of input still grow faster than their size, such as
shared terms that expand to a tree. The [report](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_23_refreshed_measurements/README.md#time) has the profile and the
growth measurements.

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
the `.agda` files under `agda-oxide/` and `lib/`. It uses `--safe --without-K`,
except for six modules that postulate JavaScript bindings. CI checks every file
with each of the four type-checking evaluators. Pinned Agda 2.8.0 checks the
same files with `--double-check`.

We also broke the specifications on purpose. ag2o accepted none of the 8,306
mutants that Agda rejects, and its four evaluators always agreed. Checking
744 specifications from source took 8.1 s of CPU time with ag2o and 120.1 s
with Agda. The natural-number specifications took 2.7 s against 9.7 s; one of
them, `natural`, still takes about half as long as with Agda.

This shows that ag2o accepts its own specifications as Agda does. It does not
show that the OCaml implementation refines them. The
[report](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_16_self_hosted_specifications/README.md)
gives the method and the mutation results, and a
[later run](https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/bench/history/2026_12_23_refreshed_measurements/README.md#specifications)
the current timings.

## Roadmap {#roadmap}

The
[roadmap](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/roadmap.md)
also covers native compilation and verification.
