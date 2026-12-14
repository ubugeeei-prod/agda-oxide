---
title: Development progress
description: How many modules of each pinned Agda library ag2o check accepts, and how Cubical v0.9 compares.
---

# Development progress

A module counts when `ag2o check` accepts it with its imports. The ≥ sign marks a
lower bound. Each package links to its results.

## Package coverage {#packages}

<table aria-label="Package coverage">
  <thead>
    <tr>
      <th scope="col">Package</th>
      <th scope="col">Checked</th>
      <th scope="col">Coverage</th>
    </tr>
  </thead>
  <tbody>
    <!-- package-results -->
  </tbody>
</table>

For the additional projects, we count a file once if it passes with any of three Cubical
versions. The linked report gives results for each version.

## Cubical v0.9 {#cubical}

<details>
  <summary>How does Cubical v0.9 compare?</summary>
  <p>
    Cubical v0.9 passed <strong><!-- cubical-release --></strong>. Every remaining check stops
    at the same
    <a href="https://github.com/ubugeeei-prod/agda-oxide/blob/main/.x/decisions/0705_square_endpoint_oracle.md">square endpoint</a>
    in <code>Equiv.Properties</code>. We track progress on the upstream revision that fixes
    it.
  </p>
</details>

## Roadmap {#roadmap}

The
[roadmap](https://github.com/ubugeeei-prod/agda-oxide/blob/main/agda-oxide/roadmap.md)
also covers native compilation and verification.
