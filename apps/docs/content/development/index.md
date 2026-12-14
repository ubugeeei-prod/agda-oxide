---
title: Agentic Trunk Based Development
description: How the Ag2O developers and their AI agents push small, tested changes straight to main.
---

# Agentic Trunk Based Development

We propose a simple way to build software together. Several developers work in parallel,
each with AI agents. We push small, tested changes straight to `main`, often
several times while working on one feature.

## Conflicts and failing checks {#conflicts}

We don’t let the fear of merge conflicts or failed CI slow us down. Agents can resolve
conflicts and fix failing tests while the changes are still fresh. Each developer stays
responsible for the result.

## An example {#example}

Suppose one developer changes how the checker handles a recursive call while another adds a
test for the same function. If their edits overlap, an agent brings in the latest
`main`, keeps both changes and runs the test. If CI catches a regression, the
agent reproduces it, pushes a small fix and checks CI again. When the two changes disagree
about what the language should accept, the developers decide together.
