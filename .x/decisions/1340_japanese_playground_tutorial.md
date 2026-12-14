# Japanese Playground tutorial

The Playground's English “Step by step” examples serve as complete reference
modules. The Japanese tutorial gives readers four short editing exercises
about a sequence of sensor readings. The guided workflow depends on live
diagnostics, so the explanation and the checked source belong on the same
page. On narrow screens the editor follows the lesson in reading order.

The tutorial owns its lesson text, starter edits, and draft state. It imports
the Playground editor and connects to the same Wasm worker and revision-aware
checker. A lesson fragment identifies a step independently of the code.
Switching steps preserves each draft for the life of the page and starts a
separate editor undo history. The status reports the checker verdict for the
current source. Learners can move freely between steps.

The lesson order draws on
[A Taste of Agda](https://agda.readthedocs.io/en/v2.8.0/getting-started/a-taste-of-agda.html)
for indexed sequences,
[PLFA's Naturals chapter](https://plfa.inf.ed.ac.uk/Naturals/) for constructor
patterns, and Jesper Cockx's
[Programming and Proving in Agda](https://github.com/jespercockx/agda-lecture-notes)
for equality by computation. The Japanese text reworks the initial draft
polished with the natural-writing guide. The examples use only embedded
Agda modules so that each exercise can stand on its own in the browser.

The website browser test follows all four starter errors through repair and
checks step navigation, reset, and the phone layout under the deployment
base path.

Diagnostics have a reserved area below the editor. The last result remains
visible while the checker runs, with its jump controls inactive until the
next result. Keeping the back button in place also preserves the header
height on phones. The hover portal shares the Playground's Monaco class so
diagnostic hovers receive the editor's theme, including an opaque background.
