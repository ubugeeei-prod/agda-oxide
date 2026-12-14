# 0537: Build the site from the owner's design handoff

The owner sent a design handoff for the landing page and the playground: the
CSS that implements the design, its tokens, the fonts, two stone textures,
a 1663 engraving of Euclid, a source record for every asset, and reference
images. It replaces the screenshot measurements of
[`0531_landing_page`](0531_landing_page.md) and the playground typography of
[`0459_playground_typography`](0459_playground_typography.md).

## Decision

- The handoff lives in
  `apps/wasm_editor/public/design/agda-oxide/`, with its relative layout
  kept, so its CSS resolves `assets/` and `tokens.css` as the owner wrote
  them. The [rename](0761_project_name.md) updated project metadata.
  The formatter skips it. The pages never edit it. `playground.css`
  and `landing.css` adapt it.
- The landing page ports the handoff's brand page: Archivo, the logotype at
  weight 580, width 88%, and tracking −0.065em, `#dcdbd3` on `#7c252b`, and
  the red stone in soft light at opacity 0.7. Its container units keep the
  handoff's 8 : 5 geometry. The unit is the smaller of 1% of the width and
  1.6% of the height, so the composition fits wide windows. Below 56rem the
  name, the sentence, and the figure stack.
- The owner's reference screenshot and the handoff's brand CSS disagree by up
  to 5px, and the screenshot's figure is softer. The landing page follows
  the screenshot: the offsets, the heading's size (18.39 units, not 18.25),
  and the figure's box are calibrated to its measured boxes, and every text
  box and the figure land within 2px of it at 1564 × 978. The stone lies in
  soft light over the figure as well as the red, and the figure is at
  opacity 0.85. The handoff's SVG rendered as is gives the same flat,
  brighter ink as our images, so the softer tone is not in the SVG. The
  composite was chosen by measuring the mean ink of the linework against the
  screenshot: (189, 172, 164) against (192, 171, 166), with the stone
  crossing the lines. The screenshot's lines are still a little more broken
  than ours.
- The landing page adds a Playground link after GitHub, in the same style.
- The playground loads `styles.css`, then `playground-refinement.css`, then
  `playground.css`, on `<body class="playground-page" data-texture="subtle">`.
  The DOM uses the handoff's classes: the frontispiece with the wordmark and
  the engraving, the running head, the example title and description, the
  source pane, the marginal inspector, and the status line.
- The playground stays wired to the real checker in the Wasm worker. Monaco
  replaces the prototype's textarea. It is set in IBM Plex Mono with JuliaMono
  for symbols at 16/27 without ligatures, on a transparent background over
  the stone. The numbers end 44px in and the code starts at 64px, as in the
  reference. The examples menu, the inspector's tabs, the diagnostics, the
  input method, and the status line are the checker's own.
- The engraving is shown as WebP and PNG images rendered by Chromium from the
  handoff's SVGs, which embed the 3 MB original JPEG. The brand image is
  1200 × 2400 (837 kB WebP) and the frontispiece image 480 × 1040 (165 kB).
  Chromium cannot encode AVIF, so there is no AVIF variant.

## Provenance

- Engraving: "Astronomy: Ptolemy and Euclid with an armillary sphere between
  them", 1663, Wellcome Collection 46318i, marked Public Domain Mark 1.0.
  <https://wellcomecollection.org/works/a2y8dwm6>. The handoff crops Euclid
  and recolors him with an SVG filter.
- `red-stone.png` and `stone-slab.png` were generated for this design. The
  handoff gives them no license name, and the engraving's mark does not cover
  them.
- Archivo, EB Garamond, IBM Plex Mono, and JuliaMono come with their SIL OFL
  1.1 texts. The build copies those texts and `ASSET-SOURCES.md` to
  `dist/licenses/`. The Fontsource packages are gone.

## Differences from the prototype

The prototype answered with prepared results. Its controls that need features
the checker does not offer are left out rather than imitated: Check (agx
checks every edit), Type at cursor, completion, Goals, Outline, the command
search, the more-actions menu, the preferences dialog, and the resizable
splitter. The inspector's tabs are Diagnostics and Input method. The status
line shows the checker's result, its round trip, the cursor, the build, and
the license instead of "Design preview".

The design has one light theme, so the theme switch and the night palette are
removed. The grammar is lexical, so only sorts take the type color; the
prototype also colored declared type names such as `Vec` and `Nat`. The
frontispiece keeps the Documentation and GitHub links. The design's third
link is to its own design-system page, which the site does not have. Below
520px the design hides both links, so `playground.css` keeps GitHub visible.
On desktop both links sit on one row, as in the reference. Both pages use
a local favicon in the handoff colors so a project Pages deployment does
not request an icon from the host root. Browser tests verify both paths
under `/agda-oxide/`.

## Later note: the site moved to apps/website

The site moved from `apps/wasm_editor/` to `apps/website/`, because it holds
the landing page and the documentation as well as the playground. The
playground's sources, examples, Wasm worker, and browser tests are now in
`apps/website/playground/`, and the workflow that builds and deploys the site
is `.github/workflows/website.yml`, named Website. The page URLs did not
change. Paths above name the directory as it was when this record was written.
