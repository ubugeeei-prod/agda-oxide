# 2321. Design the VS Code experience as one calm, theme-native surface

Owner feedback, 2026-12-16: “VS Code の UI もうちょっとこだわってほしい.
ダサい” (put more care into the VS Code UI), “別に使いやすくはないし” (and it
is not easy to use), “脳死で inlay 出しすぎてみづらい” (too many inlay hints),
and hovers should be “美しくリッチに” (beautiful and rich), well beyond Lean
4's extension. This record covers the shared infoview
([2293](2293_universal_infoview.md)) and the VS Code client
([2292](2292_vscode_extension.md)); the server's selective inlay hints and
rich hovers belong to the server lane.

## Evidence: the state before

`agda-oxide/editors/vscode/scripts/vscode_screens.ts` drives the packaged
extension inside VS Code 1.91 (Playwright's Electron driver, as VS Code's
smoke tests do) and saves the same scenes in Light Modern, Dark Modern and
High Contrast: the editor with goals and the infoview, hovers, an inline
result, the input method, the goal tree, a checker error, the walkthrough,
and real Cubical and prelude modules. The first run showed:

- **Infoview.** Monospace for everything, chrome included; a wall of nine
  equal bordered buttons in the command bar, which wrapped and collided with
  the timeline; text toggles (“Tree”, “Hidden”, “Inner ↑”, “?”); ASCII
  arrows (`◀ ▶`) around a native range slider with a detached sparkline; the
  goal type in a box no more prominent than the goal list; deletions struck
  through in red; uppercase section labels in the code font; colours from
  the site palette rather than the editor theme, so the panel looked foreign
  beside the editor in every theme. Empty states were a single grey
  sentence; there was no loading or error state.
- **Editor.** Every hole carried three marks at once: the server's
  “unsolved goal” squiggle, a highlight box, and a faint `?n` label. The
  server's code lens printed “✓ checks” above every declaration. The status
  item turned the whole bar segment red for any error.
- **Usability.** While a file had a syntax error the goal decorations, the
  goal tree and the infoview's goal list all emptied, though the holes were
  still on screen. Unicode completion listed a dozen identical `\t` labels
  with the symbol only in a faint suffix. The Agda chords were unbound on
  Linux and Windows by default, with no other keyboard route to give, refine
  or split; nothing was on the context menu or the editor title bar beyond
  the infoview toggle.

### Heuristic review (Nielsen), before

| Heuristic | Finding | Severity |
| --- | --- | --- |
| Visibility of system status | Checking shows only a spinner in the status bar; the infoview has no progress, loading or connection state | 2 |
| Match with the real world | Agda's own vocabulary is kept (give, refine, case split); “Inner ↑” and the bare `?` button are cryptic | 2 |
| User control and freedom | The timeline allows going back; closing the infoview reopens it on the next Agda file | 2 |
| Consistency and standards | The panel ignores the editor theme, font roles and Codicons; buttons do not look like VS Code buttons | 3 |
| Error prevention | Unicode completion shows indistinguishable entries | 3 |
| Recognition over recall | Commands live only in chords (unbound outside macOS) or the palette | 4 |
| Flexibility and efficiency | No quick fix, context menu, code lens or title-bar action on holes | 3 |
| Aesthetic and minimalist design | Three marks per hole, a lens per declaration, nine equal buttons | 3 |
| Recognise, diagnose, recover | Goals vanish on a syntax error; the red status segment does not say what failed | 3 |
| Help and documentation | Walkthrough text without images; the keyboard help lists keys only in the infoview | 2 |

Severity: 0 none … 4 catastrophe.

## Decision

### Direction

- **Native first.** Every colour is a role (surface, muted, focus, inserted,
  removed, warning, …) mapped to the theme's `--vscode-*` variable, with the
  site palette only outside VS Code. Buttons, inputs, toggles, menus, hover
  cards, list hover and selection, focus outlines and the progress line
  reproduce VS Code's own. High contrast uses outlines instead of fills.
- **Type roles.** Chrome in the UI font (`--vscode-font-family`, 13 px),
  terms in the editor font. Section labels are 11 px semibold uppercase,
  as VS Code's own panes. The goal's type is the hero: a card at the top, the
  largest text, with the goal id as a quiet brand-tinted pill.
- **Changes in place.** The new type highlights insertions with the diff
  editor's inserted background and a hairline underline; “was” shows the old
  type with removals highlighted, never struck through. New context entries
  get a small badge and a coloured name, nothing more.
- **Density.** One mark per hole in the editor; no lens on declarations that
  check; inline results and hints styled as inlay hints; rare commands in a
  menu; a single toolbar row.
- **Icons.** Codicons everywhere: `ThemeIcon`s and `$(…)` in the editor, and
  in the webview the same icons as inline SVG path data. The Vite plugin
  bundles only imported icons from a pinned `@vscode/codicons` 0.0.45
  (CC BY 4.0), rounded to tenths of the 16-unit grid: about 10 kB of path
  data instead of the 80 kB font and its CSP and embedding cost in `ag2o`.
- **Motion.** A thin indeterminate progress line, a spinner while searching,
  and nothing else; all of it stops under `prefers-reduced-motion`. Re-renders
  never animate, since the view re-renders on every cursor move.
- **States.** Every panel state says what to do next: a skeleton while
  connecting, a spinner while the server starts, an alert with Retry when the
  host is unreachable, and an illustrated empty state that names `?` and
  `{! !}`.

### Regression guard

`visual_test.js` renders the demo host dressed as a VS Code webview
(`demo.html?vscode=light|dark|hc` applies the real variables of Light
Modern, Dark Modern and High Contrast from `src/vscode_themes.ts`) and
compares five scenes per theme with baselines in `.snap/`, rendered by
Chromium on Linux as the website workflow runs it, at a 1 % pixel tolerance.
Other platforms skip the comparison, since text rasterisation differs.

## Open questions

- VS Code exposes no token colours to webviews. The host could resolve the
  active theme's token colours for the span kinds and send them with
  `infoview/theme`; until then terms use the site palette for the theme
  kind.
