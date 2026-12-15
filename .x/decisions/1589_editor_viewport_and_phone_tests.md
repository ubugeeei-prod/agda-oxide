# Separate the editor viewport and the phone editing tests

The editor kept line layout, painting and input handling in one 991-line
class file. [EditorViewport](../../web/editor/src/viewport.ts) now owns
the line cache, wrapping, scrolling, coordinate conversion, highlights
and selection layer. It keeps document and revision changes together
with the layout they invalidate. [EditorView](../../web/editor/src/view.ts)
handles input, the checker and completion. It places the completion menu
after the viewport has painted the lines it measures. Existing callers
still import the view, diagnostic types and wrap limit from `view.ts`.

The [phone suite](../../web/playground/phone_test.js) owns its touch
device and toolbar interactions. The desktop suite and phone suite use
the same [example selection and gutter checks](../../web/playground/browser_actions.js).
Playwright discovers both files in the existing playground project.

Before and after the split, Playwright listed the same 52 names in the
playground, iPhone, editor and editor-webkit projects. All passed with
one worker, including both browser input paths, wrapping, the million-line
document, example checks and mobile navigation. Both applications passed
formatting, lint and type checking. The [viewport measurements](../bench/history/2026_12_15_editor_viewport/README.md)
compare the two production builds on the same document.
