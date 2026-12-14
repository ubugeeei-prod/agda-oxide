import type * as Monaco from "monaco-editor/editor/editor.api.js";

// The code palette, after Agda's own highlighting faces: what lexing knows
// (keywords, symbols, numbers, strings, comments, pragmas, holes) and what
// the checker resolved (modules, types, constructors, functions, fields,
// postulates, primitives, sorts). Every color keeps WCAG AA contrast on the
// light stone; themes_test.ts checks it. Variables keep the ink.
export const code = {
  ink: "#282622",
  keyword: "#9a4700",
  symbol: "#6b5e4e",
  comment: "#5f5a51",
  pragma: "#7a5a24",
  hole: "#2f6b3a",
  string: "#a3301f",
  number: "#7b2f97",
  module: "#5a3e9e",
  type: "#1b3f86",
  constructor: "#1a6b31",
  function: "#1859ad",
  field: "#a12c78",
  postulate: "#0b6a72",
  primitive: "#4f5d1a",
  macro: "#7a4b00",
};

// The lightest and darkest stone behind the editor's transparent background.
export const backgrounds = ["#f4f3ee", "#e6e2d6"];

// Semantic token types, as the language server's legend names them.
export const semanticColors: Record<string, string> = {
  keyword: code.keyword,
  operator: code.symbol,
  comment: code.comment,
  pragma: code.pragma,
  hole: code.hole,
  string: code.string,
  number: code.number,
  namespace: code.module,
  type: code.type,
  struct: code.type,
  enumMember: code.constructor,
  function: code.function,
  property: code.field,
  variable: code.ink,
  postulate: code.postulate,
  primitive: code.primitive,
  sort: code.type,
  macro: code.macro,
};

// The interface palette of the design handoff (public/design/agda-oxide/tokens.css).
const palette = {
  ink: "#282622",
  type: "#92352f",
  proof: "#2e4884",
  comment: "#59544c",
  muted: "#565b52",
  lineNumber: "#74756c",
  red: "#7c252b",
  warning: "#805f2a",
  surface: "#f4f3ee",
  line: "#c7c4b8",
  controlLine: "#808174",
  hover: "#e4e1d7",
  selection: "#e7ced0",
};

export const editorTheme = "agx-folio";

const bare = (hex: string) => hex.slice(1);

function folio(): Monaco.editor.IStandaloneThemeData {
  const p = palette;
  const none = "#00000000";
  return {
    base: "vs",
    inherit: false,
    rules: [
      // Lexical tokens from the Monarch grammar, shown until the checker
      // has classified the names.
      { token: "", foreground: bare(code.ink) },
      { token: "identifier", foreground: bare(code.ink) },
      { token: "keyword", foreground: bare(code.keyword) },
      { token: "keyword.sort", foreground: bare(code.type) },
      { token: "operator.reserved", foreground: bare(code.symbol) },
      { token: "delimiter", foreground: bare(code.symbol) },
      { token: "delimiter.bracket", foreground: bare(code.symbol) },
      { token: "comment", foreground: bare(code.comment), fontStyle: "italic" },
      { token: "pragma", foreground: bare(code.pragma) },
      { token: "hole", foreground: bare(code.hole), fontStyle: "bold" },
      { token: "number", foreground: bare(code.number) },
      { token: "string", foreground: bare(code.string) },
      { token: "string.char", foreground: bare(code.string) },
      { token: "string.escape", foreground: bare(code.string) },
      // Semantic tokens from the checker: the rule of each type, and the
      // same for its modifiers.
      ...Object.entries(semanticColors).flatMap(([token, color]) =>
        [token, `${token}.declaration`, `${token}.defaultLibrary`].map((name) => ({
          token: name,
          foreground: bare(color),
          ...(token === "comment" ? { fontStyle: "italic" } : {}),
          ...(token === "hole" ? { fontStyle: "bold" } : {}),
        })),
      ),
    ],
    colors: {
      foreground: p.ink,
      focusBorder: p.red,
      // The stone face shows through the editor and its gutter.
      "editor.background": none,
      "editor.foreground": p.ink,
      "editor.lineHighlightBackground": none,
      "editor.lineHighlightBorder": none,
      "editor.selectionBackground": "#7c252b29",
      "editor.inactiveSelectionBackground": "#7c252b1a",
      "editor.selectionHighlightBackground": "#7c252b14",
      "editor.wordHighlightBackground": none,
      "editor.wordHighlightStrongBackground": none,
      "editor.wordHighlightTextBackground": none,
      // Monaco's defaults for these are light blue; keep the warm stone tints.
      "editor.hoverHighlightBackground": `${p.red}12`,
      "editor.rangeHighlightBackground": `${p.red}14`,
      "editor.symbolHighlightBackground": `${p.red}1f`,
      "editor.findRangeHighlightBackground": `${p.red}0d`,
      "editorLink.activeForeground": p.red,
      "editor.findMatchBackground": p.selection,
      "editor.findMatchHighlightBackground": `${p.selection}88`,
      "editorCursor.foreground": p.red,
      "editorLineNumber.foreground": p.lineNumber,
      "editorLineNumber.activeForeground": p.red,
      "editorIndentGuide.background1": none,
      "editorIndentGuide.activeBackground1": none,
      "editorWhitespace.foreground": p.line,
      "editorBracketMatch.background": none,
      "editorBracketMatch.border": none,
      ...Object.fromEntries(
        [1, 2, 3, 4, 5, 6].map((level) => [`editorBracketHighlight.foreground${level}`, p.ink]),
      ),
      "editorBracketHighlight.unexpectedBracket.foreground": p.red,
      "editorError.foreground": p.red,
      "editorWarning.foreground": p.warning,
      "editorInfo.foreground": p.proof,
      "editorOverviewRuler.border": none,
      "editorOverviewRuler.errorForeground": p.red,
      "editorOverviewRuler.warningForeground": p.warning,
      "editorGutter.background": none,
      "editorWidget.background": p.surface,
      "editorWidget.foreground": p.ink,
      "editorWidget.border": p.controlLine,
      "editorHoverWidget.background": p.surface,
      "editorHoverWidget.border": p.controlLine,
      "editorMarkerNavigation.background": p.surface,
      "editorMarkerNavigationError.background": p.red,
      "editorMarkerNavigationError.headerBackground": `${p.red}14`,
      "editorMarkerNavigationWarning.background": p.warning,
      "editorMarkerNavigationWarning.headerBackground": `${p.warning}14`,
      "peekViewTitle.background": p.surface,
      "input.background": p.surface,
      "input.border": p.controlLine,
      "list.hoverBackground": p.hover,
      "list.activeSelectionBackground": p.selection,
      "list.activeSelectionForeground": p.ink,
      "scrollbar.shadow": none,
      "scrollbarSlider.background": `${p.muted}33`,
      "scrollbarSlider.hoverBackground": `${p.muted}55`,
      "scrollbarSlider.activeBackground": `${p.muted}77`,
      "widget.shadow": "#24262321",
    },
  };
}

export function defineTheme(monaco: typeof Monaco) {
  monaco.editor.defineTheme(editorTheme, folio());
}
