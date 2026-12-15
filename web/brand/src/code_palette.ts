// The code palette of Ag2O's pages: the playground's editor, and the
// documentation's and the tutorial's static code blocks.

// The code palette, after Agda's own highlighting faces: what lexing knows
// (keywords, symbols, numbers, strings, comments, pragmas, holes) and what
// the checker resolved (modules, types, constructors, functions, fields,
// postulates, primitives, sorts). Every color keeps WCAG AA contrast on the
// light stone; code_palette_test.ts checks it. Variables keep the ink.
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
