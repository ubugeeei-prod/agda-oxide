import type * as Monaco from "monaco-editor/editor/editor.api.js";

// Lexical highlighting, shown until the checker's semantic tokens arrive and
// whenever the document does not check: keywords, symbols, numbers, strings,
// comments, pragmas, and holes. The checker owns scope and meaning, so names
// are not classified as types, constructors, or proofs here. The universe
// names are only a guess, since a module can bind them to anything.

const keywords = [
  "abstract",
  "coinductive",
  "constructor",
  "data",
  "do",
  "eta-equality",
  "field",
  "forall",
  "hiding",
  "import",
  "in",
  "inductive",
  "infix",
  "infixl",
  "infixr",
  "instance",
  "interleaved",
  "let",
  "macro",
  "module",
  "mutual",
  "no-eta-equality",
  "opaque",
  "open",
  "overlap",
  "pattern",
  "postulate",
  "primitive",
  "private",
  "public",
  "quote",
  "quoteTerm",
  "record",
  "renaming",
  "rewrite",
  "syntax",
  "tactic",
  "to",
  "unfolding",
  "unquote",
  "unquoteDecl",
  "unquoteDef",
  "using",
  "variable",
  "where",
  "with",
];

const sorts = ["Set", "Prop", "Setω", "SSet"];

const reserved = ["→", "->", "∀", "λ", "\\", "=", ":", "|", "..."];

// Agda splits names only at whitespace and these characters.
const name = /[^\s.;{}()@"⦃⦄]+/;

export const agdaLanguage: Monaco.languages.IMonarchLanguage = {
  defaultToken: "",
  keywords,
  sorts,
  reserved,
  tokenizer: {
    root: [
      [/\{-#/, "pragma", "@pragma"],
      [/\{-/, "comment", "@comment"],
      [/\{!/, "hole", "@hole"],
      [/--+(?=$|[^!#$%&*+./<=>?@\\^|~:-])/, "comment", "@line_comment"],
      [/"/, "string", "@string"],
      [/'(?:[^'\\]|\\[^']*)'/, "string.char"],
      [/[(){}⦃⦄]/, "@brackets"],
      [/[.;@]/, "delimiter"],
      // Case patterns match the whole name.
      [
        name,
        {
          cases: {
            "@keywords": "keyword",
            "@sorts": "keyword.sort",
            "@reserved": "operator.reserved",
            "==?": "hole",
            "~(?:0x[0-9a-fA-F]+|[0-9]+)": "number",
            "~(?:Set|Prop)[0-9₀-₉]+": "keyword.sort",
            "@default": "identifier",
          },
        },
      ],
      [/\s+/, "white"],
    ],
    line_comment: [[/.*$/, "comment", "@pop"]],
    comment: [
      [/\{-/, "comment", "@push"],
      [/-\}/, "comment", "@pop"],
      [/[^{-]+/, "comment"],
      [/[{-]/, "comment"],
    ],
    pragma: [
      [/#-\}/, "pragma", "@pop"],
      [/[^#]+/, "pragma"],
      [/#/, "pragma"],
    ],
    hole: [
      [/\{!/, "hole", "@push"],
      [/!\}/, "hole", "@pop"],
      [/[^{!]+/, "hole"],
      [/[{!]/, "hole"],
    ],
    string: [
      [/[^"\\]+/, "string"],
      [/\\./, "string.escape"],
      [/"/, "string", "@pop"],
    ],
  },
};

export const agdaConfiguration: Monaco.languages.LanguageConfiguration = {
  comments: { lineComment: "--", blockComment: ["{-", "-}"] },
  brackets: [
    ["(", ")"],
    ["{", "}"],
    ["⦃", "⦄"],
    ["⟦", "⟧"],
  ],
  autoClosingPairs: [
    { open: "(", close: ")" },
    { open: "{", close: "}" },
    { open: '"', close: '"', notIn: ["string", "comment"] },
  ],
  surroundingPairs: [
    { open: "(", close: ")" },
    { open: "{", close: "}" },
  ],
  // Names may contain any of these, so word navigation stops only at spaces
  // and Agda's reserved delimiters.
  wordPattern: name,
};

export function registerAgda(monaco: typeof Monaco) {
  monaco.languages.register({ id: "agda", extensions: [".agda"] });
  monaco.languages.setMonarchTokensProvider("agda", agdaLanguage);
  monaco.languages.setLanguageConfiguration("agda", agdaConfiguration);
}
