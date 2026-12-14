import type * as Monaco from "monaco-editor/editor/editor.api.js";

// Lexical highlighting only: the checker owns scope and meaning, so names are
// not classified as types or constructors here.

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

// Equality and its proof, which the palette sets apart from other names.
const proofs = ["≡", "_≡_", "refl"];

const reserved = ["→", "->", "∀", "λ", "\\", "=", ":", "|", "..."];

// Agda splits names only at whitespace and these characters.
const name = /[^\s.;{}()@"⦃⦄]+/;

export const agdaLanguage: Monaco.languages.IMonarchLanguage = {
  defaultToken: "",
  keywords,
  sorts,
  proofs,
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
            "@proofs": "proof",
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
