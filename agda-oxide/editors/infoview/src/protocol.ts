// The values of the `ag2o/` protocol (agda-oxide/lsp/interaction_protocol.md)
// that the infoview reads, and the host messages of README.md.

export type Position = { line: number; character: number };
export type Range = { start: Position; end: Position };
export type Location = { uri: string; range: Range };

export type SpanKind =
  | "name"
  | "constructor"
  | "function"
  | "postulate"
  | "datatype"
  | "record"
  | "field"
  | "bound"
  | "meta"
  | "keyword"
  | "literal";

export type Span = {
  start: number;
  end: number;
  kind: SpanKind;
  definition?: Location;
  /** An `explore` handle of the sub-term, when the server offers one. */
  term?: string;
};

export type Display = {
  text: string;
  spans?: Span[];
  /** An `explore` handle of the whole printed term. */
  term?: string;
};

export type ContextEntry = {
  name: string;
  type: Display;
  value?: Display;
  kind: "local" | "letBound" | "module";
  hidden?: boolean;
};

export type Goal = {
  id: string;
  range: Range;
  type: Display;
  context: ContextEntry[];
  constraints?: Display[];
  boundary?: Display[];
  contents?: string;
  /** The type of the previous version, under `goalDiffs`. */
  previous?: Display;
};

export type Diagnostic = {
  range: Range;
  severity?: number;
  message: string;
  source?: string;
};

export type InfoviewResult = {
  version: number;
  goal?: Goal;
  term?: { range: Range; type: Display };
  diagnostics: Diagnostic[];
  messages: { severity: number; text: string }[];
};

export type GoalsResult = { version: number; goals: Goal[] };

/** `capabilities.experimental.ag2o` of the server. */
export type Capabilities = {
  version: number;
  infoview?: boolean;
  abbreviations?: boolean;
  goalDiffs?: boolean;
  explore?: boolean;
  synthesis?: boolean;
  commands?: string[];
};

export type Cursor = { uri: string; position: Position; version?: number };

export type Theme = "light" | "dark" | "highContrast";

/** The answer to `infoview/connect`. */
export type Connection = {
  capabilities: Capabilities | null;
  cursor?: Cursor;
  theme?: Theme;
  host?: { name: string; reveal?: boolean };
};

export type Message =
  | { jsonrpc: "2.0"; id: number | string; method: string; params?: unknown }
  | { jsonrpc: "2.0"; method: string; params?: unknown }
  | {
      jsonrpc: "2.0";
      id: number | string | null;
      result?: unknown;
      error?: { code: number; message: string };
    };

export const samePosition = (a: Position, b: Position) =>
  a.line === b.line && a.character === b.character;

export const sameCursor = (a: Cursor | undefined, b: Cursor | undefined) =>
  a === b ||
  (a !== undefined &&
    b !== undefined &&
    a.uri === b.uri &&
    a.version === b.version &&
    samePosition(a.position, b.position));

export const fileName = (uri: string) => {
  const path = uri.replace(/[?#].*$/, "");
  const slash = path.lastIndexOf("/");
  try {
    return decodeURIComponent(path.slice(slash + 1));
  } catch {
    return path.slice(slash + 1);
  }
};
