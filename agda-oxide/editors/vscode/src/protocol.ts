// The ag2o extensions to the Language Server Protocol, as the server
// advertises them in `capabilities.experimental.ag2o`. Every feature is
// optional: the client parses the capability into `Features` once and the
// rest of the extension asks `Features`, never the raw JSON. See
// agda-oxide/lsp/interaction_protocol.md.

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

/** A UTF-16 range of `Display.text` with what the checker knows about it. */
export type Span = { start: number; end: number; kind: SpanKind; definition?: Location };

/** Text printed by the checker, with optional spans over it. */
export type Display = { text: string; spans?: Span[] };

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
};

export type GoalsResult = { version: number; goals: Goal[] };

export type Severity = 1 | 2 | 3 | 4;

export type WireDiagnostic = {
  range: Range;
  severity?: Severity;
  message: string;
  source?: string;
  code?: string | number;
};

export type InfoviewResult = {
  version: number;
  goal?: Goal;
  term?: { range: Range; type: Display };
  diagnostics: WireDiagnostic[];
  messages: { severity: Severity; text: string }[];
};

export type DidCheck = { uri: string; version: number; goalCount: number };

export type NormalizationMode = "simplified" | "normalised" | "instantiated" | "headNormal";

export type CommandArguments = {
  uri: string;
  version: number;
  goal: string;
  expression?: string;
  mode?: NormalizationMode;
};

export type EditResult = { applied: boolean };
export type QueryResult = { result: Display };

export type Abbreviations = {
  leader: string;
  abbreviations: Record<string, string>;
  /** Every candidate per key, first one first. */
  candidates?: Record<string, string[]>;
};

export const methods = {
  goals: "ag2o/goals",
  infoview: "ag2o/infoview",
  didCheck: "ag2o/didCheck",
  abbreviations: "ag2o/abbreviations",
  explore: "ag2o/explore",
} as const;

/** The protocol commands, sent through `workspace/executeCommand`. */
export type ProtocolCommand =
  | "ag2o.give"
  | "ag2o.refine"
  | "ag2o.caseSplit"
  | "ag2o.inferType"
  | "ag2o.normalize"
  | "ag2o.goalTypeAndContext"
  | "ag2o.elaborateAndGive"
  | "ag2o.solveOne"
  | "ag2o.auto";

/** What the connected server supports, parsed from its capabilities. */
export type Features = {
  version: number;
  infoview: boolean;
  commands: ReadonlySet<string>;
  /** Further boolean flags the server sets, such as `explore` or `diff`. */
  flags: ReadonlySet<string>;
};

export const noFeatures: Features = {
  version: 0,
  infoview: false,
  commands: new Set(),
  flags: new Set(),
};

/**
 * What the client declares in `initialize` under `capabilities.experimental`;
 * the server sends `ag2o/didCheck` only to clients that declare it.
 */
export const clientExperimental = { ag2o: { version: 1 } } as const;

/** Protocol versions this client implements. */
export const knownVersions: ReadonlySet<number> = new Set([1]);

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

/**
 * Reads `experimental.ag2o` from an `initialize` result's capabilities.
 * Anything malformed counts as absent, so an older server degrades to plain
 * LSP instead of failing.
 */
export function parseFeatures(capabilities: unknown): Features {
  if (!isRecord(capabilities)) return noFeatures;
  const experimental = capabilities.experimental;
  if (!isRecord(experimental)) return noFeatures;
  const ag2o = experimental.ag2o;
  if (!isRecord(ag2o)) return noFeatures;
  const version = typeof ag2o.version === "number" ? ag2o.version : 0;
  // A client that does not know the version disables the extension.
  if (!knownVersions.has(version)) return noFeatures;
  const commands = Array.isArray(ag2o.commands)
    ? ag2o.commands.filter((name): name is string => typeof name === "string")
    : [];
  const flags = Object.entries(ag2o)
    .filter(([key, value]) => value === true && key !== "infoview")
    .map(([key]) => key);
  return {
    version,
    infoview: ag2o.infoview === true,
    commands: new Set(commands),
    flags: new Set(flags),
  };
}

export function supports(features: Features, command: ProtocolCommand): boolean {
  return features.commands.has(command);
}

/** Whether `position` lies in `range`, both ends included. */
export function contains(range: Range, position: Position): boolean {
  return compare(range.start, position) <= 0 && compare(position, range.end) <= 0;
}

export function compare(a: Position, b: Position): number {
  return a.line === b.line ? a.character - b.character : a.line - b.line;
}

/** The goal whose range contains `position`, innermost first. */
export function goalAt(goals: readonly Goal[], position: Position): Goal | undefined {
  let best: Goal | undefined;
  for (const goal of goals) {
    if (!contains(goal.range, position)) continue;
    if (best === undefined || contains(best.range, goal.range.start)) best = goal;
  }
  return best;
}

/** The goal after (or before) `position`, wrapping around the document. */
export function neighbourGoal(
  goals: readonly Goal[],
  position: Position,
  direction: 1 | -1,
): Goal | undefined {
  if (goals.length === 0) return undefined;
  const sorted = [...goals].sort((a, b) => compare(a.range.start, b.range.start));
  if (direction === 1) {
    return sorted.find((goal) => compare(goal.range.start, position) > 0) ?? sorted[0];
  }
  const before = sorted.filter((goal) => compare(goal.range.end, position) < 0);
  return before.at(-1) ?? sorted.at(-1);
}
