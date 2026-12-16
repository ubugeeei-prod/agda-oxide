// The Unicode input method's engine: which symbol an abbreviation stands
// for, whether typing may still extend it, and which abbreviations produce a
// symbol. It knows nothing about editors; input_method.ts applies it.

export type Table = {
  readonly leader: string;
  /** Abbreviations in code-unit order, for prefix searches. */
  readonly keys: readonly string[];
  readonly symbols: ReadonlyMap<string, string>;
  /** Abbreviations producing each symbol, shortest first. */
  readonly sources: ReadonlyMap<string, readonly string[]>;
  /** Every candidate of an abbreviation, its symbol first, when it has several. */
  readonly candidates: ReadonlyMap<string, readonly string[]>;
};

export function makeTable(
  leader: string,
  abbreviations: Record<string, string>,
  candidateLists: Record<string, readonly unknown[]> = {},
): Table {
  const symbols = new Map<string, string>();
  for (const [key, symbol] of Object.entries(abbreviations)) {
    if (key !== "" && typeof symbol === "string" && symbol !== "") symbols.set(key, symbol);
  }
  const keys = [...symbols.keys()].sort(codeUnitOrder);
  const candidates = new Map<string, string[]>();
  const sources = new Map<string, string[]>();
  const addSource = (symbol: string, key: string) => {
    const list = sources.get(symbol);
    if (list === undefined) sources.set(symbol, [key]);
    else if (!list.includes(key)) list.push(key);
  };
  for (const key of keys) {
    const symbol = symbols.get(key) as string;
    addSource(symbol, key);
    const listed = candidateLists[key];
    if (!Array.isArray(listed)) continue;
    const all = [symbol];
    for (const candidate of listed) {
      if (typeof candidate === "string" && candidate !== "" && !all.includes(candidate)) {
        all.push(candidate);
        addSource(candidate, key);
      }
    }
    if (all.length > 1) candidates.set(key, all);
  }
  for (const list of sources.values()) {
    list.sort((a, b) => a.length - b.length || codeUnitOrder(a, b));
  }
  return { leader, keys, symbols, sources, candidates };
}

function codeUnitOrder(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0;
}

/** The index of the first key not less than `prefix`. */
function lowerBound(keys: readonly string[], prefix: string): number {
  let low = 0;
  let high = keys.length;
  while (low < high) {
    const middle = (low + high) >> 1;
    if (keys[middle] < prefix) low = middle + 1;
    else high = middle;
  }
  return low;
}

/** Abbreviations that start with `prefix`, in code-unit order. */
export function completions(table: Table, prefix: string, limit = Infinity): string[] {
  const result: string[] = [];
  for (let i = lowerBound(table.keys, prefix); i < table.keys.length; i++) {
    const key = table.keys[i];
    if (!key.startsWith(prefix) || result.length >= limit) break;
    result.push(key);
  }
  return result;
}

function extendable(table: Table, abbreviation: string): boolean {
  const i = lowerBound(table.keys, abbreviation);
  const first = table.keys[i] === abbreviation ? table.keys[i + 1] : table.keys[i];
  return first !== undefined && first.startsWith(abbreviation);
}

/**
 * What to do with the abbreviation typed so far, without its leader:
 * - `replace`: it is complete and no longer abbreviation extends it;
 * - `pending`: typing may extend it, and `preview` is its symbol so far;
 * - `invalid`: no abbreviation starts with it.
 */
export type Step =
  | { kind: "replace"; symbol: string }
  | { kind: "pending"; preview?: string }
  | { kind: "invalid" };

export function step(table: Table, abbreviation: string): Step {
  const symbol = table.symbols.get(abbreviation);
  if (extendable(table, abbreviation)) {
    return symbol === undefined ? { kind: "pending" } : { kind: "pending", preview: symbol };
  }
  return symbol === undefined ? { kind: "invalid" } : { kind: "replace", symbol };
}

/**
 * The result of typing `character` after the pending `abbreviation`:
 * - `extend`: keep the longer abbreviation pending (or replace it at once
 *   when `step` says so);
 * - `commit`: the character ends the abbreviation. Replace the abbreviation
 *   with `symbol` if there is one and keep the character after it.
 */
export type Typed =
  | { kind: "extend"; abbreviation: string; step: Step }
  | { kind: "commit"; symbol?: string };

export function type(table: Table, abbreviation: string, character: string): Typed {
  const longer = abbreviation + character;
  const next = step(table, longer);
  if (next.kind !== "invalid" && !/\s/.test(character)) {
    return { kind: "extend", abbreviation: longer, step: next };
  }
  const symbol = table.symbols.get(abbreviation);
  return symbol === undefined ? { kind: "commit" } : { kind: "commit", symbol };
}

/** The longest text kept pending after a mistyped character. */
export const mistypedLimit = 32;

/**
 * The abbreviation to keep pending when `character` ends `abbreviation`
 * without a symbol, so that deleting the mistake brings the preview and
 * completions back. Whitespace and the leader still end the input.
 */
export function mistyped(
  table: Table,
  abbreviation: string,
  character: string,
): string | undefined {
  if (/\s/.test(character) || character === table.leader) return undefined;
  if (table.symbols.has(abbreviation)) return undefined;
  const longer = abbreviation + character;
  return longer.length <= mistypedLimit ? longer : undefined;
}

export type CompletionEntry = { key: string; symbol: string };

/**
 * What completion offers after `prefix`: shorter abbreviations first, each
 * with its symbol, and every candidate of `prefix` itself right after it.
 */
export function completionEntries(table: Table, prefix: string, limit: number): CompletionEntry[] {
  const keys = completions(table, prefix, limit).sort(
    (a, b) => a.length - b.length || codeUnitOrder(a, b),
  );
  const entries: CompletionEntry[] = [];
  for (const key of keys) {
    // Whitespace ends the input, so a key like "\\ " is never typed; offering
    // it would insert an invisible character such as U+00A0.
    if (/\s/.test(key)) continue;
    const symbols = key === prefix ? alternatives(table, key) : [];
    for (const symbol of symbols.length > 0 ? symbols : [table.symbols.get(key) as string]) {
      if (entries.length >= limit) return entries;
      entries.push({ key, symbol });
    }
  }
  return entries;
}

/** The candidates of `key` when it has more than one, its symbol first. */
export function alternatives(table: Table, key: string): readonly string[] {
  return table.candidates.get(key) ?? [];
}

/** How to type `symbol`, shortest abbreviations first, leader included. */
export function howToType(table: Table, symbol: string): string[] {
  return (table.sources.get(symbol) ?? []).map((key) => table.leader + key.replace(/ /g, "␣"));
}

/** A table merging `extra` over `base`. */
export function merge(
  base: Table,
  leader: string,
  extra: Record<string, string>,
  extraCandidates: Record<string, readonly unknown[]> = {},
): Table {
  return makeTable(
    leader,
    { ...Object.fromEntries(base.symbols), ...extra },
    { ...Object.fromEntries(base.candidates), ...extraCandidates },
  );
}
