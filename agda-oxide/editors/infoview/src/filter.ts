// The context filter. A query is words separated by spaces, and an entry
// must match every word: a plain word matches a name as a subsequence or
// occurs in the type, `:word` occurs in the type only, and `=name` is the
// exact name. Matching ignores case.

export type Query = { kind: "any" | "type" | "exact"; word: string }[];

export const parseQuery = (text: string): Query =>
  text
    .split(/\s+/u)
    .filter((word) => word !== "" && word !== ":" && word !== "=")
    .map((word) =>
      word.startsWith(":")
        ? { kind: "type", word: word.slice(1).toLowerCase() }
        : word.startsWith("=")
          ? { kind: "exact", word: word.slice(1) }
          : { kind: "any", word: word.toLowerCase() },
    );

/** The code unit offsets of `word` as a subsequence of `name`, or
    `undefined`. A run of characters in a row is preferred. */
export const subsequence = (name: string, word: string): number[] | undefined => {
  const lower = name.toLowerCase();
  const whole = lower.indexOf(word);
  if (whole >= 0) return Array.from(word, (_, k) => whole + k);
  const found: number[] = [];
  let from = 0;
  for (const char of word) {
    const at = lower.indexOf(char, from);
    if (at < 0) return undefined;
    found.push(at);
    from = at + char.length;
  }
  return found;
};

export type Match = { index: number; highlight: number[] };

/** The entries matching every word of the query, in their original order,
    with the name offsets to highlight. */
export const filterEntries = (
  entries: readonly { name: string; type: string }[],
  query: Query,
): Match[] => {
  const out: Match[] = [];
  entries.forEach((entry, index) => {
    const highlight = new Set<number>();
    const type = entry.type.toLowerCase();
    for (const { kind, word } of query) {
      if (kind === "exact") {
        if (entry.name !== word) return;
        for (let k = 0; k < word.length; k++) highlight.add(k);
      } else if (kind === "type") {
        if (!type.includes(word)) return;
      } else {
        const offsets = subsequence(entry.name, word);
        if (offsets) offsets.forEach((offset) => highlight.add(offset));
        else if (!type.includes(word)) return;
      }
    }
    out.push({ index, highlight: [...highlight].sort((a, b) => a - b) });
  });
  return out;
};
