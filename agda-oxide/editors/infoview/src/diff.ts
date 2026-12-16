// Token diffs between two printed terms, so a changed goal shows what
// changed rather than only that it did.

/** A half-open UTF-16 range of a text. */
export type Mark = { start: number; end: number };

/** The changed ranges of each side; both are empty for equal texts. */
export type TextDiff = { inserted: Mark[]; deleted: Mark[] };

const tokenPattern = /\s+|[(){}⦃⦄[\]]|[^\s(){}⦃⦄[\]]+/gu;

/** Whitespace runs, single brackets, and the words between them, with their
    offsets. Agda names may contain any other non-space character. */
export const tokens = (text: string): Mark[] =>
  Array.from(text.matchAll(tokenPattern), (match) => ({
    start: match.index,
    end: match.index + match[0].length,
  }));

/** The longest table the exact diff fills. Larger inputs keep their common
    prefix and suffix and mark the middle as changed. */
export const cellBudget = 250_000;

const isSpace = (text: string, mark: Mark) => /^\s/u.test(text.slice(mark.start, mark.end));

// Adjacent changed tokens, and whitespace between them, form one mark.
const merge = (text: string, marks: Mark[], changed: boolean[]): Mark[] => {
  const out: Mark[] = [];
  let open: Mark | undefined;
  for (let k = 0; k < marks.length; k++) {
    const mark = marks[k];
    if (changed[k]) {
      if (open) open.end = mark.end;
      else out.push((open = { ...mark }));
    } else if (!(open && isSpace(text, mark) && changed[k + 1])) open = undefined;
    else open.end = mark.end;
  }
  return out;
};

/** The tokens of `after` missing from `before` and the reverse, by a longest
    common subsequence of tokens. Whitespace-only differences are ignored. */
export const diff = (before: string, after: string): TextDiff => {
  if (before === after) return { inserted: [], deleted: [] };
  const a = tokens(before);
  const b = tokens(after);
  const word = (text: string, mark: Mark) => {
    const value = text.slice(mark.start, mark.end);
    return /^\s/u.test(value) ? " " : value;
  };
  const wa = a.map((mark) => word(before, mark));
  const wb = b.map((mark) => word(after, mark));
  let prefix = 0;
  while (prefix < wa.length && prefix < wb.length && wa[prefix] === wb[prefix]) prefix++;
  let suffix = 0;
  while (
    suffix < wa.length - prefix &&
    suffix < wb.length - prefix &&
    wa[wa.length - 1 - suffix] === wb[wb.length - 1 - suffix]
  )
    suffix++;
  const n = wa.length - prefix - suffix;
  const m = wb.length - prefix - suffix;
  const changedA = wa.map(() => false);
  const changedB = wb.map(() => false);
  if (n * m > cellBudget) {
    for (let k = 0; k < n; k++) changedA[prefix + k] = true;
    for (let k = 0; k < m; k++) changedB[prefix + k] = true;
  } else {
    // lengths[i][j]: the common subsequence of a[i..n) and b[j..m).
    const width = m + 1;
    const lengths = new Uint32Array((n + 1) * width);
    for (let i = n - 1; i >= 0; i--)
      for (let j = m - 1; j >= 0; j--)
        lengths[i * width + j] =
          wa[prefix + i] === wb[prefix + j]
            ? lengths[(i + 1) * width + j + 1] + 1
            : Math.max(lengths[(i + 1) * width + j], lengths[i * width + j + 1]);
    let i = 0;
    let j = 0;
    while (i < n || j < m) {
      if (i < n && j < m && wa[prefix + i] === wb[prefix + j]) {
        i++;
        j++;
      } else if (j < m && (i === n || lengths[i * width + j + 1] >= lengths[(i + 1) * width + j]))
        changedB[prefix + j++] = true;
      else changedA[prefix + i++] = true;
    }
  }
  // Whitespace never counts as a change on its own.
  a.forEach((mark, k) => (changedA[k] &&= !isSpace(before, mark)));
  b.forEach((mark, k) => (changedB[k] &&= !isSpace(after, mark)));
  return { inserted: merge(after, b, changedB), deleted: merge(before, a, changedA) };
};

/** How the context of one state differs from the previous one. */
export type EntryChange = "added" | "changed" | "same";

/** Each entry of `after`, compared with the entry of the same name before. */
export const entryChanges = (
  before: readonly { name: string; text: string }[] | undefined,
  after: readonly { name: string; text: string }[],
): EntryChange[] => {
  if (!before) return after.map(() => "same");
  const previous = new Map<string, string>();
  for (const entry of before) previous.set(entry.name, entry.text);
  return after.map((entry) => {
    const text = previous.get(entry.name);
    return text === undefined ? "added" : text === entry.text ? "same" : "changed";
  });
};

/** The names of `before` no longer bound after. */
export const removedNames = (
  before: readonly { name: string }[] | undefined,
  after: readonly { name: string }[],
): string[] => {
  if (!before) return [];
  const names = new Set(after.map((entry) => entry.name));
  return before.map((entry) => entry.name).filter((name) => !names.has(name));
};
