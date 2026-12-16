import { describe, expect, it } from "vite-plus/test";
import { cellBudget, diff, entryChanges, removedNames, tokens } from "./diff";

const slices = (text: string, marks: { start: number; end: number }[]) =>
  marks.map((mark) => text.slice(mark.start, mark.end));

describe("Token diffs", () => {
  it("should split words, whitespace and single brackets", () => {
    expect(slices("suc (n + zero)", tokens("suc (n + zero)"))).toEqual([
      "suc",
      " ",
      "(",
      "n",
      " ",
      "+",
      " ",
      "zero",
      ")",
    ]);
  });

  it("should report nothing for equal texts and whitespace-only changes", () => {
    expect(diff("n ≡ n", "n ≡ n")).toEqual({ inserted: [], deleted: [] });
    expect(diff("n  ≡ n", "n ≡ n")).toEqual({ inserted: [], deleted: [] });
  });

  it("should mark the replaced sub-term on both sides", () => {
    const before = "suc (n + zero) ≡ suc n";
    const after = "n + zero ≡ n";
    const result = diff(before, after);
    expect(slices(after, result.inserted)).toEqual([]);
    expect(slices(before, result.deleted)).toEqual(["suc (", ")", "suc"]);
  });

  it("should merge adjacent changed words across a space", () => {
    const result = diff("Vec A n", "List (Fin m) B n");
    expect(slices("List (Fin m) B n", result.inserted)).toEqual(["List (Fin m) B"]);
    expect(slices("Vec A n", result.deleted)).toEqual(["Vec A"]);
  });

  it("should keep the common ends of inputs past the cell budget", () => {
    const words = (prefix: string) =>
      Array.from({ length: 600 }, (_, k) => `${prefix}${k}`).join(" ");
    expect(600 * 600).toBeGreaterThan(cellBudget);
    const result = diff(`head ${words("a")} tail`, `head ${words("b")} tail`);
    expect(result.inserted).toHaveLength(1);
    expect(result.deleted).toHaveLength(1);
    const after = `head ${words("b")} tail`;
    expect(after.slice(result.inserted[0].start, result.inserted[0].end)).toBe(words("b"));
  });
});

describe("Context changes", () => {
  it("should classify entries by name against the previous context", () => {
    const before = [
      { name: "n", text: "Nat" },
      { name: "p", text: "n ≡ n" },
      { name: "q", text: "Nat" },
    ];
    const after = [
      { name: "n", text: "Nat" },
      { name: "p", text: "suc n ≡ n" },
      { name: "m", text: "Nat" },
    ];
    expect(entryChanges(before, after)).toEqual(["same", "changed", "added"]);
    expect(removedNames(before, after)).toEqual(["q"]);
  });

  it("should treat a first state as unchanged", () => {
    expect(entryChanges(undefined, [{ name: "n", text: "Nat" }])).toEqual(["same"]);
    expect(removedNames(undefined, [])).toEqual([]);
  });
});
