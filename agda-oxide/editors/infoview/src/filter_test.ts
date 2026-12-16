import { describe, expect, it } from "vite-plus/test";
import { filterEntries, parseQuery, subsequence } from "./filter";

const entries = [
  { name: "xs", type: "List A" },
  { name: "x≤y", type: "x ≤ y" },
  { name: "n", type: "Nat" },
  { name: "eq", type: "n ≡ zero" },
];

describe("Context filter", () => {
  it("should parse plain, type-only and exact words", () => {
    expect(parseQuery("  x :nat =n : = ")).toEqual([
      { kind: "any", word: "x" },
      { kind: "type", word: "nat" },
      { kind: "exact", word: "n" },
    ]);
  });

  it("should prefer a contiguous match to a scattered subsequence", () => {
    expect(subsequence("abcabc", "bc")).toEqual([1, 2]);
    expect(subsequence("a-b-c", "abc")).toEqual([0, 2, 4]);
    expect(subsequence("ab", "abc")).toBeUndefined();
  });

  it("should match names or types and keep the original order", () => {
    expect(filterEntries(entries, parseQuery("x")).map((m) => m.index)).toEqual([0, 1]);
    expect(filterEntries(entries, parseQuery("zero")).map((m) => m.index)).toEqual([3]);
    expect(filterEntries(entries, parseQuery(":list")).map((m) => m.index)).toEqual([0]);
    expect(filterEntries(entries, parseQuery("=n")).map((m) => m.index)).toEqual([2]);
    expect(filterEntries(entries, parseQuery("x :≤")).map((m) => m.index)).toEqual([1]);
  });

  it("should highlight the matched name offsets", () => {
    expect(filterEntries(entries, parseQuery("xy"))[0]).toEqual({ index: 1, highlight: [0, 2] });
    expect(filterEntries(entries, parseQuery("")).length).toBe(entries.length);
  });
});
