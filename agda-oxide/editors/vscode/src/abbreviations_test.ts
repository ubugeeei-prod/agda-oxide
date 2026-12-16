import { describe, expect, it } from "vite-plus/test";
import {
  alternatives,
  completionEntries,
  completions,
  howToType,
  makeTable,
  merge,
  mistyped,
  step,
  type,
} from "./abbreviations";
import bundled from "../abbreviations.json";

describe("abbreviation engine", () => {
  const table = makeTable("\\", {
    to: "→",
    t: "▸",
    top: "⊤",
    l: "←",
    le: "≤",
    lambda: "λ",
    bN: "ℕ",
    "==": "≡",
  });

  it("should replace an abbreviation that no longer one extends", () => {
    expect(step(table, "bN")).toEqual({ kind: "replace", symbol: "ℕ" });
    expect(step(table, "to")).toEqual({ kind: "pending", preview: "→" });
    expect(step(table, "top")).toEqual({ kind: "replace", symbol: "⊤" });
  });

  it("should keep a prefix pending with the preview of its exact match", () => {
    expect(step(table, "l")).toEqual({ kind: "pending", preview: "←" });
    expect(step(table, "b")).toEqual({ kind: "pending" });
    expect(step(table, "lam")).toEqual({ kind: "pending" });
  });

  it("should report text that starts no abbreviation", () => {
    expect(step(table, "q")).toEqual({ kind: "invalid" });
    expect(step(table, "lx")).toEqual({ kind: "invalid" });
  });

  it("should extend while a longer abbreviation matches", () => {
    expect(type(table, "l", "e")).toEqual({
      kind: "extend",
      abbreviation: "le",
      step: { kind: "replace", symbol: "≤" },
    });
    expect(type(table, "t", "o")).toEqual({
      kind: "extend",
      abbreviation: "to",
      step: { kind: "pending", preview: "→" },
    });
  });

  it("should commit the symbol when a character ends the abbreviation", () => {
    expect(type(table, "to", " ")).toEqual({ kind: "commit", symbol: "→" });
    expect(type(table, "l", "x")).toEqual({ kind: "commit", symbol: "←" });
    expect(type(table, "b", ")")).toEqual({ kind: "commit" });
  });

  it("should never offer a whitespace key that inserts an invisible character", () => {
    const spaced = makeTable("\\", { " ": "\u00a0", ne: "≠" });
    expect(completionEntries(spaced, "", 10)).toEqual([{ key: "ne", symbol: "≠" }]);
    expect(howToType(spaced, "\u00a0")).toEqual(["\\␣"]);
  });

  it("should keep a mistyped abbreviation pending until whitespace or the leader", () => {
    expect(mistyped(table, "b", "q")).toBe("bq");
    expect(mistyped(table, "bq", "x")).toBe("bqx");
    expect(mistyped(table, "b", " ")).toBeUndefined();
    expect(mistyped(table, "b", "\\")).toBeUndefined();
    expect(mistyped(table, "l", "x")).toBeUndefined();
    expect(mistyped(table, "x".repeat(32), "y")).toBeUndefined();
  });

  it("should list completions in code-unit order within a limit", () => {
    expect(completions(table, "t")).toEqual(["t", "to", "top"]);
    expect(completions(table, "l", 2)).toEqual(["l", "lambda"]);
    expect(completions(table, "z")).toEqual([]);
  });

  it("should tell how to type a symbol, shortest first", () => {
    const greek = makeTable("\\", { lambda: "λ", Gl: "λ", r: "→", to: "→", "->": "→" });
    expect(howToType(greek, "λ")).toEqual(["\\Gl", "\\lambda"]);
    expect(howToType(greek, "→")).toEqual(["\\r", "\\->", "\\to"]);
    expect(howToType(greek, "x")).toEqual([]);
  });

  it("should let extra entries override the base table", () => {
    const merged = merge(table, "\\", { to: "⟶", new: "★" });
    expect(merged.symbols.get("to")).toBe("⟶");
    expect(merged.symbols.get("new")).toBe("★");
    expect(merged.symbols.get("bN")).toBe("ℕ");
  });

  it("should keep every candidate, the symbol first", () => {
    const cycling = makeTable("\\", { r: "→" }, { r: ["→", "⇒", "→", 3 as never], x: ["×"] });
    expect(alternatives(cycling, "r")).toEqual(["→", "⇒"]);
    expect(alternatives(cycling, "x")).toEqual([]);
    expect(howToType(cycling, "⇒")).toEqual(["\\r"]);
  });

  it("should complete with every candidate of the exact abbreviation", () => {
    const cycling = makeTable("\\", { r: "→", ra: "↣", rb: "↦" }, { r: ["→", "⇒"] });
    expect(completionEntries(cycling, "r", 10)).toEqual([
      { key: "r", symbol: "→" },
      { key: "r", symbol: "⇒" },
      { key: "ra", symbol: "↣" },
      { key: "rb", symbol: "↦" },
    ]);
    expect(completionEntries(cycling, "r", 3)).toHaveLength(3);
  });

  it("should ignore empty keys and values", () => {
    expect(makeTable("\\", { "": "x", a: "" }).keys).toEqual([]);
  });

  it("should bundle Agda's common abbreviations", () => {
    const agda = makeTable(bundled.leader, bundled.abbreviations, bundled.candidates);
    const expected: Record<string, string> = {
      to: "→",
      "->": "→",
      all: "∀",
      lambda: "λ",
      Gl: "λ",
      "==": "≡",
      bN: "ℕ",
      bB: "𝔹",
      bZ: "ℤ",
      "<": "⟨",
      ">": "⟩",
      "[[": "⟦",
      "]]": "⟧",
      "{{": "⦃",
      "}}": "⦄",
      _1: "₁",
      "^2": "²",
      Sigma: "Σ",
      GS: "Σ",
      Gs: "σ",
      top: "⊤",
      bot: "⊥",
      "::": "∷",
      qed: "∎",
      ell: "ℓ",
      "u+": "⊎",
    };
    for (const [key, symbol] of Object.entries(expected))
      expect([key, agda.symbols.get(key)]).toEqual([key, symbol]);
    expect(agda.keys.length).toBeGreaterThan(500);
  });
});
