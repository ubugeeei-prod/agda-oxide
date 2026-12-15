import { describe, expect, it } from "vite-plus/test";
import { lookup, reference, translate } from "./input_method";

describe("Agda input method", () => {
  it("should translate the abbreviation that ends at the cursor", () => {
    expect(translate("f : A \\to")).toEqual({ length: 3, symbol: "→" });
  });

  it("should cover the requested abbreviations", () => {
    const expected = {
      to: "→",
      r: "→",
      l: "←",
      all: "∀",
      lambda: "λ",
      Gl: "λ",
      bN: "ℕ",
      "==": "≡",
      equiv: "≡",
      _1: "₁",
      _9: "₉",
      "^1": "¹",
      "^9": "⁹",
      top: "⊤",
      bot: "⊥",
      o: "∘",
      "<": "⟨",
      ">": "⟩",
      and: "∧",
      or: "∨",
      neg: "¬",
      u: "↑",
      x: "×",
      Sigma: "Σ",
      Pi: "Π",
      "::": "∷",
    };
    const actual = Object.fromEntries(Object.keys(expected).map((key) => [key, lookup(key)]));
    expect(actual).toEqual(expected);
  });

  it("should follow Agda's short names for Greek letters", () => {
    const actual = ["Ga", "Gb", "Gth", "GS", "Gp", "GP", "Go", "GO"].map(lookup);
    expect(actual).toEqual(["α", "β", "θ", "Σ", "ψ", "Ψ", "ω", "Ω"]);
  });

  it("should translate only the text after the last backslash", () => {
    expect(translate("\\to\\==")).toEqual({ length: 3, symbol: "≡" });
  });

  it("should leave unknown abbreviations and plain text alone", () => {
    expect([translate("\\nope"), translate("to"), translate("\\to "), translate("\\")]).toEqual([
      undefined,
      undefined,
      undefined,
      undefined,
    ]);
  });

  it("should not treat inherited object properties as abbreviations", () => {
    expect([lookup("constructor"), lookup("__proto__"), lookup("toString")]).toEqual([
      undefined,
      undefined,
      undefined,
    ]);
  });

  it("should list only defined abbreviations in the reference table", () => {
    expect(reference.filter(([, symbol]) => symbol === undefined)).toEqual([]);
  });
});
