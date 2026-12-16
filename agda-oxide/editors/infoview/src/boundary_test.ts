import { describe, expect, it } from "vite-plus/test";
import { parseFace, placement, shape } from "./boundary";

const displays = (...texts: string[]) => texts.map((text) => ({ text }));

describe("Cubical boundaries", () => {
  it("should read faces with one or more interval conditions", () => {
    expect(parseFace("i = i0 ⊢ p j", 0)).toEqual({
      atoms: [{ variable: "i", end: 0 }],
      term: "p j",
      index: 0,
    });
    expect(parseFace("(i = i1) ∧ (j = i0) ⊢ y", 3)).toEqual({
      atoms: [
        { variable: "i", end: 1 },
        { variable: "j", end: 0 },
      ],
      term: "y",
      index: 3,
    });
    expect(parseFace("i = i1, j = 1 ⊢ y", 0)?.atoms).toEqual([
      { variable: "i", end: 1 },
      { variable: "j", end: 1 },
    ]);
  });

  it("should reject entries that are not faces", () => {
    expect(parseFace("x ≡ y", 0)).toBeUndefined();
    expect(parseFace("i ⊢ x", 0)).toBeUndefined();
    expect(parseFace(" ⊢ x", 0)).toBeUndefined();
    expect(parseFace("i = i0 ⊢ ", 0)).toBeUndefined();
  });

  it("should draw a segment for one variable and a square for two", () => {
    expect(shape(displays("i = i0 ⊢ x", "i = i1 ⊢ y"))?.dimension).toBe(1);
    const square = shape(displays("i = i0 ⊢ p j", "i = i1 ⊢ y", "j = i0 ⊢ p i", "j = i1 ⊢ y"))!;
    expect(square.variables).toEqual(["i", "j"]);
    expect(placement(square, square.faces[0])).toEqual({ from: [0, 0], to: [0, 1] });
    expect(placement(square, square.faces[3])).toEqual({ from: [0, 1], to: [1, 1] });
    const corner = parseFace("i = i1 ∧ j = i0 ⊢ y", 0)!;
    expect(placement(square, corner)).toEqual({ from: [1, 0], to: [1, 0] });
  });

  it("should not draw three variables, unreadable entries or contradictions", () => {
    expect(shape(displays("i = i0 ⊢ a", "j = i0 ⊢ b", "k = i0 ⊢ c"))).toBeUndefined();
    expect(shape(displays("i = i0 ⊢ a", "nonsense"))).toBeUndefined();
    expect(shape([])).toBeUndefined();
    const square = shape(displays("i = i0 ⊢ a", "j = i0 ⊢ b"))!;
    expect(placement(square, parseFace("i = i0 ∧ i = i1 ⊢ c", 0)!)).toBeUndefined();
  });
});
