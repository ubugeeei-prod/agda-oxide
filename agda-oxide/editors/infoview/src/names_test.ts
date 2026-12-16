import { describe, expect, it } from "vite-plus/test";
import { hoverText } from "./names";

describe("Hover text", () => {
  it("should strip Markdown code fences from markup contents", () => {
    expect(hoverText({ kind: "markdown", value: "```agda\nNat : Set\n```" })).toBe("Nat : Set");
  });

  it("should join marked strings and plain strings", () => {
    expect(hoverText(["a", { language: "agda", value: "b : B" }])).toBe("a\nb : B");
    expect(hoverText("plain")).toBe("plain");
  });

  it("should answer nothing for empty or missing contents", () => {
    expect(hoverText(undefined)).toBeUndefined();
    expect(hoverText({ kind: "markdown", value: "```\n```" })).toBeUndefined();
  });

  it("should bound long hovers to six lines", () => {
    const text = hoverText(Array.from({ length: 10 }, (_, k) => `line ${k}`).join("\n"))!;
    expect(text.split("\n")).toHaveLength(6);
    expect(text.endsWith("…")).toBe(true);
  });
});
