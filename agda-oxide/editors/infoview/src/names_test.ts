import { describe, expect, it } from "vite-plus/test";
import { hoverParts } from "./names";

describe("Hover parts", () => {
  it("should take the signature from the first code block", () => {
    expect(hoverParts({ kind: "markdown", value: "```agda\nNat : Set\n```" })).toEqual({
      signature: "Nat : Set",
      caption: undefined,
      members: undefined,
      doc: undefined,
    });
  });

  it("should read the caption, the members and the documentation", () => {
    const value = [
      "```agda",
      "data Nat : Set",
      "```",
      "",
      "**data type** · `M.Nat` · module `M`",
      "",
      "Constructors:",
      "```agda",
      "zero : Nat",
      "suc  : Nat → Nat",
      "```",
      "",
      "---",
      "",
      "The natural numbers.",
    ].join("\n");
    expect(hoverParts({ kind: "markdown", value })).toEqual({
      signature: "data Nat : Set",
      caption: "data type · M.Nat · module M",
      members: "Constructors:\nzero : Nat\nsuc  : Nat → Nat",
      doc: "The natural numbers.",
    });
  });

  it("should join marked strings and plain strings", () => {
    expect(hoverParts(["a", { language: "agda", value: "b : B" }])).toMatchObject({
      signature: "b : B",
      caption: "a",
    });
    expect(hoverParts("plain")).toMatchObject({ signature: "plain" });
  });

  it("should answer nothing for empty or missing contents", () => {
    expect(hoverParts(undefined)).toBeUndefined();
    expect(hoverParts({ kind: "markdown", value: "```\n```" })).toBeUndefined();
  });

  it("should bound a long signature to eight lines", () => {
    const value = `\`\`\`agda\n${Array.from({ length: 12 }, (_, k) => `line ${k}`).join("\n")}\n\`\`\``;
    const { signature } = hoverParts({ kind: "markdown", value })!;
    expect(signature.split("\n")).toHaveLength(8);
    expect(signature.endsWith("…")).toBe(true);
  });
});
