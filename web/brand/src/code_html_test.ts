import { describe, expect, it } from "vite-plus/test";
import { codeStyles, decodeTokens, renderCode } from "./code_html.ts";
import { semanticColors } from "./code_palette.ts";

describe("static code blocks", () => {
  it("should decode the relative encoding of semantic tokens", () => {
    const types = ["keyword", "function", "comment"];
    // [module] at 0:0, [f] at 1:0 and 1:4, a comment at 2:2.
    const data = [0, 0, 6, 0, 0, 1, 0, 1, 1, 1, 0, 4, 1, 1, 0, 1, 2, 7, 2, 0];
    expect(decodeTokens(data, types)).toEqual([
      { line: 0, start: 0, length: 6, type: "keyword" },
      { line: 1, start: 0, length: 1, type: "function" },
      { line: 1, start: 4, length: 1, type: "function" },
      { line: 2, start: 2, length: 7, type: "comment" },
    ]);
  });

  it("should wrap tokens in classed spans and escape the rest", () => {
    const text = "f : A → A\nf x = x -- <id>";
    const html = renderCode(text, [
      { line: 0, start: 0, length: 1, type: "function" },
      { line: 0, start: 6, length: 1, type: "operator" },
      { line: 1, start: 8, length: 7, type: "comment" },
    ]);
    expect(html).toBe(
      '<span class="tok-function">f</span> : A <span class="tok-operator">→</span> A\n' +
        'f x = x <span class="tok-comment">-- &lt;id&gt;</span>',
    );
  });

  it("should color each class as the playground does", () => {
    const styles = codeStyles();
    for (const [type, color] of Object.entries(semanticColors)) {
      expect(styles).toContain(`.tok-${type} { color: ${color};`);
    }
  });
});
