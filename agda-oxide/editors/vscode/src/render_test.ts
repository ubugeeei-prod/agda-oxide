import { describe, expect, it } from "vite-plus/test";
import { diffBudget, diffMarks, escape, Refs, renderDisplay } from "./render";

const location = {
  uri: "file:///A.agda",
  range: { start: { line: 3, character: 0 }, end: { line: 3, character: 4 } },
};

describe("display rendering", () => {
  it("should escape every markup character", () => {
    expect(escape(`<a href="x">'&'</a>`)).toBe(
      "&lt;a href=&quot;x&quot;&gt;&#39;&amp;&#39;&lt;/a&gt;",
    );
  });

  it("should render plain text escaped", () => {
    expect(renderDisplay({ text: "x < y && <script>" }, new Refs())).toBe(
      "x &lt; y &amp;&amp; &lt;script&gt;",
    );
  });

  it("should wrap spans and number their definitions", () => {
    const refs = new Refs();
    const html = renderDisplay(
      {
        text: "Vec ℕ n",
        spans: [
          { start: 0, end: 3, kind: "datatype", definition: location },
          { start: 6, end: 7, kind: "bound" },
        ],
      },
      refs,
    );
    expect(html).toBe(
      `<span class="tok tok-datatype" data-loc="0" tabindex="0" role="link">Vec</span> ℕ <span class="tok tok-bound">n</span>`,
    );
    expect(refs.locations).toEqual([location]);
  });

  it("should fall back to a name for an unknown kind and drop invalid spans", () => {
    const html = renderDisplay(
      {
        text: "ab",
        spans: [
          { start: 0, end: 1, kind: 'evil" onclick="x' as never },
          { start: 1, end: 9, kind: "bound" },
          { start: 1, end: 1, kind: "bound" },
        ],
      },
      new Refs(),
    );
    expect(html).toBe(`<span class="tok tok-name">a</span>b`);
  });

  it("should mark changed ranges inside and across spans", () => {
    const html = renderDisplay(
      { text: "f xy", spans: [{ start: 2, end: 4, kind: "bound" }] },
      new Refs(),
      [[3, 4]],
    );
    expect(html).toBe(
      `f <span class="tok tok-bound">x</span><mark class="diff"><span class="tok tok-bound">y</span></mark>`,
    );
  });
});

describe("goal diff", () => {
  it("should mark nothing for equal text", () => {
    expect(diffMarks("A → B", "A → B")).toEqual([]);
  });

  it("should mark the inserted tokens only", () => {
    const after = "Vec A (suc n) ≡ Vec A n";
    expect(diffMarks("Vec A n ≡ Vec A n", after).map(([s, e]) => after.slice(s, e))).toEqual([
      "(suc",
      ")",
    ]);
    const replaced = "Vec B n";
    expect(diffMarks("Vec A n", replaced).map(([s, e]) => replaced.slice(s, e))).toEqual(["B"]);
  });

  it("should merge adjacent changes separated by spaces", () => {
    const after = "x + y + z";
    expect(diffMarks("w", after).map(([s, e]) => after.slice(s, e))).toEqual(["x + y + z"]);
  });

  it("should give up on inputs past the budget", () => {
    const big = "a ".repeat(Math.ceil(Math.sqrt(diffBudget)) + 10);
    expect(diffMarks(big, `${big}b`)).toEqual([]);
  });
});
