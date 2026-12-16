import { describe, expect, it } from "vite-plus/test";
import { goalText, infoviewPage, renderInfoview, type InfoviewState } from "./infoview_html";
import type { Goal } from "./protocol";

const goal: Goal = {
  id: "0",
  range: { start: { line: 4, character: 6 }, end: { line: 4, character: 7 } },
  type: { text: "Vec A (suc n)" },
  context: [
    { name: "A", type: { text: "Set" }, kind: "local" },
    { name: "n", type: { text: "ℕ" }, kind: "local" },
    { name: "x", type: { text: "A" }, value: { text: "a" }, kind: "letBound" },
    { name: ".h", type: { text: "<img src=x onerror=alert(1)>" }, kind: "local", hidden: true },
  ],
  constraints: [{ text: "_1 := n" }],
};

function state(overrides: Partial<InfoviewState> = {}): InfoviewState {
  return {
    connected: true,
    status: "ready",
    diagnostics: [],
    messages: [],
    goals: [goal],
    pins: [],
    history: [],
    actions: new Set(["ag2o.give", "ag2o.refine", "ag2o.caseSplit"]),
    goal,
    ...overrides,
  };
}

describe("infoview rendering", () => {
  it("should show the goal type, context and constraints", () => {
    const { html } = renderInfoview(state());
    expect(html).toContain(`<span class="goal-type">Vec A (suc n)</span>`);
    expect(html).toContain(`<span class="hyp-name">n</span>`);
    expect(html).toContain(
      `Context <span class="count">3</span> <span class="muted">(1 hidden)</span>`,
    );
    expect(html).toContain("_1 := n");
  });

  it("should escape every text the checker printed", () => {
    const { html } = renderInfoview(
      state({
        messages: [{ severity: 1, text: "</pre><script>alert(1)</script>" }],
        file: `"><svg onload=x>`,
      }),
    );
    expect(html).not.toMatch(/<(script|img|svg)\b/);
    expect(html).toContain("&lt;img src=x onerror=alert(1)&gt;");
  });

  it("should offer only the actions the server supports", () => {
    const { html } = renderInfoview(state({ actions: new Set(["ag2o.give"]) }));
    expect(html).toContain(`data-action="give"`);
    expect(html).not.toContain(`data-action="refine"`);
    expect(html).not.toContain(`data-action="split-var"`);
  });

  it("should offer a case split per local variable", () => {
    const { html } = renderInfoview(state());
    expect(html).toContain(`data-action="split-var" data-goal="0" data-name="n"`);
    expect(html).not.toContain(`data-name="x"`);
  });

  it("should highlight what changed since the previous goal", () => {
    const previous = { ...goal, type: { text: "Vec A n" } };
    const { html } = renderInfoview(state({ previous }));
    expect(html).toContain(`Vec A <mark class="diff">(suc</mark> n<mark class="diff">)</mark>`);
    expect(html).toContain(`class="badge"`);
  });

  it("should keep copy texts host side", () => {
    const { html, refs } = renderInfoview(state());
    expect(html).toContain(`data-action="copy" data-text="0"`);
    expect(refs.texts[0]).toBe(goalText(goal));
  });

  it("should explain the degraded mode", () => {
    const { html } = renderInfoview(state({ connected: false, goal: undefined, goals: [] }));
    expect(html).toContain("does not implement the ag2o infoview extensions");
  });

  it("should render pins with an unpin button and no edit actions", () => {
    const { html } = renderInfoview(
      state({
        goal: undefined,
        pins: [{ key: "k", uri: "file:///A.agda", label: "A.agda:5", goal, stale: true }],
      }),
    );
    expect(html).toContain(`data-action="unpin" data-pin="k"`);
    expect(html).toContain("(outdated)");
    expect(html).not.toContain(`data-action="give"`);
  });
});

describe("goal text", () => {
  it("should print the goal as Agda's goal buffer does", () => {
    expect(goalText({ ...goal, context: goal.context.slice(0, 3) })).toBe(
      ["Goal: Vec A (suc n)", "—".repeat(60), "A : Set", "n : ℕ", "x : A = a", "_1 := n"].join(
        "\n",
      ),
    );
  });
});

describe("infoview page", () => {
  it("should allow only local styles and the nonce script", () => {
    const page = infoviewPage({
      nonce: "abc",
      cspSource: "vscode-resource:",
      styleUri: "s.css",
      scriptUri: "i.js",
    });
    expect(page).toContain(
      `content="default-src &#39;none&#39;; style-src vscode-resource:; script-src &#39;nonce-abc&#39;; font-src vscode-resource:; img-src data:"`,
    );
    expect(page).toContain(`<script nonce="abc" src="i.js"></script>`);
    expect(page).not.toMatch(/https?:/);
  });
});
