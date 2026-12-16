// Checked fills for the goal at the cursor, from the server's proof search
// (`ag2o/fills` under `synthesis`). Every fill already type-checks in the
// goal's place; one click gives it.

import { button, h } from "./dom";
import { icon } from "./icons";
import { heading } from "./sections";
import type { Range } from "./protocol";

export type Fill = { text: string; replacement: string; cost: number };

export type FillsResult = {
  version: number;
  range?: Range;
  fills: Fill[];
  rejected?: { text: string; reason: string }[];
  exhausted?: boolean;
  steps?: number;
  error?: string;
};

/** The search state of one goal: asked, answered, or failed. */
export type Search =
  | { state: "searching" }
  | { state: "done"; result: FillsResult }
  | { state: "failed"; message: string };

/** The most fills shown; the rest are counted. */
export const shownFills = 8;

export const renderFills = (
  search: Search | undefined,
  give: (fill: Fill) => void,
  readOnly: boolean,
): HTMLElement | undefined => {
  if (!search) return undefined;
  const section = h(
    "section",
    {
      class: "fills",
      "aria-label": "Proof search",
      "aria-busy": String(search.state === "searching"),
    },
    heading("Proof search", undefined, "lightbulb"),
  );
  if (search.state === "searching") {
    section.append(h("p", { class: "note searching" }, icon("loading", "spin"), "Searching…"));
    return section;
  }
  if (search.state === "failed") {
    section.append(h("p", { class: "note" }, search.message));
    return section;
  }
  const { fills, rejected, exhausted, steps, error } = search.result;
  if (error) section.append(h("p", { class: "note" }, error));
  const list = h("ol", { class: "fill-list" });
  for (const [index, fill] of fills.slice(0, shownFills).entries()) {
    const use = button("Give", () => give(fill), {
      className: index === 0 ? "secondary" : "quiet",
      title: `Give ${fill.text}`,
    });
    use.setAttribute("aria-label", `Give ${fill.text}`);
    use.disabled = readOnly;
    list.append(
      h(
        "li",
        {},
        h("code", { class: "fill" }, fill.text),
        h("span", { class: "cost", title: "Search cost" }, String(fill.cost)),
        use,
      ),
    );
  }
  if (fills.length) section.append(list);
  const notes = [
    fills.length === 0 && !error ? "No checked fill found." : "",
    fills.length > shownFills ? `${fills.length - shownFills} more` : "",
    rejected?.length ? `${rejected.length} rejected` : "",
    exhausted ? "budget exhausted" : "",
    steps !== undefined ? `${steps} steps` : "",
  ].filter(Boolean);
  if (notes.length) section.append(h("p", { class: "note" }, notes.join(" · ")));
  return section;
};
