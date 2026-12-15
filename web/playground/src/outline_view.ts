import type { CheckState, DocumentSymbol } from "./checker";

type Range = DocumentSymbol["location"]["range"];

export function createOutline(
  panel: HTMLElement,
  list: HTMLUListElement,
  note: HTMLElement,
  reveal: (range: Range) => void,
) {
  let current: CheckState = { kind: "checking" };
  let rendered: CheckState | undefined;

  function show() {
    if (current === rendered) return;
    rendered = current;
    const symbols = current.kind === "checked" ? current.symbols : [];
    panel.setAttribute("aria-busy", String(current.kind === "checking"));
    list.replaceChildren(
      ...symbols.map(({ name, location }) => {
        const item = document.createElement("li");
        const button = document.createElement("button");
        button.type = "button";
        const identifier = document.createElement("code");
        identifier.textContent = name;
        const line = document.createElement("span");
        line.textContent = String(location.range.start.line + 1);
        line.setAttribute("aria-hidden", "true");
        button.append(identifier, line);
        button.addEventListener("click", () => reveal(location.range));
        item.append(button);
        return item;
      }),
    );
    list.hidden = symbols.length === 0;
    note.hidden = symbols.length !== 0;
    note.textContent =
      current.kind === "checking"
        ? "Checking…"
        : "No declarations are available for this revision.";
  }

  return {
    show,
    update(state: CheckState) {
      current = state;
      if (!panel.hidden) show();
    },
  };
}
