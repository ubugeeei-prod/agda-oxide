import type { Example } from "./examples";

export type ExamplesMenu = {
  /** The page element that carries `data-examples-open`, as the design CSS expects. */
  workbench: HTMLElement;
  toggle: HTMLButtonElement;
  panel: HTMLElement;
  filter: HTMLInputElement;
  list: HTMLElement;
  /** Shown when the filter matches no example. */
  empty: HTMLElement;
};

/**
 * Opens the examples list from its toggle and reports the chosen example.
 * The list is grouped by section and narrowed by the filter. The arrow keys,
 * Home, and End move between the visible examples, and Enter in the filter
 * opens the first match. Escape and a click elsewhere close the list; Escape
 * returns focus to the toggle.
 */
export function connectExamplesMenu(
  { workbench, toggle, panel, filter, list, empty }: ExamplesMenu,
  examples: readonly Example[],
  choose: (example: Example) => void,
) {
  function setOpen(open: boolean) {
    workbench.dataset.examplesOpen = String(open);
    toggle.setAttribute("aria-expanded", String(open));
  }

  function pick(example: Example) {
    setOpen(false);
    toggle.focus();
    choose(example);
  }

  const entries = examples.map((example) => {
    const button = document.createElement("button");
    button.type = "button";
    button.className = "example-button";
    button.dataset.example = example.id;
    const title = document.createElement("span");
    title.className = "example-title";
    title.id = `example-title-${example.id}`;
    title.textContent = example.title;
    const description = document.createElement("span");
    description.className = "example-description";
    description.id = `example-description-${example.id}`;
    description.textContent = example.description;
    button.setAttribute("aria-labelledby", title.id);
    button.setAttribute("aria-describedby", description.id);
    button.append(title, description);
    button.addEventListener("click", () => pick(example));
    const terms = [example.title, example.description, example.group ?? "", example.id]
      .join(" ")
      .toLowerCase();
    return { example, button, terms };
  });
  const buttons = entries.map(({ button }) => button);

  // Consecutive examples of one group share a section headed by its name.
  const sections: { section: HTMLElement; buttons: HTMLButtonElement[] }[] = [];
  let previous: string | undefined;
  for (const { example, button } of entries) {
    if (sections.length === 0 || example.group !== previous) {
      const section = document.createElement("section");
      section.className = "example-group";
      if (example.group !== undefined) {
        const heading = document.createElement("h3");
        heading.className = "example-group-heading";
        heading.id = `example-group-${sections.length}`;
        heading.textContent = example.group;
        section.setAttribute("aria-labelledby", heading.id);
        section.append(heading);
      }
      sections.push({ section, buttons: [] });
      previous = example.group;
    }
    const current = sections[sections.length - 1];
    current.section.append(button);
    current.buttons.push(button);
  }
  list.replaceChildren(...sections.map(({ section }) => section));

  function applyFilter() {
    const words = filter.value.toLowerCase().split(/\s+/).filter(Boolean);
    for (const { button, terms } of entries) {
      button.hidden = !words.every((word) => terms.includes(word));
    }
    for (const { section, buttons } of sections) {
      section.hidden = buttons.every((button) => button.hidden);
    }
    empty.hidden = buttons.some((button) => !button.hidden);
  }
  filter.addEventListener("input", applyFilter);

  const visible = () => buttons.filter((button) => !button.hidden);

  filter.addEventListener("keydown", (event) => {
    const [first] = visible();
    if (!first) return;
    if (event.key === "ArrowDown") {
      event.preventDefault();
      first.focus();
    } else if (event.key === "Enter") {
      event.preventDefault();
      first.click();
    }
  });
  list.addEventListener("keydown", (event) => {
    const shown = visible();
    const index = shown.findIndex((button) => button === document.activeElement);
    if (index < 0) return;
    const target =
      event.key === "ArrowDown"
        ? shown[Math.min(index + 1, shown.length - 1)]
        : event.key === "ArrowUp"
          ? index === 0
            ? filter
            : shown[index - 1]
          : event.key === "Home"
            ? shown[0]
            : event.key === "End"
              ? shown[shown.length - 1]
              : undefined;
    if (!target) return;
    event.preventDefault();
    target.focus();
  });

  toggle.addEventListener("click", () => {
    const open = toggle.getAttribute("aria-expanded") !== "true";
    setOpen(open);
    if (!open) return;
    const shown = visible();
    (shown.find((button) => button.ariaCurrent) ?? shown[0] ?? filter).focus();
  });
  panel.addEventListener("keydown", (event) => {
    if (event.key !== "Escape") return;
    setOpen(false);
    toggle.focus();
  });
  document.addEventListener("pointerdown", ({ target }) => {
    if (target instanceof Node && !panel.contains(target) && !toggle.contains(target)) {
      setOpen(false);
    }
  });
  setOpen(false);
  applyFilter();

  /** Marks the example shown in the editor. */
  return (current: Example) => {
    for (const button of buttons) {
      if (button.dataset.example === current.id) button.setAttribute("aria-current", "page");
      else button.removeAttribute("aria-current");
    }
  };
}
