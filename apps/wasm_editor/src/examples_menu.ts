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
 * The list is grouped by field and topic and narrowed by the filter, which
 * also matches field and topic names. The arrow keys,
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
    const number = document.createElement("span");
    number.className = "example-number";
    number.textContent = example.number;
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
    if (example.number) title.prepend(number, " ");
    button.append(title, description);
    button.addEventListener("click", () => pick(example));
    const { group, section } = example;
    const terms = [
      example.number,
      example.title,
      example.description,
      group && `${group.number} ${group.name}`,
      section && `${section.number} ${section.name}`,
      example.id,
    ]
      .join(" ")
      .toLowerCase();
    return { example, button, terms };
  });
  const buttons = entries.map(({ button }) => button);

  // Consecutive examples of one field share a section headed by its name,
  // and those of one topic within it share a group headed by the topic.
  // A heading hides with its last shown example.
  const containers: { element: HTMLElement; buttons: HTMLButtonElement[] }[] = [];
  function container(tag: "section" | "div", className: string, heading?: HTMLElement) {
    const element = document.createElement(tag);
    element.className = className;
    if (heading) {
      heading.id = `example-heading-${containers.length}`;
      element.setAttribute("aria-labelledby", heading.id);
      element.append(heading);
    }
    const created = { element, buttons: [] as HTMLButtonElement[] };
    containers.push(created);
    return created;
  }
  function heading(tag: "h3" | "h4", className: string, text: string) {
    const element = document.createElement(tag);
    element.className = className;
    element.textContent = text;
    return element;
  }

  const fields: HTMLElement[] = [];
  let field: (typeof containers)[number] | undefined;
  let topic: (typeof containers)[number] | undefined;
  let fieldName: string | undefined;
  let topicName: string | undefined;
  for (const { example, button } of entries) {
    const { group, section } = example;
    if (!field || group?.number !== fieldName) {
      fieldName = group?.number;
      field = container(
        "section",
        "example-group",
        group && heading("h3", "example-group-heading", `${group.number} ${group.name}`),
      );
      fields.push(field.element);
      topic = undefined;
      topicName = undefined;
    }
    if (section && section.number !== topicName) {
      topicName = section.number;
      topic = container(
        "div",
        "example-topic",
        heading("h4", "example-topic-heading", `${section.number} ${section.name}`),
      );
      topic.element.setAttribute("role", "group");
      field.element.append(topic.element);
    }
    (topic ?? field).element.append(button);
    field.buttons.push(button);
    topic?.buttons.push(button);
  }
  list.replaceChildren(...fields);

  function applyFilter() {
    const words = filter.value.toLowerCase().split(/\s+/).filter(Boolean);
    for (const { button, terms } of entries) {
      button.hidden = !words.every((word) => terms.includes(word));
    }
    for (const { element, buttons } of containers) {
      element.hidden = buttons.every((button) => button.hidden);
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
