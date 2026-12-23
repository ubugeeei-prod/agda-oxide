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

type Entry = {
  example: Example;
  button: HTMLButtonElement;
  /** What the filter matches, in lower case. */
  terms: string;
};

/** A section or topic of the list, which hides with its last shown example. */
type Container = { element: HTMLElement; buttons: HTMLButtonElement[] };

function textElement<Tag extends "span" | "h3" | "h4">(tag: Tag, className: string, text: string) {
  const element = document.createElement(tag);
  element.className = className;
  element.textContent = text;
  return element;
}

function exampleButton(example: Example): HTMLButtonElement {
  const button = document.createElement("button");
  button.type = "button";
  button.className = "example-button";
  button.dataset.example = example.id;
  const title = textElement("span", "example-title", example.title);
  title.id = `example-title-${example.id}`;
  if (example.number) {
    title.prepend(textElement("span", "example-number", `${example.number}.`), " ");
  }
  const description = textElement("span", "example-description", example.description);
  description.id = `example-description-${example.id}`;
  button.setAttribute("aria-labelledby", title.id);
  button.setAttribute("aria-describedby", description.id);
  button.append(title, description);
  return button;
}

function searchTerms({ number, title, description, group, topic, id }: Example): string {
  return [
    number && `${number}.`,
    title,
    description,
    group && `${group.number}. ${group.name}`,
    topic,
    id,
  ]
    .join(" ")
    .toLowerCase();
}

/**
 * Consecutive examples of one field share a section headed by its name, and
 * those of one topic within it share a group headed by the topic. Returns the
 * sections in order, and every container.
 */
function groupExamples(entries: readonly Entry[]) {
  const containers: Container[] = [];
  function container(tag: "section" | "div", className: string, heading?: HTMLElement) {
    const element = document.createElement(tag);
    element.className = className;
    if (heading) {
      heading.id = `example-heading-${containers.length}`;
      element.setAttribute("aria-labelledby", heading.id);
      element.append(heading);
    }
    const created: Container = { element, buttons: [] };
    containers.push(created);
    return created;
  }

  const fields: HTMLElement[] = [];
  let field: Container | undefined;
  let topic: Container | undefined;
  let fieldName: string | undefined;
  let topicName: string | undefined;
  for (const { example, button } of entries) {
    const { group, topic: topicLabel } = example;
    if (!field || group?.number !== fieldName) {
      fieldName = group?.number;
      field = container(
        "section",
        "example-group",
        group && textElement("h3", "example-group-heading", `${group.number}. ${group.name}`),
      );
      fields.push(field.element);
      topic = undefined;
      topicName = undefined;
    }
    if (topicLabel !== topicName) {
      topicName = topicLabel;
      topic = undefined;
    }
    if (topicLabel && !topic) {
      topic = container(
        "div",
        "example-topic",
        textElement("h4", "example-topic-heading", topicLabel),
      );
      topic.element.setAttribute("role", "group");
      field.element.append(topic.element);
    }
    (topic ?? field).element.append(button);
    field.buttons.push(button);
    topic?.buttons.push(button);
  }
  return { fields, containers };
}

/** The element that a key moves to from the example at `index`. */
function keyTarget(
  key: string,
  shown: readonly HTMLButtonElement[],
  index: number,
  filter: HTMLElement,
): HTMLElement | undefined {
  switch (key) {
    case "ArrowDown":
      return shown[Math.min(index + 1, shown.length - 1)];
    case "ArrowUp":
      return index === 0 ? filter : shown[index - 1];
    case "Home":
      return shown[0];
    case "End":
      return shown[shown.length - 1];
    default:
      return undefined;
  }
}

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

  const entries = examples.map((example): Entry => {
    const button = exampleButton(example);
    button.addEventListener("click", () => pick(example));
    return { example, button, terms: searchTerms(example) };
  });
  const buttons = entries.map(({ button }) => button);
  const { fields, containers } = groupExamples(entries);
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
    const target = keyTarget(event.key, shown, index, filter);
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
  return (current: Example | undefined) => {
    for (const button of buttons) {
      if (button.dataset.example === current?.id) button.setAttribute("aria-current", "page");
      else button.removeAttribute("aria-current");
    }
  };
}
