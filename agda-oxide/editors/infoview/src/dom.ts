// A small element builder. The infoview's CSP forbids inline styles and
// scripts, so attributes are set one by one and never as markup.

type Child = Node | string | false | null | undefined;

/** An element with attributes (a `class` string, `data-*`, ARIA, and
    others) and children. `false`, `null` and `undefined` children are
    skipped. */
export const h = <K extends keyof HTMLElementTagNameMap>(
  tag: K,
  attributes: Record<string, string | number | boolean | undefined> = {},
  ...children: Child[]
): HTMLElementTagNameMap[K] => {
  const element = document.createElement(tag);
  for (const [name, value] of Object.entries(attributes)) {
    if (value === undefined || value === false) continue;
    element.setAttribute(name, value === true ? "" : String(value));
  }
  for (const child of children)
    if (child !== false && child !== null && child !== undefined) element.append(child);
  return element;
};

const svgNamespace = "http://www.w3.org/2000/svg";

export const svg = <K extends keyof SVGElementTagNameMap>(
  tag: K,
  attributes: Record<string, string | number> = {},
  ...children: (Node | string)[]
): SVGElementTagNameMap[K] => {
  const element = document.createElementNS(svgNamespace, tag);
  for (const [name, value] of Object.entries(attributes)) element.setAttribute(name, String(value));
  element.append(...children);
  return element;
};

/** A button with an accessible label and an optional keyboard shortcut,
    shown in its tooltip and announced to assistive technology. */
export const button = (
  label: string,
  action: () => void,
  options: { key?: string; title?: string; className?: string; pressed?: boolean } = {},
): HTMLButtonElement => {
  const element = h(
    "button",
    {
      type: "button",
      class: options.className,
      title: options.key ? `${options.title ?? label} (${options.key})` : options.title,
      "aria-keyshortcuts": options.key,
      "aria-pressed": options.pressed === undefined ? undefined : String(options.pressed),
    },
    label,
  );
  element.addEventListener("click", action);
  return element;
};

/** One-based `line:column` of a zero-based LSP position. */
export const lineColumn = (position: { line: number; character: number }) =>
  `${position.line + 1}:${position.character + 1}`;
