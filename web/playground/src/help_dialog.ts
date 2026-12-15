import { renderInputReference } from "./input_method_view";

export type HelpDialog = {
  toggle: HTMLButtonElement;
  dialog: HTMLDialogElement;
  close: HTMLButtonElement;
  filter: HTMLInputElement;
  abbreviations: HTMLDListElement;
  /** Shown when the filter matches no abbreviation. */
  empty: HTMLElement;
};

/**
 * Opens the help dialog from its button: the input method's reference with a
 * search, the keyboard shortcuts, and notes on the playground. The dialog is
 * modal; Escape, the close button, and a click outside close it, and focus
 * returns to the button.
 */
export function connectHelpDialog({
  toggle,
  dialog,
  close,
  filter,
  abbreviations,
  empty,
}: HelpDialog) {
  renderInputReference(abbreviations);
  const pairs = [...abbreviations.children].map((pair) => ({
    pair: pair as HTMLElement,
    terms: (pair.textContent ?? "").toLowerCase(),
  }));

  filter.addEventListener("input", () => {
    const query = filter.value.trim().toLowerCase().replace(/^\\/, "");
    for (const { pair, terms } of pairs) pair.hidden = !terms.includes(query);
    empty.hidden = pairs.some(({ pair }) => !pair.hidden);
  });

  toggle.addEventListener("click", () => {
    dialog.showModal();
    toggle.setAttribute("aria-expanded", "true");
    // A phone would raise its keyboard for the search; it starts on Close.
    if (!window.matchMedia("(pointer: coarse)").matches) filter.focus();
  });
  close.addEventListener("click", () => dialog.close());
  // Escape closes even from the search, which would otherwise first clear it.
  dialog.addEventListener("keydown", (event) => {
    if (event.key !== "Escape") return;
    event.preventDefault();
    dialog.close();
  });
  // A click on the backdrop lands on the dialog element outside its box.
  dialog.addEventListener("click", (event) => {
    const box = dialog.getBoundingClientRect();
    const inside =
      event.clientX >= box.left &&
      event.clientX <= box.right &&
      event.clientY >= box.top &&
      event.clientY <= box.bottom;
    if (!inside) dialog.close();
  });
  dialog.addEventListener("close", () => {
    toggle.setAttribute("aria-expanded", "false");
    toggle.focus();
  });
}
