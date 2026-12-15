/**
 * Switches the inspector's single tab panel between its sections. Arrow
 * keys, Home, and End move between tabs, as in the ARIA tabs pattern.
 */
export function connectInspectorTabs(
  body: HTMLElement,
  tabs: readonly { tab: HTMLButtonElement; section: HTMLElement; onSelect?: () => void }[],
) {
  function select(index: number, focus: boolean) {
    tabs.forEach(({ tab, section, onSelect }, i) => {
      const selected = i === index;
      tab.setAttribute("aria-selected", String(selected));
      tab.tabIndex = selected ? 0 : -1;
      section.hidden = !selected;
      if (selected) {
        body.setAttribute("aria-labelledby", tab.id);
        onSelect?.();
      }
    });
    if (focus) tabs[index]?.tab.focus();
  }

  tabs.forEach(({ tab }, index) => {
    tab.addEventListener("click", () => select(index, false));
    tab.addEventListener("keydown", (event) => {
      const last = tabs.length - 1;
      const next =
        event.key === "ArrowRight"
          ? (index + 1) % tabs.length
          : event.key === "ArrowLeft"
            ? (index + last) % tabs.length
            : event.key === "Home"
              ? 0
              : event.key === "End"
                ? last
                : undefined;
      if (next === undefined) return;
      event.preventDefault();
      select(next, true);
    });
  });
  select(0, false);
}
