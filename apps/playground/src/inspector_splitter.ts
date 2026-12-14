// The separator between the editor and the inspector sets the inspector's
// width. It is dragged with any pointer or moved with the keyboard, and the
// chosen width is kept across visits. Below the narrow breakpoint the
// inspector stacks under the editor and the separator is hidden.

/** The narrowest inspector that still shows its tabs and messages. */
export const minInspectorWidth = 220;
/** The widest inspector, so a wide window keeps most of its width for code. */
export const maxInspectorWidth = 720;
/** The narrowest editor the separator leaves. */
export const minEditorWidth = 360;
/** One Arrow key press; Shift moves four times as far. */
export const keyboardStep = 16;

/** Versioned so that a later meaning of the value can ignore old ones. */
export const storageKey = "ag2o.playground.inspector-width.v1";

export type Bounds = { min: number; max: number };

/** The widths the inspector may take when `available` pixels hold both panes. */
export function boundsFor(available: number): Bounds {
  const max = Math.min(maxInspectorWidth, available - minEditorWidth);
  return { min: minInspectorWidth, max: Math.max(minInspectorWidth, max) };
}

export function clamp(width: number, { min, max }: Bounds) {
  return Math.round(Math.min(max, Math.max(min, width)));
}

/** A stored width, or undefined if there is none or it is not a width. */
export function parseStoredWidth(value: string | null): number | undefined {
  if (value === null || !/^\d{1,4}$/.test(value)) return undefined;
  return Number(value);
}

type Storage = Pick<globalThis.Storage, "getItem" | "setItem" | "removeItem">;

export type InspectorSplitter = {
  /** The page element whose `--inspector-width` sets the grid column. */
  page: HTMLElement;
  splitter: HTMLElement;
  inspector: HTMLElement;
  workspace: HTMLElement;
  /** True while the inspector stacks under the editor. */
  narrow: MediaQueryList;
  storage?: Storage;
};

export function connectInspectorSplitter({
  page,
  splitter,
  inspector,
  workspace,
  narrow,
  storage = localStorage,
}: InspectorSplitter) {
  function bounds() {
    const style = getComputedStyle(workspace);
    const inner =
      workspace.clientWidth -
      Number.parseFloat(style.paddingLeft) -
      Number.parseFloat(style.paddingRight);
    return boundsFor(inner - splitter.getBoundingClientRect().width);
  }

  function report() {
    const { min, max } = bounds();
    const width = Math.round(inspector.getBoundingClientRect().width);
    splitter.setAttribute("aria-valuemin", String(min));
    splitter.setAttribute("aria-valuemax", String(max));
    splitter.setAttribute("aria-valuenow", String(width));
    splitter.setAttribute("aria-valuetext", `Inspector ${width} pixels wide`);
  }

  function apply(width: number | undefined, remember: boolean) {
    if (width === undefined) {
      page.style.removeProperty("--inspector-width");
      if (remember) storage.removeItem(storageKey);
    } else {
      const fitted = clamp(width, bounds());
      page.style.setProperty("--inspector-width", `${fitted}px`);
      if (remember) storage.setItem(storageKey, String(fitted));
    }
    report();
  }

  const current = () => inspector.getBoundingClientRect().width;
  const stored = () => parseStoredWidth(storage.getItem(storageKey));

  // Dragging: the separator follows the pointer, so moving left widens the
  // inspector. Pointer capture keeps the drag when the pointer leaves it.
  let drag: { pointer: number; x: number; width: number } | undefined;
  splitter.addEventListener("pointerdown", (event) => {
    if (narrow.matches || event.button !== 0) return;
    event.preventDefault();
    splitter.setPointerCapture(event.pointerId);
    splitter.focus();
    drag = { pointer: event.pointerId, x: event.clientX, width: current() };
    page.classList.add("resizing-inspector");
  });
  splitter.addEventListener("pointermove", (event) => {
    if (drag?.pointer !== event.pointerId) return;
    apply(drag.width + drag.x - event.clientX, true);
  });
  function endDrag(event: PointerEvent) {
    if (drag?.pointer !== event.pointerId) return;
    drag = undefined;
    page.classList.remove("resizing-inspector");
  }
  splitter.addEventListener("pointerup", endDrag);
  splitter.addEventListener("pointercancel", endDrag);
  splitter.addEventListener("dblclick", () => apply(undefined, true));

  splitter.addEventListener("keydown", (event) => {
    const step = event.shiftKey ? 4 * keyboardStep : keyboardStep;
    const { min, max } = bounds();
    const target =
      event.key === "ArrowLeft"
        ? current() + step
        : event.key === "ArrowRight"
          ? current() - step
          : event.key === "Home"
            ? min
            : event.key === "End"
              ? max
              : event.key === "Enter"
                ? null
                : undefined;
    if (target === undefined) return;
    event.preventDefault();
    apply(target ?? undefined, true);
  });

  // Keep a remembered width within the bounds of the current window, without
  // forgetting it, so a wider window gets it back.
  function refit() {
    if (narrow.matches) return;
    apply(stored(), false);
  }
  window.addEventListener("resize", refit);
  narrow.addEventListener("change", refit);
  refit();
}
