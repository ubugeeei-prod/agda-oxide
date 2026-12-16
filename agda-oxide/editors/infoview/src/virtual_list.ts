// A list that renders only the rows near the viewport, so a context with
// tens of thousands of entries costs as much as one screenful.

export const virtualThreshold = 300;

export type Rows = {
  count: number;
  render(index: number): HTMLElement;
};

/** Render `rows` into `container`, all at once below the threshold and
    windowed above it, where every row is one line of `rowHeight` pixels.
    Returns a function that scrolls a row into view. */
export const renderRows = (
  container: HTMLElement,
  rows: Rows,
  scroller: HTMLElement,
  rowHeight = 22,
): ((index: number) => HTMLElement | undefined) => {
  container.replaceChildren();
  if (rows.count <= virtualThreshold) {
    const elements = Array.from({ length: rows.count }, (_, k) => rows.render(k));
    container.classList.remove("virtual");
    container.append(...elements);
    return (index) => {
      const element = elements[index];
      element?.scrollIntoView({ block: "nearest" });
      return element;
    };
  }
  container.classList.add("virtual");
  container.style.height = `${rows.count * rowHeight}px`;
  const shown = new Map<number, HTMLElement>();
  const overscan = 20;
  const update = () => {
    if (!container.isConnected) {
      scroller.removeEventListener("scroll", update);
      return;
    }
    const top = scroller.scrollTop - (container.offsetTop - scroller.offsetTop);
    const first = Math.max(0, Math.floor(top / rowHeight) - overscan);
    const last = Math.min(
      rows.count - 1,
      Math.ceil((top + scroller.clientHeight) / rowHeight) + overscan,
    );
    for (const [index, element] of shown)
      if (index < first || index > last) {
        element.remove();
        shown.delete(index);
      }
    for (let index = first; index <= last; index++) {
      if (shown.has(index)) continue;
      const element = rows.render(index);
      element.style.top = `${index * rowHeight}px`;
      shown.set(index, element);
      container.append(element);
    }
  };
  scroller.addEventListener("scroll", update, { passive: true });
  requestAnimationFrame(update);
  update();
  return (index) => {
    const top = container.offsetTop - scroller.offsetTop + index * rowHeight;
    if (top < scroller.scrollTop) scroller.scrollTop = top;
    else if (top + rowHeight > scroller.scrollTop + scroller.clientHeight)
      scroller.scrollTop = top + rowHeight - scroller.clientHeight;
    update();
    return shown.get(index);
  };
};
