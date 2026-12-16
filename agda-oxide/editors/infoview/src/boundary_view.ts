// Draw a cubical goal's boundary: a segment for one interval variable, a
// square for two, with each face's required term at its edge or corner.

import { placement, shape, type Face, type Shape } from "./boundary";
import { h, svg } from "./dom";
import type { Display } from "./protocol";

const size = 140;
const margin = 80;
const at = ([x, y]: [number, number]): [number, number] => [
  margin + x * size,
  margin + (1 - y) * size,
];

const clip = (text: string, length = 18) =>
  text.length > length ? `${text.slice(0, length - 1)}…` : text;

const describe = (face: Face) =>
  `${face.atoms.map((atom) => `${atom.variable} = i${atom.end}`).join(" ∧ ")} ⊢ ${face.term}`;

/** Where a label goes for a face, outside the square. */
const labelAt = (dimensions: Shape, from: [number, number], to: [number, number]) => {
  const [x1, y1] = at(from);
  const [x2, y2] = at(to);
  const cx = (x1 + x2) / 2;
  const cy = (y1 + y2) / 2;
  if (dimensions.dimension === 1) return { x: cx, y: cy - 14, anchor: "middle" };
  const dx = cx - (margin + size / 2);
  const dy = cy - (margin + size / 2);
  if (Math.abs(dx) > Math.abs(dy))
    return { x: cx + Math.sign(dx) * 8, y: cy + 4, anchor: dx > 0 ? "start" : "end" };
  return { x: cx, y: cy + (dy > 0 ? 18 : -8), anchor: "middle" };
};

/** The boundary figure of a goal, or `undefined` when it cannot be drawn. */
export const renderBoundary = (
  boundary: readonly Display[] | undefined,
  select: (index: number) => void,
): HTMLElement | undefined => {
  const dimensions = shape(boundary);
  if (!dimensions) return undefined;
  const height = dimensions.dimension === 1 ? 70 : size + 2 * margin - 60;
  const figure = svg("svg", {
    class: "boundary-figure",
    viewBox: `0 ${dimensions.dimension === 1 ? margin - 40 : 30} ${size + 2 * margin} ${height}`,
    role: "img",
  });
  const [x, y] = dimensions.variables;
  const title = `Boundary over ${dimensions.variables.join(" and ")}: ${dimensions.faces
    .map(describe)
    .join("; ")}`;
  figure.setAttribute("aria-label", title);
  if (dimensions.dimension === 2) {
    const [left, top] = at([0, 1]);
    figure.append(
      svg("rect", { x: left, y: top, width: size, height: size, class: "cell" }),
      // The axes leave the origin corner, clear of the edge labels.
      svg("text", { x: margin + 6, y: margin + size + 36, class: "axis" }, `${x} →`),
      svg(
        "text",
        { x: margin - 14, y: margin + size - 6, class: "axis", "text-anchor": "end" },
        `${y} ↑`,
      ),
    );
  } else {
    const [x1, y1] = at([0, 0]);
    const [x2] = at([1, 0]);
    figure.append(
      svg("line", { x1, y1, x2, y2: y1, class: "cell" }),
      svg("text", { x: margin + size / 2, y: y1 + 22, class: "axis" }, `${x} →`),
    );
  }
  for (const face of dimensions.faces) {
    const place = placement(dimensions, face);
    if (!place) continue;
    const [x1, y1] = at(place.from);
    const [x2, y2] = at(place.to);
    const group = svg("g", { class: "face", tabindex: 0, role: "button" });
    group.setAttribute("aria-label", describe(face));
    group.append(svg("title", {}, describe(face)));
    if (x1 === x2 && y1 === y2) group.append(svg("circle", { cx: x1, cy: y1, r: 5 }));
    else group.append(svg("line", { x1, y1, x2, y2 }));
    const label = labelAt(dimensions, place.from, place.to);
    group.append(
      svg("text", { x: label.x, y: label.y, "text-anchor": label.anchor }, clip(face.term)),
    );
    const choose = () => select(face.index);
    group.addEventListener("click", choose);
    group.addEventListener("keydown", (event) => {
      if (event.key === "Enter" || event.key === " ") {
        event.preventDefault();
        choose();
      }
    });
    figure.append(group);
  }
  return h("div", { class: "boundary" }, figure);
};
