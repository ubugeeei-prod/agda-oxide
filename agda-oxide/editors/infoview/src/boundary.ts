// Cubical boundaries: the faces a goal must agree with, read from the printed
// `boundary` entries, such as `i = i0 ⊢ x` or `i = i1 ∧ j = i0 ⊢ p i`.

import type { Display } from "./protocol";

/** One face: the interval variables it fixes and the term it requires. */
export type Face = {
  atoms: { variable: string; end: 0 | 1 }[];
  term: string;
  /** The entry's index in the goal's `boundary`. */
  index: number;
};

const atomPattern = /^\(?\s*([^\s=()]+)\s*=\s*(i0|i1|0|1)\s*\)?$/u;

/** The face an entry prints, or `undefined` when it is not of that form. */
export const parseFace = (text: string, index: number): Face | undefined => {
  const turnstile = text.indexOf("⊢");
  if (turnstile < 0) return undefined;
  const condition = text.slice(0, turnstile).trim();
  const term = text.slice(turnstile + 1).trim();
  if (condition === "" || term === "") return undefined;
  const atoms: Face["atoms"] = [];
  for (const part of condition.split(/\s*(?:∧|,)\s*/u)) {
    const match = atomPattern.exec(part.trim());
    if (!match) return undefined;
    atoms.push({ variable: match[1], end: match[2].endsWith("1") ? 1 : 0 });
  }
  return { atoms, term, index };
};

/** A boundary the infoview can draw: up to two interval variables. */
export type Shape =
  | { dimension: 1; variables: [string]; faces: Face[] }
  | { dimension: 2; variables: [string, string]; faces: Face[] };

/** The shape of a boundary, or `undefined` when an entry is unreadable or
    there are more than two variables. The variables keep their first order. */
export const shape = (boundary: readonly Display[] | undefined): Shape | undefined => {
  if (!boundary || boundary.length === 0) return undefined;
  const faces: Face[] = [];
  const variables: string[] = [];
  for (const [index, entry] of boundary.entries()) {
    const face = parseFace(entry.text, index);
    if (!face) return undefined;
    for (const atom of face.atoms)
      if (!variables.includes(atom.variable)) variables.push(atom.variable);
    faces.push(face);
  }
  if (variables.length === 1) return { dimension: 1, variables: [variables[0]], faces };
  if (variables.length === 2)
    return { dimension: 2, variables: [variables[0], variables[1]], faces };
  return undefined;
};

/** Where a face sits on the unit segment or square: its end points in
    coordinates from 0 to 1, x for the first variable, y for the second. A
    face fixing one variable of a square is an edge, fixing two a corner. */
export const placement = (
  dimensions: Shape,
  face: Face,
): { from: [number, number]; to: [number, number] } | undefined => {
  const fixed = new Map<string, 0 | 1>();
  for (const atom of face.atoms) {
    const previous = fixed.get(atom.variable);
    if (previous !== undefined && previous !== atom.end) return undefined;
    fixed.set(atom.variable, atom.end);
  }
  const [x, y] = dimensions.variables;
  const fx = fixed.get(x);
  const fy = y === undefined ? 0 : fixed.get(y);
  if (dimensions.dimension === 1) {
    return fx === undefined ? undefined : { from: [fx, 0], to: [fx, 0] };
  }
  if (fx !== undefined && fy !== undefined) return { from: [fx, fy], to: [fx, fy] };
  if (fx !== undefined) return { from: [fx, 0], to: [fx, 1] };
  if (fy !== undefined) return { from: [0, fy], to: [1, fy] };
  return undefined;
};
