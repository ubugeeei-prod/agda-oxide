// The examples menu, derived from the files under `examples/`. An example is
// the module `NN_field/<id>.agda`, named `<id>` after its file. The field
// directories' two-digit numbers order the fields; within a field, examples
// follow the order of `exampleLabels` and are numbered from 01. The blank
// module, `blank.agda`, closes the list without a number.

import type { Labels } from "./example_index";
import type { Label } from "./example_labels";

export type ExampleEntry = Label & {
  /** The module and file name. It stays stable when examples are renumbered. */
  id: string;
  /** The module's path relative to `examples/`. */
  path: string;
  /** The two-digit position within the field, or the empty string for the blank module. */
  number: string;
  /** The field, with its two-digit number. */
  group?: { number: string; name: string };
};

export const blankPath = "blank.agda";

const fieldDirectory = /^(\d\d)_([a-z0-9]+(?:_[a-z0-9]+)*)$/;
const moduleFile = /^([a-z][a-z0-9]*(?:_[a-z0-9]+)*)\.agda$/;

function label<T>(table: Readonly<Record<string, T>>, key: string, path: string) {
  const found = table[key];
  if (found === undefined) throw new Error(`No label for ${key} in ${path}`);
  return found;
}

const twoDigits = (n: number) => String(n).padStart(2, "0");

/**
 * Orders and numbers the example modules from their paths relative to
 * `examples/`. A field directory out of sequence, a malformed or repeated
 * name, or an unlabelled field or module is rejected.
 */
export function catalogOf(paths: readonly string[], { exampleLabels, fieldNames }: Labels) {
  const order = Object.keys(exampleLabels);
  const fields = new Map<string, string[]>();
  let hasBlank = false;
  for (const path of paths) {
    if (path === blankPath) {
      hasBlank = true;
      continue;
    }
    const parts = path.split("/");
    const file = moduleFile.exec(parts[1] ?? "");
    if (parts.length !== 2 || !file) {
      throw new Error(`Example module ${path} is not NN_field/<snake_case>.agda`);
    }
    fields.set(parts[0], [...(fields.get(parts[0]) ?? []), file[1]]);
  }

  const entries: ExampleEntry[] = [];
  const seen = new Set<string>();
  const directories = [...fields.keys()].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  for (const [index, directory] of directories.entries()) {
    const field = fieldDirectory.exec(directory);
    if (!field) throw new Error(`Example field ${directory} is not NN_snake_case`);
    if (Number(field[1]) !== index + 1) {
      throw new Error(`Example field ${directory} should be numbered ${twoDigits(index + 1)}`);
    }
    const group = { number: field[1], name: label(fieldNames, field[2], directory) };
    const ids = fields.get(directory) ?? [];
    for (const id of ids) {
      if (seen.has(id)) throw new Error(`Example module ${id} is used twice`);
      seen.add(id);
      label(exampleLabels, id, `${directory}/${id}.agda`);
    }
    ids.sort((a, b) => order.indexOf(a) - order.indexOf(b));
    for (const [position, id] of ids.entries()) {
      entries.push({
        id,
        path: `${directory}/${id}.agda`,
        number: twoDigits(position + 1),
        group,
        ...exampleLabels[id],
      });
    }
  }
  if (hasBlank) {
    entries.push({
      id: "blank",
      path: blankPath,
      number: "",
      ...label(exampleLabels, "blank", blankPath),
    });
  }
  return entries;
}
