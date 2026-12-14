// The examples menu, derived from the directory layout under `examples/`.
// An example lives in `NN_field/NN_topic/NN_id/Example.agda`; the numbers
// give the order and the labels shown in the menu, such as 2.3.3. The blank
// module lives in `blank/Example.agda` and closes the list without a number.
// `example_labels.ts` gives the names of the fields, topics, and examples.

import { exampleLabels, fieldNames, topicNames, type Label } from "./example_labels";

export type ExampleEntry = Label & {
  /** The directory name without its number. It stays stable when examples are renumbered. */
  id: string;
  /** The module's path relative to `examples/`. */
  path: string;
  /** Dotted position, such as "2.3.3", or the empty string for the blank module. */
  number: string;
  /** The field and the topic within it, each with its number. */
  group?: { number: string; name: string };
  section?: { number: string; name: string };
};

const numbered = /^(\d\d)_([a-z0-9]+(?:_[a-z0-9]+)*)$/;
export const blankPath = "blank/Example.agda";

function segment(name: string, path: string) {
  const match = numbered.exec(name);
  if (!match) throw new Error(`Example directory ${name} in ${path} is not NN_snake_case`);
  return { position: Number(match[1]), slug: match[2] };
}

function label<T>(table: Readonly<Record<string, T>>, key: string, path: string) {
  const found = table[key];
  if (found === undefined) throw new Error(`No label for ${key} in ${path}`);
  return found;
}

/**
 * Orders the example modules by their paths relative to `examples/` and
 * numbers them. A layout whose numbers do not count 01, 02, … within each
 * directory, or that names an unlabelled directory, is rejected.
 */
export function catalogOf(paths: readonly string[]): ExampleEntry[] {
  const entries: ExampleEntry[] = [];
  let hasBlank = false;
  // Sorted paths list each directory's children consecutively, so each new
  // child must take the position after the previous one.
  const lastChild = new Map<string, { key: string; position: number }>();
  function place(parent: string, key: string, position: number) {
    const last = lastChild.get(parent);
    if (last?.key === key) return;
    const expected = (last?.position ?? 0) + 1;
    if (position !== expected) {
      throw new Error(
        `Example directory ${key} should be numbered ${String(expected).padStart(2, "0")}`,
      );
    }
    lastChild.set(parent, { key, position });
  }
  for (const path of [...paths].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))) {
    if (path === blankPath) {
      hasBlank = true;
      continue;
    }
    const parts = path.split("/");
    if (parts.length !== 4 || parts[3] !== "Example.agda") {
      throw new Error(`Example module ${path} is not NN_field/NN_topic/NN_id/Example.agda`);
    }
    const [field, topic, example] = parts.slice(0, 3).map((name) => segment(name, path));
    const [fieldDir, topicDir, exampleDir] = [1, 2, 3].map((n) => parts.slice(0, n).join("/"));
    place("", fieldDir, field.position);
    place(fieldDir, topicDir, topic.position);
    place(topicDir, exampleDir, example.position);
    if (entries.some(({ id }) => id === example.slug)) {
      throw new Error(`Example id ${example.slug} is used twice`);
    }
    const fieldNumber = String(field.position);
    const topicNumber = `${fieldNumber}.${topic.position}`;
    entries.push({
      id: example.slug,
      path,
      number: `${topicNumber}.${example.position}`,
      group: { number: fieldNumber, name: label(fieldNames, field.slug, path) },
      section: { number: topicNumber, name: label(topicNames, topic.slug, path) },
      ...label(exampleLabels, example.slug, path),
    });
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
