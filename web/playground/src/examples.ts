// The curated modules of the examples menu, with their sources. The files
// under `examples/` and their labels order and number them; see
// `example_catalog.ts`.

import { catalogOf, type ExampleEntry } from "./example_catalog";
import { exampleLabels, fieldNames, initialExample } from "./example_labels";

export type Example = ExampleEntry & { source: string };

const prefix = "../examples/";

/** Every example module, keyed by its path relative to `examples/`. */
export const sources: Readonly<Record<string, string>> = Object.fromEntries(
  Object.entries(
    import.meta.glob<string>("../examples/**/*.agda", {
      query: "?raw",
      import: "default",
      eager: true,
    }),
  ).map(([path, source]) => [path.slice(prefix.length), source]),
);

export const examples: readonly Example[] = catalogOf(Object.keys(sources), {
  exampleLabels,
  fieldNames,
}).map((entry) => ({ ...entry, source: sources[entry.path] }));

/** The module the page opens on. */
export const initial: Example = (() => {
  const found = examples.find(({ id }) => id === initialExample);
  if (!found) throw new Error(`Missing initial example ${initialExample}`);
  return found;
})();
