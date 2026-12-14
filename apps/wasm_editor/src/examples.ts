// The curated modules of the examples menu, with their sources. The catalog
// lists them; the sources are the Agda files under `examples/`.

import { catalog, type ExampleEntry } from "./example_catalog";

export type Example = ExampleEntry & { source: string };

/** Every example module, keyed by its path relative to this file. */
export const sources = import.meta.glob<string>("../examples/*/Example.agda", {
  query: "?raw",
  import: "default",
  eager: true,
});

export function sourcePath(id: string) {
  return `../examples/${id}/Example.agda`;
}

export const examples: readonly Example[] = catalog.map((entry) => {
  const source = sources[sourcePath(entry.id)];
  if (source === undefined) throw new Error(`Missing example module ${sourcePath(entry.id)}`);
  return { ...entry, source };
});
