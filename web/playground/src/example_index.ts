// The examples menu's labels, read from the Markdown index examples/index.md
// by ag2o-docs_site's catalogue reader and written to
// generated/example_labels.ts. Each second-level heading names a field,
// each third-level heading a topic, and each item links to a module and
// describes it. The blank module, which belongs to no field, is listed
// under a heading of its own.

import { readCatalogue, type CatalogueEntry } from "@ag2o/docs/markdown_pages";
import type { Label } from "./example_labels";

export type Labels = {
  fieldNames: Record<string, string>;
  exampleLabels: Record<string, Label>;
};

const fieldModule = /^\d\d_([a-z0-9]+(?:_[a-z0-9]+)*)\/([a-z][a-z0-9]*(?:_[a-z0-9]+)*)\.agda$/;
const fieldlessModule = /^([a-z][a-z0-9]*(?:_[a-z0-9]+)*)\.agda$/;

/** The labels of the catalogue's entries. An item that is not a link to a
    module with a description, a field named twice, a section that mixes
    fields, or a module listed twice is rejected. */
export function labelsOf(entries: readonly CatalogueEntry[]): Labels {
  const fieldNames: Record<string, string> = {};
  const exampleLabels: Record<string, Label> = {};
  const sections = new Map<string, string>();
  for (const { section, topic, destination, title, description } of entries) {
    if (!destination || !title || !description) {
      throw new Error(`An item under ${section || "the title"} is not [title](module.agda): text`);
    }
    const inField = fieldModule.exec(destination);
    const fieldless = fieldlessModule.exec(destination);
    const id = inField?.[2] ?? fieldless?.[1];
    if (!id) throw new Error(`${destination} is not NN_field/<module>.agda or <module>.agda`);
    if (id in exampleLabels) throw new Error(`Example module ${id} is listed twice`);
    if (inField) {
      const field = inField[1];
      const known = sections.get(section);
      if (known !== undefined && known !== field) {
        throw new Error(`The section ${section} lists modules of ${known} and ${field}`);
      }
      if (known === undefined && field in fieldNames) {
        throw new Error(`The field ${field} is listed under two sections`);
      }
      sections.set(section, field);
      fieldNames[field] = section;
    }
    exampleLabels[id] = topic ? { topic, title, description } : { title, description };
  }
  return { fieldNames, exampleLabels };
}

/** The labels of the Markdown index. */
export async function readLabels(markdown: string) {
  return labelsOf(await readCatalogue(markdown));
}

/** The source of generated/example_labels.ts. */
export function labelsModule({ fieldNames, exampleLabels }: Labels) {
  return `// Generated from examples/index.md by src/example_index.ts. Do not edit.

import type { Label } from "../example_labels";

export const fieldNames: Readonly<Record<string, string>> = ${JSON.stringify(fieldNames, null, 2)};

export const exampleLabels: Readonly<Record<string, Label>> = ${JSON.stringify(exampleLabels, null, 2)};
`;
}
