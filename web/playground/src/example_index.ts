// The examples menu's labels, read from the Markdown index examples/index.md
// by ag2o-docs_site's catalogue reader. Each second-level heading names a field,
// each third-level heading a topic, and each item links to a module and
// describes it. The blank module, which belongs to no field, is listed
// under a heading of its own.

import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { readCatalogue, type CatalogueEntry } from "@ag2o/docs/markdown_pages";
import type { Plugin } from "vite-plus";
import type { Label } from "./example_labels";

export type Labels = {
  fieldNames: Readonly<Record<string, string>>;
  exampleLabels: Readonly<Record<string, Label>>;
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

/** The JavaScript exported by the catalogue's virtual module. */
function labelsModule({ fieldNames, exampleLabels }: Labels) {
  return `export const fieldNames = ${JSON.stringify(fieldNames)};
export const exampleLabels = ${JSON.stringify(exampleLabels)};
`;
}

const index = fileURLToPath(new URL("../examples/index.md", import.meta.url));
const labels = "virtual:agda-example-labels";
const labelsId = `\0${labels}`;

export function exampleLabelsPlugin(): Plugin {
  return {
    name: "agx-example-labels",
    resolveId(id) {
      if (id === labels) return labelsId;
    },
    async load(id) {
      if (id === labelsId) {
        this.addWatchFile(index);
        return labelsModule(await readLabels(readFileSync(index, "utf8")));
      }
    },
    handleHotUpdate({ file, server }) {
      if (file === index) {
        const module = server.moduleGraph.getModuleById(labelsId);
        return module ? [module] : [];
      }
    },
  };
}
