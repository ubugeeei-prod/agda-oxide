// The names the examples menu shows. examples/index.md lists them: each
// second-level heading names a field, each third-level heading a topic, and
// each item links to an example module `examples/NN_field/<id>.agda` with
// its title and description. The directories number the fields; within a
// field, examples appear in the order of the index, numbered from 01, and
// consecutive examples that share a topic share a subheading. The build
// reads the index with ag2o-docs_site and writes generated/example_labels.ts;
// see example_index.ts.

export type Label = { topic?: string; title: string; description: string };

/** The example the page opens on. It keeps one deliberate mistake. */
export const initialExample = "vectors";

export { exampleLabels, fieldNames } from "./generated/example_labels";
