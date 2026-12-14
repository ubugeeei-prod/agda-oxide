/**
 * The file a playground document is checked as. Agda requires a module to
 * live in the file named after it, so the document takes the name of its
 * top-level module: `module red_black_trees where` is checked as
 * `red_black_trees.agda`, and `module A.B where` as `A/B.agda`. A document
 * without a module header is checked as `playground.agda`.
 */
export function documentFile(text: string): string {
  const header = /^module\s+([^\s(){};@"]+)/m.exec(text);
  return header ? `${header[1].split(".").join("/")}.agda` : "playground.agda";
}
