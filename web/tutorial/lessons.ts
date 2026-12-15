// The lessons' prose, written in Markdown in lessons/<lesson>.md and built
// by the documentation's generator, ag2o-docs_site. index.html holds an
// empty `<section data-lesson="…">` for each lesson; the build fills it.

import { buildSite, readSources, type SiteFile } from "@ag2o/docs/markdown_pages";

/** The page with each lesson's section filled from `lessons`. */
export async function renderLessons(html: string, lessons: string) {
  return fillLessons(html, await buildSite(readSources(lessons)));
}

/** The page with each empty lesson section filled with the article of the
    built `<lesson>.html`. The lesson's heading takes focus when the reader
    moves to it, so it is focusable and, like the others, has no anchor. */
export function fillLessons(html: string, built: readonly SiteFile[]) {
  return html.replace(
    /(<section data-lesson="([\w-]+)"(?: hidden)?>)<\/section>/g,
    (_, open: string, lesson: string) => {
      const page = built.find(([path]) => path === `${lesson}.html`)?.[1];
      if (page === undefined) throw new Error(`The tutorial has no lessons/${lesson}.md`);
      const article = /<article>([\s\S]*)<\/article>/.exec(page)?.[1];
      if (article === undefined) throw new Error(`lessons/${lesson}.md built no article`);
      const body = article
        .replace(/<h2 id="[^"]*">/, `<h2 tabindex="-1">`)
        .replace(/<(h[3-6]) id="[^"]*">/g, "<$1>");
      return `${open}${body}</section>`;
    },
  );
}
