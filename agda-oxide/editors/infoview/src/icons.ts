// The view's icons: VS Code's Codicons (https://github.com/microsoft/vscode-codicons,
// CC BY 4.0, © Microsoft Corporation), drawn as inline SVG in the current
// text colour so they follow every theme. vite.config.ts bundles the path
// data of each imported icon and nothing else.

import { svg } from "./dom";
import arrowDown from "codicon:arrow-down";
import arrowRight from "codicon:arrow-right";
import arrowUp from "codicon:arrow-up";
import check from "codicon:check";
import chevronLeft from "codicon:chevron-left";
import chevronRight from "codicon:chevron-right";
import circleFilled from "codicon:circle-small-filled";
import close from "codicon:close";
import ellipsis from "codicon:ellipsis";
import error from "codicon:error";
import eye from "codicon:eye";
import eyeClosed from "codicon:eye-closed";
import goToFile from "codicon:go-to-file";
import history from "codicon:history";
import info from "codicon:info";
import lightbulb from "codicon:lightbulb";
import listTree from "codicon:list-tree";
import loading from "codicon:loading";
import pin from "codicon:pin";
import pinned from "codicon:pinned";
import question from "codicon:question";
import search from "codicon:search";
import target from "codicon:target";
import typeHierarchy from "codicon:type-hierarchy";
import warning from "codicon:warning";

const paths = {
  "arrow-down": arrowDown,
  "arrow-right": arrowRight,
  "arrow-up": arrowUp,
  check,
  "chevron-left": chevronLeft,
  "chevron-right": chevronRight,
  "circle-filled": circleFilled,
  close,
  ellipsis,
  error,
  eye,
  "eye-closed": eyeClosed,
  "go-to-file": goToFile,
  history,
  info,
  lightbulb,
  "list-tree": listTree,
  loading,
  pin,
  pinned,
  question,
  search,
  target,
  "type-hierarchy": typeHierarchy,
  warning,
} as const;

export type IconName = keyof typeof paths;

/** A 16-unit icon, hidden from assistive technology: the control or text
    beside it carries the meaning. */
export const icon = (name: IconName, className?: string): SVGSVGElement => {
  const element = svg("svg", {
    class: className ? `icon icon-${name} ${className}` : `icon icon-${name}`,
    viewBox: "0 0 16 16",
    "aria-hidden": "true",
    focusable: "false",
  });
  for (const [d, evenOdd] of paths[name] as readonly (readonly [string, number?])[])
    element.append(svg("path", evenOdd ? { d, "fill-rule": "evenodd" } : { d }));
  return element;
};
