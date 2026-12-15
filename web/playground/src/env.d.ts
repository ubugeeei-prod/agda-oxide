interface ImportMetaEnv {
  /** The full commit hash of the build, or an empty string when unknown. */
  readonly AGX_COMMIT: string;
}

declare module "virtual:agda-example-labels" {
  export const fieldNames: Readonly<Record<string, string>>;
  export const exampleLabels: Readonly<Record<string, import("./example_labels").Label>>;
}
