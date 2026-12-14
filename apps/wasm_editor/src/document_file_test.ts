import { describe, expect, it } from "vite-plus/test";
import { documentFile } from "./document_file";

describe("Playground document file", () => {
  it("should name the document after its top-level module", () => {
    expect(documentFile("module red_black_trees where\n")).toBe("red_black_trees.agda");
    expect(documentFile("{-# OPTIONS --cubical #-}\nmodule cubical where\n")).toBe("cubical.agda");
    expect(documentFile("module Sets (A : Set) where\n")).toBe("Sets.agda");
  });

  it("should place a qualified module in its directory", () => {
    expect(documentFile("module Data.Tree where\n")).toBe("Data/Tree.agda");
  });

  it("should ignore indented modules and fall back without a header", () => {
    expect(documentFile("x = 1\n  module Inner where\n")).toBe("playground.agda");
    expect(documentFile("")).toBe("playground.agda");
  });
});
