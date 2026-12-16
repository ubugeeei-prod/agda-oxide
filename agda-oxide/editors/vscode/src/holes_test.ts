import { describe, expect, it } from "vite-plus/test";
import { scanHoles } from "./holes";

describe("hole scan", () => {
  it("should find question marks that stand alone", () => {
    const holes = scanHoles("f : A → A\nf x = ?\ng = (?)");
    expect(holes.map((hole) => hole.range)).toEqual([
      { start: { line: 1, character: 6 }, end: { line: 1, character: 7 } },
      { start: { line: 2, character: 5 }, end: { line: 2, character: 6 } },
    ]);
  });

  it("should skip names containing question marks", () => {
    expect(scanHoles("a? ?b a?b _?_")).toEqual([]);
  });

  it("should find nested goal blocks with their contents", () => {
    const holes = scanHoles("x = {! suc {! n !} !} y");
    expect(holes).toEqual([
      {
        range: { start: { line: 0, character: 4 }, end: { line: 0, character: 21 } },
        contents: "suc {! n !}",
      },
    ]);
  });

  it("should leave out empty contents", () => {
    expect(scanHoles("{!  !}")[0]).toEqual({
      range: { start: { line: 0, character: 0 }, end: { line: 0, character: 6 } },
    });
  });

  it("should ignore comments, pragmas and strings", () => {
    const source = '-- ?\n{- ? {- ? -} ? -}\n{-# OPTIONS ? #-}\ns = "?"\nt = ?';
    expect(scanHoles(source).map((hole) => hole.range.start)).toEqual([{ line: 4, character: 4 }]);
  });

  it("should treat a dash run continued by a symbol as an operator", () => {
    expect(scanHoles("x -->? ?").map((hole) => hole.range.start)).toEqual([
      { line: 0, character: 7 },
    ]);
  });

  it("should count columns in UTF-16 code units", () => {
    expect(scanHoles("𝔹 → ?")[0].range.start).toEqual({ line: 0, character: 5 });
  });

  it("should close an unterminated block at the end of the text", () => {
    expect(scanHoles("x = {! a")[0].range.end).toEqual({ line: 0, character: 8 });
  });
});
