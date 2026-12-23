let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should check a constructor universe after a mutual field alias is known"
    (fun () ->
      let source field =
        "mutual\n  data Outer : Set where\n    wrap : Inner → Outer\n  Inner = "
        ^ field ^ "\n"
      in
      accepts (source "ℕ" ^ "witness : Outer\nwitness = wrap zero\n");
      rejects (source "Set") "does not fit in the universe";
      rejects (source "_") "unsolved";
      rejects (source "ℕ" ^ "witness : Outer\nwitness = wrap true\n") "!=<")
