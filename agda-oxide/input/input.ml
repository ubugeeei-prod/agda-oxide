let leader = "\\"

(* Agda's input method inherits Emacs' TeX input method after its own
   translations. That table is not part of Agda's sources: this owned subset
   keeps the TeX names Agda users type most, with the spellings of Emacs'
   [latin-ltx.el]. Agda drops TeX's [geq], [leq], [bullet], [qed] and [par],
   and so does this list. *)
let tex =
  let greek =
    [
      ("alpha", "α"); ("beta", "β"); ("gamma", "γ"); ("delta", "δ");
      ("epsilon", "ϵ"); ("varepsilon", "ε"); ("zeta", "ζ"); ("eta", "η");
      ("theta", "θ"); ("vartheta", "ϑ"); ("iota", "ι"); ("kappa", "κ");
      ("lambda", "λ"); ("mu", "μ"); ("nu", "ν"); ("xi", "ξ"); ("pi", "π");
      ("varpi", "ϖ"); ("rho", "ρ"); ("varrho", "ϱ"); ("sigma", "σ");
      ("varsigma", "ς"); ("tau", "τ"); ("upsilon", "υ"); ("phi", "ϕ");
      ("varphi", "φ"); ("chi", "χ"); ("psi", "ψ"); ("omega", "ω");
      ("Gamma", "Γ"); ("Delta", "Δ"); ("Theta", "Θ"); ("Lambda", "Λ");
      ("Xi", "Ξ"); ("Pi", "Π"); ("Sigma", "Σ"); ("Upsilon", "Υ");
      ("Phi", "Φ"); ("Psi", "Ψ"); ("Omega", "Ω");
    ]
  in
  let symbols =
    [
      ("neg", "¬"); ("lnot", "¬"); ("forall", "∀"); ("exists", "∃");
      ("nexists", "∄"); ("in", "∈"); ("notin", "∉"); ("ni", "∋");
      ("emptyset", "∅"); ("infty", "∞"); ("times", "×"); ("div", "÷");
      ("cdot", "⋅"); ("circ", "∘"); ("star", "⋆"); ("ldots", "…");
      ("cdots", "⋯"); ("pm", "±"); ("mp", "∓"); ("oplus", "⊕");
      ("otimes", "⊗"); ("ominus", "⊖"); ("uplus", "⊎"); ("sqcup", "⊔");
      ("sqcap", "⊓"); ("cup", "∪"); ("cap", "∩"); ("wedge", "∧");
      ("land", "∧"); ("vee", "∨"); ("lor", "∨"); ("top", "⊤"); ("bot", "⊥");
      ("vdash", "⊢"); ("dashv", "⊣"); ("models", "⊨"); ("equiv", "≡");
      ("ne", "≠"); ("neq", "≠"); ("approx", "≈"); ("simeq", "≃");
      ("cong", "≅"); ("sim", "∼"); ("le", "≤"); ("ge", "≥");
      ("subset", "⊂"); ("supset", "⊃"); ("subseteq", "⊆");
      ("supseteq", "⊇"); ("sqsubseteq", "⊑"); ("sqsupseteq", "⊒");
      ("to", "→"); ("gets", "←"); ("rightarrow", "→"); ("leftarrow", "←");
      ("Rightarrow", "⇒"); ("Leftarrow", "⇐"); ("leftrightarrow", "↔");
      ("Leftrightarrow", "⇔"); ("iff", "⇔"); ("mapsto", "↦");
      ("longrightarrow", "⟶"); ("hookrightarrow", "↪"); ("uparrow", "↑");
      ("downarrow", "↓"); ("langle", "⟨"); ("rangle", "⟩");
      ("lceil", "⌈"); ("rceil", "⌉"); ("lfloor", "⌊"); ("rfloor", "⌋");
      ("ell", "ℓ"); ("prime", "′"); ("partial", "∂"); ("nabla", "∇");
      ("sum", "∑"); ("prod", "∏"); ("coprod", "∐"); ("int", "∫");
      ("bigcup", "⋃"); ("bigcap", "⋂"); ("bigvee", "⋁"); ("bigwedge", "⋀");
      ("bigoplus", "⨁"); ("bigotimes", "⨂"); ("triangle", "△");
      ("Box", "□"); ("Diamond", "◇"); ("diamond", "⋄"); ("checkmark", "✓");
      ("dagger", "†"); ("S", "§"); ("aleph", "ℵ"); ("hbar", "ℏ");
    ]
  in
  let digits = [ "0"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "9" ] in
  let scripts prefix glyphs =
    List.map2 (fun digit glyph -> (prefix ^ digit, glyph)) digits glyphs
  in
  greek @ symbols
  @ scripts "_" [ "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" ]
  @ scripts "^" [ "⁰"; "¹"; "²"; "³"; "⁴"; "⁵"; "⁶"; "⁷"; "⁸"; "⁹" ]
  @ [ ("_+", "₊"); ("_-", "₋"); ("^+", "⁺"); ("^-", "⁻"); ("^=", "⁼") ]
[@@ocamlformat "disable"]

(* Decode the generated records: U+001E ends a record, and U+001F separates
   the key from each candidate. The TeX names follow, appending their
   candidates to a key Agda already has, as Agda's inheritance does. Only
   the editor protocol reads the table, so a check does not decode it at
   startup. *)
let table =
  lazy
    (let generated =
       String.split_on_char '\x1e' Input_table.records
       |> List.filter_map (fun record ->
              match String.split_on_char '\x1f' record with
              | key :: (_ :: _ as candidates) -> Some (key, candidates)
              | _ -> None)
     in
     let positions = Hashtbl.create 2048 in
     let entries = ref [] in
     let add (key, candidates) =
       match Hashtbl.find_opt positions key with
       | Some cell ->
           let known = !cell in
           cell :=
             known
             @ List.filter (fun text -> not (List.mem text known)) candidates
       | None ->
           let cell = ref candidates in
           Hashtbl.add positions key cell;
           entries := (key, cell) :: !entries
     in
     List.iter add generated;
     List.iter (fun (key, glyph) -> add (key, [ glyph ])) tex;
     List.rev_map (fun (key, cell) -> (key, !cell)) !entries |> Array.of_list)

let count () = Array.length (Lazy.force table)

(* Keys in byte order, each with its position in [table]. *)
let sorted =
  lazy
    (let table = Lazy.force table in
     let order = Array.mapi (fun index (key, _) -> (key, index)) table in
     Array.sort (fun (left, _) (right, _) -> String.compare left right) order;
     order)

let candidates key =
  let table, sorted = (Lazy.force table, Lazy.force sorted) in
  let rec search low high =
    if low >= high then []
    else
      let middle = low + ((high - low) / 2) in
      let found, index = sorted.(middle) in
      match String.compare key found with
      | 0 -> snd table.(index)
      | order when order < 0 -> search low middle
      | _ -> search (middle + 1) high
  in
  search 0 (Array.length sorted)

let first key =
  match candidates key with [] -> None | first :: _ -> Some first

let entries () = Array.to_list (Lazy.force table)

let json () =
  let entries = entries () in
  Json.object_
    [
      ("leader", Json.string leader);
      ( "abbreviations",
        Json.object_
          (List.map
             (fun (key, candidates) -> (key, Json.string (List.hd candidates)))
             entries) );
      ( "candidates",
        Json.object_
          (List.map
             (fun (key, candidates) ->
               (key, Json.array (List.map Json.string candidates)))
             entries) );
    ]
