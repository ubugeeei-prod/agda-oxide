{-# OPTIONS --safe --without-K #-}

-- The HTML5 named character references, after the WHATWG list
-- (https://html.spec.whatwg.org/entities.json), in the semicolon-terminated
-- forms that CommonMark recognizes, grouped by their first letter. Copied
-- from ox-content's `crates/ox_content_parser/src/parser/inline/entities.txt`.
module markdown.entities_upper where

open import prelude.list using ([]; _∷_)
open import prelude.logic using (_,_)
open import markdown.entity_group using (Groups)

uppercase : Groups → Groups
uppercase rest =
  ('A' ,
    ("AElig" , "Æ") ∷
    ("AMP" , "&") ∷
    ("Aacute" , "Á") ∷
    ("Abreve" , "Ă") ∷
    ("Acirc" , "Â") ∷
    ("Acy" , "А") ∷
    ("Afr" , "𝔄") ∷
    ("Agrave" , "À") ∷
    ("Alpha" , "Α") ∷
    ("Amacr" , "Ā") ∷
    ("And" , "⩓") ∷
    ("Aogon" , "Ą") ∷
    ("Aopf" , "𝔸") ∷
    ("ApplyFunction" , "⁡") ∷
    ("Aring" , "Å") ∷
    ("Ascr" , "𝒜") ∷
    ("Assign" , "≔") ∷
    ("Atilde" , "Ã") ∷
    ("Auml" , "Ä") ∷ []) ∷
  ('B' ,
    ("Backslash" , "∖") ∷
    ("Barv" , "⫧") ∷
    ("Barwed" , "⌆") ∷
    ("Bcy" , "Б") ∷
    ("Because" , "∵") ∷
    ("Bernoullis" , "ℬ") ∷
    ("Beta" , "Β") ∷
    ("Bfr" , "𝔅") ∷
    ("Bopf" , "𝔹") ∷
    ("Breve" , "˘") ∷
    ("Bscr" , "ℬ") ∷
    ("Bumpeq" , "≎") ∷ []) ∷
  ('C' ,
    ("CHcy" , "Ч") ∷
    ("COPY" , "©") ∷
    ("Cacute" , "Ć") ∷
    ("Cap" , "⋒") ∷
    ("CapitalDifferentialD" , "ⅅ") ∷
    ("Cayleys" , "ℭ") ∷
    ("Ccaron" , "Č") ∷
    ("Ccedil" , "Ç") ∷
    ("Ccirc" , "Ĉ") ∷
    ("Cconint" , "∰") ∷
    ("Cdot" , "Ċ") ∷
    ("Cedilla" , "¸") ∷
    ("CenterDot" , "·") ∷
    ("Cfr" , "ℭ") ∷
    ("Chi" , "Χ") ∷
    ("CircleDot" , "⊙") ∷
    ("CircleMinus" , "⊖") ∷
    ("CirclePlus" , "⊕") ∷
    ("CircleTimes" , "⊗") ∷
    ("ClockwiseContourIntegral" , "∲") ∷
    ("CloseCurlyDoubleQuote" , "”") ∷
    ("CloseCurlyQuote" , "’") ∷
    ("Colon" , "∷") ∷
    ("Colone" , "⩴") ∷
    ("Congruent" , "≡") ∷
    ("Conint" , "∯") ∷
    ("ContourIntegral" , "∮") ∷
    ("Copf" , "ℂ") ∷
    ("Coproduct" , "∐") ∷
    ("CounterClockwiseContourIntegral" , "∳") ∷
    ("Cross" , "⨯") ∷
    ("Cscr" , "𝒞") ∷
    ("Cup" , "⋓") ∷
    ("CupCap" , "≍") ∷ []) ∷
  ('D' ,
    ("DD" , "ⅅ") ∷
    ("DDotrahd" , "⤑") ∷
    ("DJcy" , "Ђ") ∷
    ("DScy" , "Ѕ") ∷
    ("DZcy" , "Џ") ∷
    ("Dagger" , "‡") ∷
    ("Darr" , "↡") ∷
    ("Dashv" , "⫤") ∷
    ("Dcaron" , "Ď") ∷
    ("Dcy" , "Д") ∷
    ("Del" , "∇") ∷
    ("Delta" , "Δ") ∷
    ("Dfr" , "𝔇") ∷
    ("DiacriticalAcute" , "´") ∷
    ("DiacriticalDot" , "˙") ∷
    ("DiacriticalDoubleAcute" , "˝") ∷
    ("DiacriticalGrave" , "`") ∷
    ("DiacriticalTilde" , "˜") ∷
    ("Diamond" , "⋄") ∷
    ("DifferentialD" , "ⅆ") ∷
    ("Dopf" , "𝔻") ∷
    ("Dot" , "¨") ∷
    ("DotDot" , "⃜") ∷
    ("DotEqual" , "≐") ∷
    ("DoubleContourIntegral" , "∯") ∷
    ("DoubleDot" , "¨") ∷
    ("DoubleDownArrow" , "⇓") ∷
    ("DoubleLeftArrow" , "⇐") ∷
    ("DoubleLeftRightArrow" , "⇔") ∷
    ("DoubleLeftTee" , "⫤") ∷
    ("DoubleLongLeftArrow" , "⟸") ∷
    ("DoubleLongLeftRightArrow" , "⟺") ∷
    ("DoubleLongRightArrow" , "⟹") ∷
    ("DoubleRightArrow" , "⇒") ∷
    ("DoubleRightTee" , "⊨") ∷
    ("DoubleUpArrow" , "⇑") ∷
    ("DoubleUpDownArrow" , "⇕") ∷
    ("DoubleVerticalBar" , "∥") ∷
    ("DownArrow" , "↓") ∷
    ("DownArrowBar" , "⤓") ∷
    ("DownArrowUpArrow" , "⇵") ∷
    ("DownBreve" , "̑") ∷
    ("DownLeftRightVector" , "⥐") ∷
    ("DownLeftTeeVector" , "⥞") ∷
    ("DownLeftVector" , "↽") ∷
    ("DownLeftVectorBar" , "⥖") ∷
    ("DownRightTeeVector" , "⥟") ∷
    ("DownRightVector" , "⇁") ∷
    ("DownRightVectorBar" , "⥗") ∷
    ("DownTee" , "⊤") ∷
    ("DownTeeArrow" , "↧") ∷
    ("Downarrow" , "⇓") ∷
    ("Dscr" , "𝒟") ∷
    ("Dstrok" , "Đ") ∷ []) ∷
  ('E' ,
    ("ENG" , "Ŋ") ∷
    ("ETH" , "Ð") ∷
    ("Eacute" , "É") ∷
    ("Ecaron" , "Ě") ∷
    ("Ecirc" , "Ê") ∷
    ("Ecy" , "Э") ∷
    ("Edot" , "Ė") ∷
    ("Efr" , "𝔈") ∷
    ("Egrave" , "È") ∷
    ("Element" , "∈") ∷
    ("Emacr" , "Ē") ∷
    ("EmptySmallSquare" , "◻") ∷
    ("EmptyVerySmallSquare" , "▫") ∷
    ("Eogon" , "Ę") ∷
    ("Eopf" , "𝔼") ∷
    ("Epsilon" , "Ε") ∷
    ("Equal" , "⩵") ∷
    ("EqualTilde" , "≂") ∷
    ("Equilibrium" , "⇌") ∷
    ("Escr" , "ℰ") ∷
    ("Esim" , "⩳") ∷
    ("Eta" , "Η") ∷
    ("Euml" , "Ë") ∷
    ("Exists" , "∃") ∷
    ("ExponentialE" , "ⅇ") ∷ []) ∷
  ('F' ,
    ("Fcy" , "Ф") ∷
    ("Ffr" , "𝔉") ∷
    ("FilledSmallSquare" , "◼") ∷
    ("FilledVerySmallSquare" , "▪") ∷
    ("Fopf" , "𝔽") ∷
    ("ForAll" , "∀") ∷
    ("Fouriertrf" , "ℱ") ∷
    ("Fscr" , "ℱ") ∷ []) ∷
  ('G' ,
    ("GJcy" , "Ѓ") ∷
    ("GT" , ">") ∷
    ("Gamma" , "Γ") ∷
    ("Gammad" , "Ϝ") ∷
    ("Gbreve" , "Ğ") ∷
    ("Gcedil" , "Ģ") ∷
    ("Gcirc" , "Ĝ") ∷
    ("Gcy" , "Г") ∷
    ("Gdot" , "Ġ") ∷
    ("Gfr" , "𝔊") ∷
    ("Gg" , "⋙") ∷
    ("Gopf" , "𝔾") ∷
    ("GreaterEqual" , "≥") ∷
    ("GreaterEqualLess" , "⋛") ∷
    ("GreaterFullEqual" , "≧") ∷
    ("GreaterGreater" , "⪢") ∷
    ("GreaterLess" , "≷") ∷
    ("GreaterSlantEqual" , "⩾") ∷
    ("GreaterTilde" , "≳") ∷
    ("Gscr" , "𝒢") ∷
    ("Gt" , "≫") ∷ []) ∷
  ('H' ,
    ("HARDcy" , "Ъ") ∷
    ("Hacek" , "ˇ") ∷
    ("Hat" , "^") ∷
    ("Hcirc" , "Ĥ") ∷
    ("Hfr" , "ℌ") ∷
    ("HilbertSpace" , "ℋ") ∷
    ("Hopf" , "ℍ") ∷
    ("HorizontalLine" , "─") ∷
    ("Hscr" , "ℋ") ∷
    ("Hstrok" , "Ħ") ∷
    ("HumpDownHump" , "≎") ∷
    ("HumpEqual" , "≏") ∷ []) ∷
  ('I' ,
    ("IEcy" , "Е") ∷
    ("IJlig" , "Ĳ") ∷
    ("IOcy" , "Ё") ∷
    ("Iacute" , "Í") ∷
    ("Icirc" , "Î") ∷
    ("Icy" , "И") ∷
    ("Idot" , "İ") ∷
    ("Ifr" , "ℑ") ∷
    ("Igrave" , "Ì") ∷
    ("Im" , "ℑ") ∷
    ("Imacr" , "Ī") ∷
    ("ImaginaryI" , "ⅈ") ∷
    ("Implies" , "⇒") ∷
    ("Int" , "∬") ∷
    ("Integral" , "∫") ∷
    ("Intersection" , "⋂") ∷
    ("InvisibleComma" , "⁣") ∷
    ("InvisibleTimes" , "⁢") ∷
    ("Iogon" , "Į") ∷
    ("Iopf" , "𝕀") ∷
    ("Iota" , "Ι") ∷
    ("Iscr" , "ℐ") ∷
    ("Itilde" , "Ĩ") ∷
    ("Iukcy" , "І") ∷
    ("Iuml" , "Ï") ∷ []) ∷
  ('J' ,
    ("Jcirc" , "Ĵ") ∷
    ("Jcy" , "Й") ∷
    ("Jfr" , "𝔍") ∷
    ("Jopf" , "𝕁") ∷
    ("Jscr" , "𝒥") ∷
    ("Jsercy" , "Ј") ∷
    ("Jukcy" , "Є") ∷ []) ∷
  ('K' ,
    ("KHcy" , "Х") ∷
    ("KJcy" , "Ќ") ∷
    ("Kappa" , "Κ") ∷
    ("Kcedil" , "Ķ") ∷
    ("Kcy" , "К") ∷
    ("Kfr" , "𝔎") ∷
    ("Kopf" , "𝕂") ∷
    ("Kscr" , "𝒦") ∷ []) ∷
  ('L' ,
    ("LJcy" , "Љ") ∷
    ("LT" , "<") ∷
    ("Lacute" , "Ĺ") ∷
    ("Lambda" , "Λ") ∷
    ("Lang" , "⟪") ∷
    ("Laplacetrf" , "ℒ") ∷
    ("Larr" , "↞") ∷
    ("Lcaron" , "Ľ") ∷
    ("Lcedil" , "Ļ") ∷
    ("Lcy" , "Л") ∷
    ("LeftAngleBracket" , "⟨") ∷
    ("LeftArrow" , "←") ∷
    ("LeftArrowBar" , "⇤") ∷
    ("LeftArrowRightArrow" , "⇆") ∷
    ("LeftCeiling" , "⌈") ∷
    ("LeftDoubleBracket" , "⟦") ∷
    ("LeftDownTeeVector" , "⥡") ∷
    ("LeftDownVector" , "⇃") ∷
    ("LeftDownVectorBar" , "⥙") ∷
    ("LeftFloor" , "⌊") ∷
    ("LeftRightArrow" , "↔") ∷
    ("LeftRightVector" , "⥎") ∷
    ("LeftTee" , "⊣") ∷
    ("LeftTeeArrow" , "↤") ∷
    ("LeftTeeVector" , "⥚") ∷
    ("LeftTriangle" , "⊲") ∷
    ("LeftTriangleBar" , "⧏") ∷
    ("LeftTriangleEqual" , "⊴") ∷
    ("LeftUpDownVector" , "⥑") ∷
    ("LeftUpTeeVector" , "⥠") ∷
    ("LeftUpVector" , "↿") ∷
    ("LeftUpVectorBar" , "⥘") ∷
    ("LeftVector" , "↼") ∷
    ("LeftVectorBar" , "⥒") ∷
    ("Leftarrow" , "⇐") ∷
    ("Leftrightarrow" , "⇔") ∷
    ("LessEqualGreater" , "⋚") ∷
    ("LessFullEqual" , "≦") ∷
    ("LessGreater" , "≶") ∷
    ("LessLess" , "⪡") ∷
    ("LessSlantEqual" , "⩽") ∷
    ("LessTilde" , "≲") ∷
    ("Lfr" , "𝔏") ∷
    ("Ll" , "⋘") ∷
    ("Lleftarrow" , "⇚") ∷
    ("Lmidot" , "Ŀ") ∷
    ("LongLeftArrow" , "⟵") ∷
    ("LongLeftRightArrow" , "⟷") ∷
    ("LongRightArrow" , "⟶") ∷
    ("Longleftarrow" , "⟸") ∷
    ("Longleftrightarrow" , "⟺") ∷
    ("Longrightarrow" , "⟹") ∷
    ("Lopf" , "𝕃") ∷
    ("LowerLeftArrow" , "↙") ∷
    ("LowerRightArrow" , "↘") ∷
    ("Lscr" , "ℒ") ∷
    ("Lsh" , "↰") ∷
    ("Lstrok" , "Ł") ∷
    ("Lt" , "≪") ∷ []) ∷
  ('M' ,
    ("Map" , "⤅") ∷
    ("Mcy" , "М") ∷
    ("MediumSpace" , " ") ∷
    ("Mellintrf" , "ℳ") ∷
    ("Mfr" , "𝔐") ∷
    ("MinusPlus" , "∓") ∷
    ("Mopf" , "𝕄") ∷
    ("Mscr" , "ℳ") ∷
    ("Mu" , "Μ") ∷ []) ∷
  ('N' ,
    ("NJcy" , "Њ") ∷
    ("Nacute" , "Ń") ∷
    ("Ncaron" , "Ň") ∷
    ("Ncedil" , "Ņ") ∷
    ("Ncy" , "Н") ∷
    ("NegativeMediumSpace" , "​") ∷
    ("NegativeThickSpace" , "​") ∷
    ("NegativeThinSpace" , "​") ∷
    ("NegativeVeryThinSpace" , "​") ∷
    ("NestedGreaterGreater" , "≫") ∷
    ("NestedLessLess" , "≪") ∷
    ("NewLine" , "\n") ∷
    ("Nfr" , "𝔑") ∷
    ("NoBreak" , "⁠") ∷
    ("NonBreakingSpace" , " ") ∷
    ("Nopf" , "ℕ") ∷
    ("Not" , "⫬") ∷
    ("NotCongruent" , "≢") ∷
    ("NotCupCap" , "≭") ∷
    ("NotDoubleVerticalBar" , "∦") ∷
    ("NotElement" , "∉") ∷
    ("NotEqual" , "≠") ∷
    ("NotEqualTilde" , "≂̸") ∷
    ("NotExists" , "∄") ∷
    ("NotGreater" , "≯") ∷
    ("NotGreaterEqual" , "≱") ∷
    ("NotGreaterFullEqual" , "≧̸") ∷
    ("NotGreaterGreater" , "≫̸") ∷
    ("NotGreaterLess" , "≹") ∷
    ("NotGreaterSlantEqual" , "⩾̸") ∷
    ("NotGreaterTilde" , "≵") ∷
    ("NotHumpDownHump" , "≎̸") ∷
    ("NotHumpEqual" , "≏̸") ∷
    ("NotLeftTriangle" , "⋪") ∷
    ("NotLeftTriangleBar" , "⧏̸") ∷
    ("NotLeftTriangleEqual" , "⋬") ∷
    ("NotLess" , "≮") ∷
    ("NotLessEqual" , "≰") ∷
    ("NotLessGreater" , "≸") ∷
    ("NotLessLess" , "≪̸") ∷
    ("NotLessSlantEqual" , "⩽̸") ∷
    ("NotLessTilde" , "≴") ∷
    ("NotNestedGreaterGreater" , "⪢̸") ∷
    ("NotNestedLessLess" , "⪡̸") ∷
    ("NotPrecedes" , "⊀") ∷
    ("NotPrecedesEqual" , "⪯̸") ∷
    ("NotPrecedesSlantEqual" , "⋠") ∷
    ("NotReverseElement" , "∌") ∷
    ("NotRightTriangle" , "⋫") ∷
    ("NotRightTriangleBar" , "⧐̸") ∷
    ("NotRightTriangleEqual" , "⋭") ∷
    ("NotSquareSubset" , "⊏̸") ∷
    ("NotSquareSubsetEqual" , "⋢") ∷
    ("NotSquareSuperset" , "⊐̸") ∷
    ("NotSquareSupersetEqual" , "⋣") ∷
    ("NotSubset" , "⊂⃒") ∷
    ("NotSubsetEqual" , "⊈") ∷
    ("NotSucceeds" , "⊁") ∷
    ("NotSucceedsEqual" , "⪰̸") ∷
    ("NotSucceedsSlantEqual" , "⋡") ∷
    ("NotSucceedsTilde" , "≿̸") ∷
    ("NotSuperset" , "⊃⃒") ∷
    ("NotSupersetEqual" , "⊉") ∷
    ("NotTilde" , "≁") ∷
    ("NotTildeEqual" , "≄") ∷
    ("NotTildeFullEqual" , "≇") ∷
    ("NotTildeTilde" , "≉") ∷
    ("NotVerticalBar" , "∤") ∷
    ("Nscr" , "𝒩") ∷
    ("Ntilde" , "Ñ") ∷
    ("Nu" , "Ν") ∷ []) ∷
  ('O' ,
    ("OElig" , "Œ") ∷
    ("Oacute" , "Ó") ∷
    ("Ocirc" , "Ô") ∷
    ("Ocy" , "О") ∷
    ("Odblac" , "Ő") ∷
    ("Ofr" , "𝔒") ∷
    ("Ograve" , "Ò") ∷
    ("Omacr" , "Ō") ∷
    ("Omega" , "Ω") ∷
    ("Omicron" , "Ο") ∷
    ("Oopf" , "𝕆") ∷
    ("OpenCurlyDoubleQuote" , "“") ∷
    ("OpenCurlyQuote" , "‘") ∷
    ("Or" , "⩔") ∷
    ("Oscr" , "𝒪") ∷
    ("Oslash" , "Ø") ∷
    ("Otilde" , "Õ") ∷
    ("Otimes" , "⨷") ∷
    ("Ouml" , "Ö") ∷
    ("OverBar" , "‾") ∷
    ("OverBrace" , "⏞") ∷
    ("OverBracket" , "⎴") ∷
    ("OverParenthesis" , "⏜") ∷ []) ∷
  ('P' ,
    ("PartialD" , "∂") ∷
    ("Pcy" , "П") ∷
    ("Pfr" , "𝔓") ∷
    ("Phi" , "Φ") ∷
    ("Pi" , "Π") ∷
    ("PlusMinus" , "±") ∷
    ("Poincareplane" , "ℌ") ∷
    ("Popf" , "ℙ") ∷
    ("Pr" , "⪻") ∷
    ("Precedes" , "≺") ∷
    ("PrecedesEqual" , "⪯") ∷
    ("PrecedesSlantEqual" , "≼") ∷
    ("PrecedesTilde" , "≾") ∷
    ("Prime" , "″") ∷
    ("Product" , "∏") ∷
    ("Proportion" , "∷") ∷
    ("Proportional" , "∝") ∷
    ("Pscr" , "𝒫") ∷
    ("Psi" , "Ψ") ∷ []) ∷
  ('Q' ,
    ("QUOT" , "\"") ∷
    ("Qfr" , "𝔔") ∷
    ("Qopf" , "ℚ") ∷
    ("Qscr" , "𝒬") ∷ []) ∷
  ('R' ,
    ("RBarr" , "⤐") ∷
    ("REG" , "®") ∷
    ("Racute" , "Ŕ") ∷
    ("Rang" , "⟫") ∷
    ("Rarr" , "↠") ∷
    ("Rarrtl" , "⤖") ∷
    ("Rcaron" , "Ř") ∷
    ("Rcedil" , "Ŗ") ∷
    ("Rcy" , "Р") ∷
    ("Re" , "ℜ") ∷
    ("ReverseElement" , "∋") ∷
    ("ReverseEquilibrium" , "⇋") ∷
    ("ReverseUpEquilibrium" , "⥯") ∷
    ("Rfr" , "ℜ") ∷
    ("Rho" , "Ρ") ∷
    ("RightAngleBracket" , "⟩") ∷
    ("RightArrow" , "→") ∷
    ("RightArrowBar" , "⇥") ∷
    ("RightArrowLeftArrow" , "⇄") ∷
    ("RightCeiling" , "⌉") ∷
    ("RightDoubleBracket" , "⟧") ∷
    ("RightDownTeeVector" , "⥝") ∷
    ("RightDownVector" , "⇂") ∷
    ("RightDownVectorBar" , "⥕") ∷
    ("RightFloor" , "⌋") ∷
    ("RightTee" , "⊢") ∷
    ("RightTeeArrow" , "↦") ∷
    ("RightTeeVector" , "⥛") ∷
    ("RightTriangle" , "⊳") ∷
    ("RightTriangleBar" , "⧐") ∷
    ("RightTriangleEqual" , "⊵") ∷
    ("RightUpDownVector" , "⥏") ∷
    ("RightUpTeeVector" , "⥜") ∷
    ("RightUpVector" , "↾") ∷
    ("RightUpVectorBar" , "⥔") ∷
    ("RightVector" , "⇀") ∷
    ("RightVectorBar" , "⥓") ∷
    ("Rightarrow" , "⇒") ∷
    ("Ropf" , "ℝ") ∷
    ("RoundImplies" , "⥰") ∷
    ("Rrightarrow" , "⇛") ∷
    ("Rscr" , "ℛ") ∷
    ("Rsh" , "↱") ∷
    ("RuleDelayed" , "⧴") ∷ []) ∷
  ('S' ,
    ("SHCHcy" , "Щ") ∷
    ("SHcy" , "Ш") ∷
    ("SOFTcy" , "Ь") ∷
    ("Sacute" , "Ś") ∷
    ("Sc" , "⪼") ∷
    ("Scaron" , "Š") ∷
    ("Scedil" , "Ş") ∷
    ("Scirc" , "Ŝ") ∷
    ("Scy" , "С") ∷
    ("Sfr" , "𝔖") ∷
    ("ShortDownArrow" , "↓") ∷
    ("ShortLeftArrow" , "←") ∷
    ("ShortRightArrow" , "→") ∷
    ("ShortUpArrow" , "↑") ∷
    ("Sigma" , "Σ") ∷
    ("SmallCircle" , "∘") ∷
    ("Sopf" , "𝕊") ∷
    ("Sqrt" , "√") ∷
    ("Square" , "□") ∷
    ("SquareIntersection" , "⊓") ∷
    ("SquareSubset" , "⊏") ∷
    ("SquareSubsetEqual" , "⊑") ∷
    ("SquareSuperset" , "⊐") ∷
    ("SquareSupersetEqual" , "⊒") ∷
    ("SquareUnion" , "⊔") ∷
    ("Sscr" , "𝒮") ∷
    ("Star" , "⋆") ∷
    ("Sub" , "⋐") ∷
    ("Subset" , "⋐") ∷
    ("SubsetEqual" , "⊆") ∷
    ("Succeeds" , "≻") ∷
    ("SucceedsEqual" , "⪰") ∷
    ("SucceedsSlantEqual" , "≽") ∷
    ("SucceedsTilde" , "≿") ∷
    ("SuchThat" , "∋") ∷
    ("Sum" , "∑") ∷
    ("Sup" , "⋑") ∷
    ("Superset" , "⊃") ∷
    ("SupersetEqual" , "⊇") ∷
    ("Supset" , "⋑") ∷ []) ∷
  ('T' ,
    ("THORN" , "Þ") ∷
    ("TRADE" , "™") ∷
    ("TSHcy" , "Ћ") ∷
    ("TScy" , "Ц") ∷
    ("Tab" , "\t") ∷
    ("Tau" , "Τ") ∷
    ("Tcaron" , "Ť") ∷
    ("Tcedil" , "Ţ") ∷
    ("Tcy" , "Т") ∷
    ("Tfr" , "𝔗") ∷
    ("Therefore" , "∴") ∷
    ("Theta" , "Θ") ∷
    ("ThickSpace" , "  ") ∷
    ("ThinSpace" , " ") ∷
    ("Tilde" , "∼") ∷
    ("TildeEqual" , "≃") ∷
    ("TildeFullEqual" , "≅") ∷
    ("TildeTilde" , "≈") ∷
    ("Topf" , "𝕋") ∷
    ("TripleDot" , "⃛") ∷
    ("Tscr" , "𝒯") ∷
    ("Tstrok" , "Ŧ") ∷ []) ∷
  ('U' ,
    ("Uacute" , "Ú") ∷
    ("Uarr" , "↟") ∷
    ("Uarrocir" , "⥉") ∷
    ("Ubrcy" , "Ў") ∷
    ("Ubreve" , "Ŭ") ∷
    ("Ucirc" , "Û") ∷
    ("Ucy" , "У") ∷
    ("Udblac" , "Ű") ∷
    ("Ufr" , "𝔘") ∷
    ("Ugrave" , "Ù") ∷
    ("Umacr" , "Ū") ∷
    ("UnderBar" , "_") ∷
    ("UnderBrace" , "⏟") ∷
    ("UnderBracket" , "⎵") ∷
    ("UnderParenthesis" , "⏝") ∷
    ("Union" , "⋃") ∷
    ("UnionPlus" , "⊎") ∷
    ("Uogon" , "Ų") ∷
    ("Uopf" , "𝕌") ∷
    ("UpArrow" , "↑") ∷
    ("UpArrowBar" , "⤒") ∷
    ("UpArrowDownArrow" , "⇅") ∷
    ("UpDownArrow" , "↕") ∷
    ("UpEquilibrium" , "⥮") ∷
    ("UpTee" , "⊥") ∷
    ("UpTeeArrow" , "↥") ∷
    ("Uparrow" , "⇑") ∷
    ("Updownarrow" , "⇕") ∷
    ("UpperLeftArrow" , "↖") ∷
    ("UpperRightArrow" , "↗") ∷
    ("Upsi" , "ϒ") ∷
    ("Upsilon" , "Υ") ∷
    ("Uring" , "Ů") ∷
    ("Uscr" , "𝒰") ∷
    ("Utilde" , "Ũ") ∷
    ("Uuml" , "Ü") ∷ []) ∷
  ('V' ,
    ("VDash" , "⊫") ∷
    ("Vbar" , "⫫") ∷
    ("Vcy" , "В") ∷
    ("Vdash" , "⊩") ∷
    ("Vdashl" , "⫦") ∷
    ("Vee" , "⋁") ∷
    ("Verbar" , "‖") ∷
    ("Vert" , "‖") ∷
    ("VerticalBar" , "∣") ∷
    ("VerticalLine" , "|") ∷
    ("VerticalSeparator" , "❘") ∷
    ("VerticalTilde" , "≀") ∷
    ("VeryThinSpace" , " ") ∷
    ("Vfr" , "𝔙") ∷
    ("Vopf" , "𝕍") ∷
    ("Vscr" , "𝒱") ∷
    ("Vvdash" , "⊪") ∷ []) ∷
  ('W' ,
    ("Wcirc" , "Ŵ") ∷
    ("Wedge" , "⋀") ∷
    ("Wfr" , "𝔚") ∷
    ("Wopf" , "𝕎") ∷
    ("Wscr" , "𝒲") ∷ []) ∷
  ('X' ,
    ("Xfr" , "𝔛") ∷
    ("Xi" , "Ξ") ∷
    ("Xopf" , "𝕏") ∷
    ("Xscr" , "𝒳") ∷ []) ∷
  ('Y' ,
    ("YAcy" , "Я") ∷
    ("YIcy" , "Ї") ∷
    ("YUcy" , "Ю") ∷
    ("Yacute" , "Ý") ∷
    ("Ycirc" , "Ŷ") ∷
    ("Ycy" , "Ы") ∷
    ("Yfr" , "𝔜") ∷
    ("Yopf" , "𝕐") ∷
    ("Yscr" , "𝒴") ∷
    ("Yuml" , "Ÿ") ∷ []) ∷
  ('Z' ,
    ("ZHcy" , "Ж") ∷
    ("Zacute" , "Ź") ∷
    ("Zcaron" , "Ž") ∷
    ("Zcy" , "З") ∷
    ("Zdot" , "Ż") ∷
    ("ZeroWidthSpace" , "​") ∷
    ("Zeta" , "Ζ") ∷
    ("Zfr" , "ℨ") ∷
    ("Zopf" , "ℤ") ∷
    ("Zscr" , "𝒵") ∷ []) ∷
  rest
