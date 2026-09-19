module Main (main) where

import Test.Hspec
import LutuDefines ( ArrayNotationType(..), Value(..), validInitialPhonemeSet, showVal, defaultDisplayConfig )
import LutuMorphemes ( evalLutuExpr )
import LutuRepl ( processInput )
import LutuStateCore ( runEval )
import LutuRevEng ( convertValueToLutuExpr )

evalStr :: String -> IO (Either String String)
evalStr input = runEval (evalLutuExpr input)

main :: IO ()
main = hspec $ do
  describe "Graham Array Notation & Capitalized Jy" $ do
    it "formats Graham Array with lowercase g (g64, g57, g1000 without commas)" $ do
      showVal defaultDisplayConfig (VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham) `shouldBe` "g64"
      showVal defaultDisplayConfig (VArNo [VInt 3, VInt 3, VInt 4, VInt 57] Graham) `shouldBe` "g57"
      showVal defaultDisplayConfig (VArNo [VInt 3, VInt 3, VInt 4, VInt 1000] Graham) `shouldBe` "g1000"

    it "formats Graham Array with non-VInt expression in parentheses g(expr)" $ do
      showVal defaultDisplayConfig (VArNo [VInt 3, VInt 3, VInt 4, VHO [VInt 5, VInt 5] (VInt 3)] Graham) `shouldBe` "g(5⁵)"

    it "formats nested Graham functions recursively without parentheses (gg64, ggg32)" $ do
      let g64 = VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham
          gg64 = VArNo [VInt 3, VInt 3, VInt 4, g64] Graham
          g32 = VArNo [VInt 3, VInt 3, VInt 4, VInt 32] Graham
          gg32 = VArNo [VInt 3, VInt 3, VInt 4, g32] Graham
          ggg32 = VArNo [VInt 3, VInt 3, VInt 4, gg32] Graham
      showVal defaultDisplayConfig gg64 `shouldBe` "gg64"
      showVal defaultDisplayConfig ggg32 `shouldBe` "ggg32"

    it "allows capitalized referral morpheme Jy to begin subexpression (maJypa)" $ do
      res1 <- evalStr "maJypa"
      case res1 of
        Right s -> s `shouldNotContain` "Error"
        Left e  -> expectationFailure e

    it "evaluates standalone jy to Graham's number g64" $ do
      res <- evalStr "jy"
      res `shouldBe` Right "g64"
  describe "Legion Operations & Edge Cases" $ do
    it "evaluates 0 & v to 1 (famaly)" $ do
      res <- evalStr "famaly"
      case res of
        Right s -> s `shouldContain` "The result is: 1"
        Left e  -> expectationFailure e

    it "evaluates v & 0 to 0 (mafaly)" $ do
      res <- evalStr "mafaly"
      case res of
        Right s -> s `shouldContain` "The result is: 0"
        Left e  -> expectationFailure e

    it "evaluates 1 & v to v (samaly)" $ do
      res <- evalStr "samaly"
      case res of
        Right s -> s `shouldContain` "The result is: 5"
        Left e  -> expectationFailure e

    it "evaluates v & 1 to 1 (masaly)" $ do
      res <- evalStr "masaly"
      case res of
        Right s -> s `shouldContain` "The result is: 1"
        Left e  -> expectationFailure e

    it "evaluates multi-term leading zero: 0 & 5 & 7 to 7 (famajaly)" $ do
      res <- evalStr "famajaly"
      case res of
        Right s -> s `shouldContain` "The result is: 7"
        Left e  -> expectationFailure e

    it "evaluates multi-term leading zero: 0 & 5 & 7 & 9 to 7 & 9 (famajabaly)" $ do
      res <- evalStr "famajabaly"
      case res of
        Right s -> s `shouldContain` "The result is: 7 & 9"
        Left e  -> expectationFailure e

    it "rejects consecutive zeros in legion expressions (favaly)" $ do
      res <- evalStr "favaly"
      case res of
        Right s -> s `shouldContain` "undefined in legion expressions"
        Left e  -> e `shouldContain` "undefined in legion expressions"

    it "formats mulnarpanly with caret notation as (10^986) & (10^986) & 46" $ do
      res <- evalStr "mulnarpanly"
      res `shouldBe` Right "(10^986) & (10^986) & 46"

  describe "Formal Variable X and Polynomials" $ do
    it "builds base-X polynomial from digits (datasapo)" $ do
      res <- evalStr "datasapo"
      res `shouldBe` Right "2X² + 3X + 1"

    it "formats base-X polynomial in legion expression with omitted ly (datasapoju)" $ do
      res <- evalStr "datasapoju"
      res `shouldBe` Right "(2X² + 3X + 1) & 1,000,000"

    it "evaluates panapuvopu to (4X² + 6X + 100,000,000) & 100,000,000 with omitted ly" $ do
      res <- evalStr "panapuvopu"
      res `shouldBe` Right "(4X² + 6X + 100,000,000) & 100,000,000"

    it "rejects explicit ly on X polynomial (datasapojuly)" $ do
      res <- evalStr "datasapojuly"
      case res of
        Right s -> s `shouldContain` "The 'ly' morpheme can be omitted; the array operator (&) can be inferred."
        Left e  -> e `shouldContain` "The 'ly' morpheme can be omitted; the array operator (&) can be inferred."

    it "formats single term X without outer parens in legion (manxyYaojuly)" $ do
      res <- evalStr "manxyYaojuly"
      res `shouldBe` Right "5X⁵⁶ & 1,000,000"

    it "supports single-consonant sum shortcut on X terms (najxyYaumanxyYaosjuly)" $ do
      res <- evalStr "najxyYaumanxyYaosjuly"
      res `shouldBe` Right "(2X⁶⁷ + 5X⁵⁶) & 1,000,000"

    it "supports single-consonant hexation shortcut on X terms (najxyYaumanxyYaonjuly)" $ do
      res <- evalStr "najxyYaumanxyYaonjuly"
      res `shouldBe` Right "(2X⁶⁷ ↑↑↑↑ 5X⁵⁶) & 1,000,000"

    it "rejects standalone X in legion expression as suboptimal (xypaly)" $ do
      res <- evalStr "xypaly"
      case res of
        Right s -> s `shouldContain` "Suboptimal: Using 'X' ('xy') alone in a legion expression is redundant"
        Left e  -> e `shouldContain` "Suboptimal: Using 'X' ('xy') alone in a legion expression is redundant"

    it "correctly resolves consonant alternation 'v' in pavaly (4 & 4)" $ do
      res <- evalStr "pavaly"
      res `shouldBe` Right "4 & 4"

    it "correctly resolves consonant alternation 'v' in legion operator vy (xyUIAmanlavy)" $ do
      res <- evalStr "xyUIAmanlavy"
      res `shouldBe` Right "(8X ⁵↑ 9) & 568"

    it "correctly evaluates xyAyA morpheme with vowel alternation (xyAyAjuly)" $ do
      res <- evalStr "xyAyAjuly"
      res `shouldBe` Right "(8X ⁶↑ 8) & 1,000,000"

  describe "Reverse Engineering (LutuRevEng)" $ do
    it "encodes 0 as fa" $ do
      fst (convertValueToLutuExpr (VInt 0)) `shouldBe` Just "fa"

    it "encodes Graham array [3, 3, 4, 64] as jy" $ do
      fst (convertValueToLutuExpr (VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham)) `shouldBe` Just "jy"

    it "encodes 4 & 4 as pavaly with consonant alternation" $ do
      fst (convertValueToLutuExpr (VHO [VInt 4, VInt 4] (VLegn True (VInt 1) (VInt 1)))) `shouldBe` Just "pavaly"

    it "encodes multi-number legion expression with ko delimiter" $ do
      res <- evalStr "xyopantalkomanvanly"
      res `shouldBe` Right "5X & 4,638 & 5,666"

  describe "Initial Morpheme Constraints" $ do
    it "does not allow by, dy, ly, ny, po, ry, x, ga at start of expression" $ do
      let invalidStarts = ["by", "dy", "ly", "ny", "po", "ry", "x", "ga"]
      any (`elem` validInitialPhonemeSet) invalidStarts `shouldBe` False

    it "allows jy as a valid initial morpheme in validInitialPhonemeSet" $ do
      "jy" `elem` validInitialPhonemeSet `shouldBe` True

  describe "Powers of 10 and Precision" $ do
    it "evaluates lajmUn as 87 * 10⁹⁶ without splitting prime factors" $ do
      res <- evalStr "lajmUn"
      res `shouldBe` Right "87 * 10⁹⁶"

    it "evaluates manmu without false suboptimality warning" $ do
      res <- evalStr "manmu"
      res `shouldBe` Right "56¹⁰⁰⁰⁰⁰⁰⁰⁰⁰"

    it "rejects X expression without legion operator with specific error message" $ do
      res <- evalStr "xypa"
      case res of
        Right s -> s `shouldContain` "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly* or ny*."
        Left e  -> e `shouldContain` "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly* or ny*."

    it "does not trigger legion variable X error on non-X expression banbUmInpavYm" $ do
      res <- evalStr "banbUmInpavYm"
      case res of
        Right s -> s `shouldNotContain` "legion variable 'X'"
        Left e  -> e `shouldNotContain` "legion variable 'X'"

    it "allows capitalized referral morpheme Ra to begin subexpression after vowel (maRanYmhO)" $ do
      res <- evalStr "maRanYmhO"
      res `shouldBe` Right "5 ^ (5 ↑↑↑ 6)"

    it "evaluates lutu as 10¹⁰⁰ without over-aggressive optimization to 10 ^ 10 ^ 2" $ do
      res <- evalStr "lutu"
      res `shouldBe` Right "10¹⁰⁰"

    it "simplifies power tower labalaba (8 ^ 9 ^ 8 ^ 9) to 2 ^ 3 ^ 268,435,457" $ do
      res <- evalStr "labalaba"
      res `shouldBe` Right "2 ^ 3 ^ 268,435,457"

    it "simplifies power tower lavastAdvAm (8 ^ 81 ^ 32 ^ 25) to 2 ^ 3 ^ (2¹²⁷ + 1)" $ do
      res <- evalStr "lavastAdvAm"
      res `shouldBe` Right "2 ^ 3 ^ (2¹²⁷ + 1)"

    it "evaluates panlUmsI as 46 * 10¹⁵ + 1 (evaluating 10⁰ to 1)" $ do
      res <- evalStr "panlUmsI"
      res `shouldBe` Right "46 * 10¹⁵ + 1"

    it "evaluates panmUvI as 46 * 1,000,000,000 + 5 without splitting into GCF factors" $ do
      res <- evalStr "panmUvI"
      res `shouldBe` Right "46 * 1,000,000,000 + 5"

    it "evaluates panmUsI as 46 * 1,000,000,000 + 1 with scalar coefficient preceding power of 10" $ do
      res <- evalStr "panmUsI"
      res `shouldBe` Right "46 * 1,000,000,000 + 1"


    it "evaluates panmUsI to 46,000,000,001 when upper bound is set to 100 via REPL input" $ do
      res <- runEval (processInput "100, panmUsI")
      case res of
        Right s -> s `shouldContain` "46,000,000,001"
        Left e  -> expectationFailure e

  describe "Enhancements: Legion Arity, Default HO, Frame Flattening, Factorial Parens, and Referrent Index" $ do
    it "enforces legion operator arity >= 2 on banly" $ do
      res <- evalStr "banly"
      case res of
        Right s -> s `shouldContain` "peelOffArity"
        Left e  -> e `shouldContain` "peelOffArity"

    it "evaluates post-ly trailing arguments with default HO exponentiation (xyamanlykbam)" $ do
      res <- evalStr "xyamanlykbam"
      res `shouldBe` Right "(3X & 56)⁹⁵"

    it "evaluates xyamanbAmly to 3X & 56 & 95 when bAm precedes ly" $ do
      res <- evalStr "xyamanbAmly"
      res `shouldBe` Right "3X & 56 & 95"

    it "evaluates pentation after ly with bam (xyamanlybam)" $ do
      res <- evalStr "xyamanlybam"
      res `shouldBe` Right "(3X & 56) ↑↑↑ 9"

    it "allows transition-voweled digit after ly operator (xyamanlybAm)" $ do
      res <- evalStr "xyamanlybAm"
      res `shouldBe` Right "(3X & 56)⁹⁵"

    it "rejects trailing transition-voweled digit without second digit (xyamanlybA)" $ do
      res <- evalStr "xyamanlybA"
      case res of
        Right s -> s `shouldContain` "must follow a truncated morpheme and not be the last token"
        Left e  -> e `shouldContain` "must follow a truncated morpheme and not be the last token"

    it "flattens and fully collapses truncated operations across nested subexpression frames (jyBanjyManjym)" $ do
      res <- evalStr "jyBanjyManjym"
      res `shouldBe` Right "g64 ↑↑↑ g96 ↑↑↑ g56"

    it "flattens nested frames down to base with -k before legion operator (jyBanjyManjykly)" $ do
      res <- evalStr "jyBanjyManjykly"
      res `shouldBe` Right "g64 & g96 & g56"

    it "flattens nested frames down to base with -ko before array operator (jyBanjyManjyBankoby)" $ do
      res <- evalStr "jyBanjyManjyBankoby"
      res `shouldBe` Right "{g64, g96, g56, 96}"

    it "formats factorials before hyperoperations without parentheses (mantodbam)" $ do
      res <- evalStr "mantodbam"
      res `shouldBe` Right "56! ↑↑↑ 9"

    it "formats factorials before superscripts without parentheses (mantodbAm)" $ do
      res <- evalStr "mantodbAm"
      res `shouldBe` Right "56!⁹⁵"

    it "fixes referrent index offset in LutuRevEng for saldAldatalpAljAltavaroc" $ do
      res <- runEval (processInput "saldAldatalpAljAltavaroc")
      case res of
        Right s -> s `shouldContain` "saldAldatalpAljAltarec"
        Left e  -> expectationFailure e

    it "evaluates 4th referrent correctly without off-by-one error (saldAldatalpAlmAltaparoc)" $ do
      res <- evalStr "saldAldatalpAlmAltaparoc"
      res `shouldBe` Right "18 ²⁸⁰↑ 282 ²⁸⁰↑ 38 ²⁸⁰↑ 48 ²⁸⁰↑ 583"

    it "handles REPL prompt seeds 1-99 (:stockhausen5, :cage12, :techno99, :ipanema7, :theremin42, :glassslide9, :whammybar15)" $ do
      res1 <- runEval (processInput ":stockhausen5")
      res1 `shouldBe` Right "📡 Karlheinz Stockhausen Cologne electronic studio ring-modulated sine bursts playing (variation seed 5)"
      res2 <- runEval (processInput ":cage12")
      res2 `shouldBe` Right "🎹 John Cage prepared piano damped metallic bolt & screw clangs playing (variation seed 12)"
      res3 <- runEval (processInput ":techno99")
      res3 `shouldBe` Right "⚡ 4/4 136 BPM Techno Layer added to A/V Studio tracks (variation seed 99)"
      res4 <- runEval (processInput ":ipanema")
      res4 `shouldBe` Right "🏖️ 'The Girl from Ipanema' Bossa Nova Layer playing"
      res5 <- runEval (processInput ":ipanema7")
      res5 `shouldBe` Right "🏖️ 'The Girl from Ipanema' Bossa Nova Layer playing (variation seed 7)"
      res6 <- runEval (processInput ":theremin42")
      res6 `shouldBe` Right "📻 Ethereal vacuum-tube Theremin heterodyne glissando playing (variation seed 42)"
      res7 <- runEval (processInput ":glassslide9")
      res7 `shouldBe` Right "🎸 Bottleneck glass slide acoustic/resonator guitar riff playing (variation seed 9)"
      res8 <- runEval (processInput ":whammybar15")
      res8 `shouldBe` Right "⚡ Electric guitar whammy bar divebomb & flutter vibrato playing (variation seed 15)"
      res9 <- runEval (processInput ":mellotron23")
      res9 `shouldBe` Right "🎻 Mellotron M400 vintage magnetic tape strings playing (variation seed 23)"
      res10 <- runEval (processInput ":heroes")
      res10 `shouldBe` Right "🎸 Robert Fripp 'Heroes' infinite feedback singing guitar playing"
      res11 <- runEval (processInput ":frippertronics8")
      res11 `shouldBe` Right "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing (variation seed 8)"
      res12 <- runEval (processInput ":eno55")
      res12 `shouldBe` Right "🎹 Brian Eno ambient tape soundscape & sparse piano/bells playing (variation seed 55)"
      res13 <- runEval (processInput ":shepard")
      res13 `shouldBe` Right "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
      res14 <- runEval (processInput ":shepard tone")
      res14 `shouldBe` Right "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
      res15 <- runEval (processInput ":splash17")
      res15 `shouldBe` Right "💧 Water surface splash, bubble resonance & droplet spray playing (variation seed 17)"
      res16 <- runEval (processInput ":list")
      res16 `shouldBe` Right "📋 Special Audio Prompts Directory opened in foreground window"
      res17 <- runEval (processInput ":addfave :heroes")
      res17 `shouldBe` Right "⭐ Added ':heroes' to favorites"
      res18 <- runEval (processInput ":delfave :heroes")
      res18 `shouldBe` Right "🗑️ Removed ':heroes' from favorites"
      res19 <- runEval (processInput ":favorites")
      res19 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"

    it "enforces ny and ry arity >= 3 on pany and pary" $ do
      res1 <- evalStr "pany"
      case res1 of
        Right s -> s `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"
        Left e  -> e `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"
      res2 <- evalStr "pary"
      case res2 of
        Right s -> s `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"
        Left e  -> e `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"

    it "enforces ny and ry arity >= 3 on 2 arguments (panpany)" $ do
      res <- evalStr "panpany"
      case res of
        Right s -> s `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"
        Left e  -> e `shouldContain` "Parsing violation in peelOffArity: Expected at least 3 entries"

    it "warns suboptimal when count <= 10 for ny (manapany)" $ do
      res <- evalStr "manapany"
      case res of
        Right s -> s `shouldContain` "Sub-optimal: Instead use the ly morphemes be used with the appropriate vowel suffix instead."
        Left e  -> e `shouldContain` "Sub-optimal: Instead use the ly morphemes be used with the appropriate vowel suffix instead."

    it "warns suboptimal when count <= 10 for ry (manapary)" $ do
      res <- evalStr "manapary"
      case res of
        Right s -> s `shouldContain` "Sub-optimal: Instead use the dy morphemes be used with the appropriate vowel suffix instead."
        Left e  -> e `shouldContain` "Sub-optimal: Instead use the dy morphemes be used with the appropriate vowel suffix instead."

    it "evaluates ny and ry with count > 10 without false suboptimality warning or false LutuRevEng assertion" $ do
      res1 <- evalStr "manasapny"
      case res1 of
        Right s -> s `shouldBe` "5 &₁₄ 6"
        Left e  -> expectationFailure e
      res2 <- evalStr "manasapry"
      case res2 of
        Right s -> s `shouldBe` "{5, 6 /₁₄ 2}"
        Left e  -> expectationFailure e

  describe "Ranges, Geometric Progression jo, Repetition mo, and Bird Array Notation" $ do
    it "evaluates jo geometric progression (sapanjo)" $ do
      res <- evalStr "sapanjo"
      case res of
        Right s -> s `shouldContain` "1 ^ 2 ^ 4"
        Left e  -> expectationFailure e

    it "evaluates repetition morpheme mo with hyperoperation bump (manbAmo)" $ do
      res <- evalStr "manbAmo"
      case res of
        Right s -> do
          s `shouldContain` "56"
          s `shouldContain` "9"
        Left e  -> expectationFailure e

    it "concatenates multiple ranges under hyperoperation (mantovantom)" $ do
      res <- evalStr "mantovantom"
      case res of
        Right s -> do
          s `shouldContain` "56"
          s `shouldContain` "36"
        Left e  -> expectationFailure e

    it "handles Bird Array Notation separators via hy (manbAhy)" $ do
      res <- evalStr "manbAhy"
      case res of
        Right s -> do
          s `shouldContain` "(1)"
          s `shouldContain` "{"
        Left e  -> expectationFailure e

    it "handles multi-dimensional Bird Array Notation separators (manbAhyuai)" $ do
      res <- evalStr "manbAhyuai"
      case res of
        Right s -> do
          s `shouldContain` "(2,3,4)"
          s `shouldContain` "{"
        Left e  -> expectationFailure e

    it "handles parametric Bird Array Notation separator (manbAjuhyYban)" $ do
      res <- evalStr "manbAjuhyYban"
      case res of
        Right s -> do
          s `shouldContain` "(1000000)"
          s `shouldContain` "96"
        Left e  -> expectationFailure e

    it "handles seed-level favorites in REPL (:addfave :heroes 15, :delfave :heroes 15)" $ do
      res1 <- runEval (processInput ":addfave :heroes 15")
      res1 `shouldBe` Right "⭐ Added ':heroes 15' to favorites"
      res2 <- runEval (processInput ":delfave :heroes 15")
      res2 `shouldBe` Right "🗑️ Removed ':heroes 15' from favorites"
      res3 <- runEval (processInput ":addfave mellotron 42")
      res3 `shouldBe` Right "⭐ Added 'mellotron 42' to favorites"

    it "evaluates AP range samato" $ do
      res <- evalStr "samato"
      case res of
        Right s -> s `shouldContain` "1"
        Left e  -> expectationFailure e




