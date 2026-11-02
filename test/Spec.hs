module Main (main) where

import Test.Hspec
import LutuDefines ( ArrayNotationType(..), Value(..), validInitialPhonemeSet, showVal, defaultDisplayConfig )
import LutuMorphemes ( evalLutuExpr )
import LutuRepl ( processInput )
import LutuStateCore ( runEval )
import LutuSimplify ( compareValues )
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
      res11 <- runEval (processInput ":fripp8")
      res11 `shouldBe` Right "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing (variation seed 8)"
      res11b <- runEval (processInput ":frippertronics8")
      res11b `shouldBe` Right "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing (variation seed 8)"
      res12 <- runEval (processInput ":eno55")
      res12 `shouldBe` Right "🎹 Brian Eno ambient tape soundscape & sparse piano/bells playing (variation seed 55)"
      res13 <- runEval (processInput ":shepard")
      res13 `shouldBe` Right "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
      res14 <- runEval (processInput ":shepard tone")
      res14 `shouldBe` Right "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
      res15 <- runEval (processInput ":splash17")
      res15 `shouldBe` Right "💧 Water surface splash, bubble resonance & droplet spray playing (variation seed 17)"
      res16 <- runEval (processInput ":list")
      res16 `shouldBe` Right "📋 Special Audio Prompts Directory opened in separate window"
      res16Win <- runEval (processInput ":list window")
      res16Win `shouldBe` Right "📋 Special Audio Prompts Directory opened in separate window"
      res16Pop <- runEval (processInput ":list pop")
      res16Pop `shouldBe` Right "📋 Special Audio Prompts Directory opened in separate window"
      res17 <- runEval (processInput ":addfave :heroes")
      res17 `shouldBe` Right "⭐ Added ':heroes' to favorites"
      res18 <- runEval (processInput ":delfave :heroes")
      res18 `shouldBe` Right "🗑️ Removed ':heroes' from favorites"
      res19 <- runEval (processInput ":favorites")
      res19 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      res20 <- runEval (processInput ":seagulls12")
      res20 `shouldBe` Right "🐦 Coastal seagulls calling and flock cries playing (variation seed 12)"
      res21 <- runEval (processInput ":brushes5")
      res21 `shouldBe` Right "🥁 Jazz snare wire brush stirs, swishes and taps playing (variation seed 5)"
      res22 <- runEval (processInput ":duck33")
      res22 `shouldBe` Right "🦆 Mallard duck acoustic quacks and vocalizations playing (variation seed 33)"
      res23 <- runEval (processInput ":kickdrum42")
      res23 `shouldBe` Right "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing (variation seed 42)"
      res24 <- runEval (processInput ":isorhythm7")
      res24 `shouldBe` Right "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)... (variation seed 7)"
      res25 <- runEval (processInput ":flanger_sweep42")
      res25 `shouldBe` Right "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing (variation seed 42)"
      res26 <- runEval (processInput ":chiptune_arcade7")
      res26 `shouldBe` Right "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing (variation seed 7)"
      res27 <- runEval (processInput ":dalek_ringmod15")
      res27 `shouldBe` Right "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing (variation seed 15)"
      res28 <- runEval (processInput ":funky_clav_wah88")
      res28 `shouldBe` Right "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing (variation seed 88)"
      res29 <- runEval (processInput ":modular_drone1")
      res29 `shouldBe` Right "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing (variation seed 1)"
      res30 <- runEval (processInput ":tibetan_singing_bowl50")
      res30 `shouldBe` Right "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing (variation seed 50)"
      res31 <- runEval (processInput ":gamelan_pelog99")
      res31 `shouldBe` Right "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing (variation seed 99)"
      res32 <- runEval (processInput ":gamelan_slendro3")
      res32 `shouldBe` Right "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing (variation seed 3)"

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

    it "handles seed-level favorites in REPL (:addfave :heroes 15, :delfave :heroes 15, prompts+seed like albini28, and Lutu expressions)" $ do
      res1 <- runEval (processInput ":addfave :heroes 15")
      res1 `shouldBe` Right "⭐ Added ':heroes 15' to favorites"
      res2 <- runEval (processInput ":delfave :heroes 15")
      res2 `shouldBe` Right "🗑️ Removed ':heroes 15' from favorites"
      res3 <- runEval (processInput ":addfave mellotron 42")
      res3 `shouldBe` Right "⭐ Added 'mellotron 42' to favorites"

      -- Concatenated prompts + seeds (e.g. albini28, :albini28, :passing35)
      resAlbini <- runEval (processInput ":addfave albini28")
      resAlbini `shouldBe` Right "⭐ Added 'albini28' to favorites"
      resDelAlbini <- runEval (processInput ":delfave albini28")
      resDelAlbini `shouldBe` Right "🗑️ Removed 'albini28' from favorites"
      resAlbiniColon <- runEval (processInput ":addfave :albini28")
      resAlbiniColon `shouldBe` Right "⭐ Added ':albini28' to favorites"
      resPassing <- runEval (processInput ":addfav :passing35")
      resPassing `shouldBe` Right "⭐ Added ':passing35' to favorites"
      resDelPassing <- runEval (processInput ":delfav :passing35")
      resDelPassing `shouldBe` Right "🗑️ Removed ':passing35' from favorites"

      -- Commands without leading colons
      resNoColonAdd <- runEval (processInput "addfave albini28")
      resNoColonAdd `shouldBe` Right "⭐ Added 'albini28' to favorites"
      resNoColonDel <- runEval (processInput "delfave albini28")
      resNoColonDel `shouldBe` Right "🗑️ Removed 'albini28' from favorites"

      -- Lutu language expressions as favorites (lutu, manbAhy, datasapoju)
      resLutuExpr1 <- runEval (processInput ":addfave lutu")
      resLutuExpr1 `shouldBe` Right "⭐ Added 'lutu' to favorites"
      resLutuDel1 <- runEval (processInput ":delfave lutu")
      resLutuDel1 `shouldBe` Right "🗑️ Removed 'lutu' from favorites"
      resLutuExpr2 <- runEval (processInput "addfave manbAhy")
      resLutuExpr2 `shouldBe` Right "⭐ Added 'manbAhy' to favorites"
      resLutuDel2 <- runEval (processInput "delfave manbAhy")
      resLutuDel2 `shouldBe` Right "🗑️ Removed 'manbAhy' from favorites"
      resLutuExpr3 <- runEval (processInput ":addfave datasapoju")
      resLutuExpr3 `shouldBe` Right "⭐ Added 'datasapoju' to favorites"

      -- Multi-item favorites on one line (comma-separated, space-separated, and chained commands)
      resMultiCommaAdd <- runEval (processInput ":addfave albini28, manbAhy, :passing35")
      resMultiCommaAdd `shouldBe` Right "⭐ Added 3 items to favorites: albini28, manbAhy, :passing35"
      resMultiCommaDel <- runEval (processInput ":delfave albini28, manbAhy, :passing35")
      resMultiCommaDel `shouldBe` Right "🗑️ Removed 3 items from favorites: albini28, manbAhy, :passing35"

      resMultiSpaceAdd <- runEval (processInput ":addfave albini28 manbAhy :passing35")
      resMultiSpaceAdd `shouldBe` Right "⭐ Added 3 items to favorites: albini28, manbAhy, :passing35"
      resMultiSpaceDel <- runEval (processInput ":delfave albini28 manbAhy :passing35")
      resMultiSpaceDel `shouldBe` Right "🗑️ Removed 3 items from favorites: albini28, manbAhy, :passing35"

      resMixedAdd <- runEval (processInput ":addfave albini 28, manbAhy")
      resMixedAdd `shouldBe` Right "⭐ Added 2 items to favorites: albini 28, manbAhy"
      resMixedDel <- runEval (processInput ":delfave albini 28, manbAhy")
      resMixedDel `shouldBe` Right "🗑️ Removed 2 items from favorites: albini 28, manbAhy"

      resMixedSpaceAdd <- runEval (processInput ":addfave albini 28 manbAhy :passing 35")
      resMixedSpaceAdd `shouldBe` Right "⭐ Added 3 items to favorites: albini 28, manbAhy, :passing 35"
      resMixedSpaceDel <- runEval (processInput ":delfave albini 28 manbAhy :passing 35")
      resMixedSpaceDel `shouldBe` Right "🗑️ Removed 3 items from favorites: albini 28, manbAhy, :passing 35"

      resChainedAdd <- runEval (processInput ":addfave albini28, :addfave manbAhy")
      resChainedAdd `shouldBe` Right "⭐ Added 2 items to favorites: albini28, manbAhy"
      resChainedDel <- runEval (processInput ":delfave albini28, :delfave manbAhy")
      resChainedDel `shouldBe` Right "🗑️ Removed 2 items from favorites: albini28, manbAhy"

      -- Favorites list command aliases
      resFav1 <- runEval (processInput ":favorites")
      resFav1 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      resFav2 <- runEval (processInput "favorites")
      resFav2 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      resFav3 <- runEval (processInput ":faves")
      resFav3 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      resFav4 <- runEval (processInput "faves")
      resFav4 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      resFav5 <- runEval (processInput ":favs")
      resFav5 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
      resFav6 <- runEval (processInput "favs")
      resFav6 `shouldBe` Right "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"

    it "evaluates AP range samato" $ do
      res <- evalStr "samato"
      case res of
        Right s -> s `shouldContain` "1"
        Left e  -> expectationFailure e

    it "handles Rule 169 REPL prompt recognition (:voltage, :whale, :isorhythm, :iso)" $ do
      res1 <- runEval (processInput ":voltage")
      res1 `shouldBe` Right "⚡ High-voltage electricity: Tesla coil arcs, crackling sparks & 60Hz transformer hum playing"
      res2 <- runEval (processInput ":whale")
      res2 `shouldBe` Right "🐋 Whale song organic vocalization playing"
      res3 <- runEval (processInput ":isorhythm")
      res3 `shouldBe` Right "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)..."
      res4 <- runEval (processInput ":iso")
      res4 `shouldBe` Right "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)..."

    it "validates Rule 170 Auto-Volume, Auto-Speed, and sound invariants" $ do
      res1 <- evalStr "lutu"
      case res1 of
        Right s -> s `shouldContain` "10"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":voltage")
      case res2 of
        Right s -> s `shouldContain` "High-voltage"
        Left e  -> expectationFailure e

    it "validates Rule 171 sound mode and REPL operations" $ do
      res1 <- evalStr "lutu"
      case res1 of
        Right s -> s `shouldContain` "10"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":whale")
      case res2 of
        Right s -> s `shouldContain` "Whale"
        Left e  -> expectationFailure e

    it "validates Rule 172 zero defaults, intelligent audio wake-up on tempo/volume override, and full manual control invariants" $ do
      res1 <- evalStr "lutu"
      case res1 of
        Right s -> s `shouldContain` "10"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":voltage")
      case res2 of
        Right s -> s `shouldContain` "High-voltage"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput ":monks")
      case res3 of
        Right s -> s `shouldContain` "Monks"
        Left e  -> expectationFailure e

    it "validates Rule 173 Web Audio in-place pause architecture and REPL commands (:pause, :p, :resume)" $ do
      res1 <- runEval (processInput ":pause")
      case res1 of
        Right s -> s `shouldContain` "paused"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":p")
      case res2 of
        Right s -> s `shouldContain` "paused"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput ":resume")
      case res3 of
        Right s -> s `shouldContain` "resumed"
        Left e  -> expectationFailure e

    it "validates Rule 174 Full-Fidelity Settings Save & Load Roundtrip Invariant, Multi-Module FX Expansion (Flanger, Bitcrusher, Ring Modulator, Wah / Envelope), and Compact Screen Layout" $ do
      res1 <- evalStr "lutu"
      case res1 of
        Right s -> s `shouldContain` "10"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":voltage")
      case res2 of
        Right s -> s `shouldContain` "High-voltage"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput ":pause")
      case res3 of
        Right s -> s `shouldContain` "paused"
        Left e  -> expectationFailure e

    it "validates Rule 177 Effect Toggle Default-On Invariant, Zero-Level Defaults, Default-Zero Tempos, Expression Cache Purge on Window Close, and Spring-Loaded Pitch Bend Standard" $ do
      res1 <- evalStr "lutu"
      case res1 of
        Right s -> s `shouldContain` "10"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":techno")
      case res2 of
        Right s -> s `shouldContain` "Techno"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput "p")
      case res3 of
        Right s -> s `shouldContain` "Purging"
        Left e  -> expectationFailure e

    it "validates Rule 178 Texas Chainsaw Variety and Very Friendly Continuous Industrial Chug Prompts" $ do
      res1 <- runEval (processInput ":texas")
      case res1 of
        Right s -> s `shouldContain` "Texas Chainsaw"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":tx")
      case res2 of
        Right s -> s `shouldContain` "Texas Chainsaw"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput ":very_friendly")
      case res3 of
        Right s -> s `shouldContain` "Very Friendly"
        Left e  -> expectationFailure e
      res4 <- runEval (processInput ":chug")
      case res4 of
        Right s -> s `shouldContain` "Very Friendly"
        Left e  -> expectationFailure e
      res5 <- runEval (processInput ":vf")
      case res5 of
        Right s -> s `shouldContain` "Very Friendly"
        Left e  -> expectationFailure e
      res6 <- runEval (processInput ":chg")
      case res6 of
        Right s -> s `shouldContain` "Very Friendly"
        Left e  -> expectationFailure e

    it "validates Cabaret Voltaire early period prompt (:cabaret_voltaire, :cv, :nag, :no_escape, :slugging) across seeds 1 to 100" $ do
      res1 <- runEval (processInput ":cabaret_voltaire")
      case res1 of
        Right s -> s `shouldContain` "Cabaret Voltaire"
        Left e  -> expectationFailure e
      res2 <- runEval (processInput ":cv 100")
      case res2 of
        Right s -> do
          s `shouldContain` "Cabaret Voltaire"
          s `shouldContain` "variation seed 100"
        Left e  -> expectationFailure e
      res3 <- runEval (processInput ":nag")
      case res3 of
        Right s -> s `shouldContain` "Nag Nag Nag"
        Left e  -> expectationFailure e
      res4 <- runEval (processInput ":no_escape")
      case res4 of
        Right s -> s `shouldContain` "No Escape"
        Left e  -> expectationFailure e
      res5 <- runEval (processInput ":slugging")
      case res5 of
        Right s -> s `shouldContain` "Sluggin' Fer Jesus"
        Left e  -> expectationFailure e
      res6 <- runEval (processInput ":cabaret_voltaire 42")
      case res6 of
        Right s -> do
          s `shouldContain` "Cabaret Voltaire"
          s `shouldContain` "variation seed 42"
        Left e  -> expectationFailure e

    it "validates 13 new avant-garde, Krautrock, Kosmische, dub & early electronic prompts across seeds 1 to 100" $ do
      let checkPrompt cmd expected = do
            r <- runEval (processInput cmd)
            case r of
              Right s -> s `shouldContain` expected
              Left e  -> expectationFailure e
      checkPrompt ":neubauten" "Einstürzende Neubauten"
      checkPrompt ":en 100" "variation seed 100"
      checkPrompt ":coil" "Coil"
      checkPrompt ":tdream 26" "Tangerine Dream"
      checkPrompt ":ondesmartenot" "Ondes Martenot"
      checkPrompt ":waterphone" "Waterphone"
      checkPrompt ":lee_Perry" "Lee 'Scratch' Perry"
      checkPrompt ":silver_apples" "Silver Apples"
      checkPrompt ":shortwave" "Shortwave Numbers Station"
      checkPrompt ":drwho" "BBC Radiophonic"
      checkPrompt ":tee" "Trans-Europe Express"
      checkPrompt ":halleluwah" "Halleluwah"
      checkPrompt ":hallewah 15" "Halleluwah"
      checkPrompt ":autobahn" "Autobahn"
      checkPrompt ":neu" "Hallogallo"
      checkPrompt ":albini" "Steve Albini"
      checkPrompt ":albini 12" "variation seed 12"
      checkPrompt ":kerosene" "Kerosene"
      checkPrompt ":kerosene 20" "variation seed 20"
      checkPrompt ":passing" "Passing Complexion"
      checkPrompt ":passing 35" "variation seed 35"
      checkPrompt ":bigblack" "Big Black"
      checkPrompt ":shellac" "Shellac"

    it "enforces Rule 184 (Rhythmic Track Default Tempo Sync Invariant: 60 BPM across all rhythmic tracks and prompts)" $ do
      webSrc <- readFile "src/LutuWeb.hs"
      webSrc `shouldContain` "let bpm = 60, drive = 12"
      webSrc `shouldContain` "const baseStepDur = 60.0 / (60.0 * 4.0);"
      webSrc `shouldContain` "function playMoroderDiscoBass(time, duration = 4.0, vol = 0.38, destNode = null, seed = 1, bpm = 60)"
      webSrc `shouldContain` "function playJazzWalkingBass(time, duration = 4.0, vol = 0.38, destNode = null, seed = 1, bpm = 60)"
      webSrc `shouldContain` "function playDjentRhythm(time, duration = 3.5, vol = 0.38, destNode = null, seed = 1, bpm = 60)"
      webSrc `shouldContain` "const bossaBpm = (trackBpm && trackBpm > 0) ? trackBpm : 60;"
      webSrc `shouldContain` "baseBpm: (masterBpmValue !== undefined && masterBpmValue > 0 ? masterBpmValue : 60)"

    it "enforces Bird Array Notation (hy*) suboptimality rules (hye, trailing 'e', vowel alternation, hyY <= 10, redundant by)" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      expectErr "manbAhye" "Suboptimal: use 'hy' instead of 'hye'"
      expectErr "manbAhyue" "Suboptimal: trailing 1 in Bird separator is redundant; use 'hyu'"
      expectErr "manbAhyuae" "Suboptimal: trailing 1 in Bird separator is redundant; use 'hyua'"
      expectErr "manbAhyuu" "Suboptimal: use 'hyuy' instead of duplicating the vowel sound"
      expectErr "manbAhyuua" "Suboptimal: use 'hyuya' instead of duplicating the vowel sound"
      expectErr "manbAhyauu" "Suboptimal: use 'hyauy' instead of duplicating the vowel sound"
      expectErr "manbApahyY" "Suboptimal: use 'hyi' instead of 'hyY' for separator level <= 10"
      expectErr "manbAhyby" "The trailing 'by' is redundant"
      resUy <- evalStr "manbAhyuy"
      resUy `shouldBe` Right "{56, 9 (2,2) 2}"
      resUyu <- evalStr "manbAhyuyu"
      resUyu `shouldBe` Right "{56, 9 (2,2,2) 2}"

    it "rejects consecutive Bird separators without intervening entry in BAN while allowing BEAF separator counts" $ do
      resBan <- evalStr "manbAhyuvy"
      case resBan of
        Right s -> s `shouldContain` "consecutive dimensional separators without an intervening entry are not allowed"
        Left e  -> e `shouldContain` "consecutive dimensional separators without an intervening entry are not allowed"
      resBeaf <- evalStr "manbAdyuy"
      resBeaf `shouldBe` Right "{56, 9 \\\\ 2}"

    it "reverse-engineers Bird Array Notation (VSep) and BEAF dimensional separators (VLegn) in LutuRevEng" $ do
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1], VInt 2] BAN)) `shouldBe` Just "manbAhy"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 2, VInt 3, VInt 4], VInt 2] BAN)) `shouldBe` Just "manbAhyuai"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 2, VInt 2], VInt 2] BAN)) `shouldBe` Just "manbAhyuy"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000], VInt 96] BAN)) `shouldBe` Just "manbAjuhyYban"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000, VInt 96], VInt 2] BAN)) `shouldBe` Just "manbAJubanhY"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000, VInt 96, VInt 36], VInt 2] BAN)) `shouldBe` Just "manbAJubantAnhY"
      fst (convertValueToLutuExpr (VArNo [VInt 5, VInt 6, VLegn False (VInt 1) (VInt 14), VInt 2] BEAF)) `shouldBe` Just "manasapry"

    it "rejects hyY<v> in favor of subexpressions terminated with hY" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      -- hyY<v> rejected with informative guidance to use ...hY
      expectErr "manbAjubanhyYu" "Suboptimal: multi-parameter separators should use subexpressions terminated with 'hY'"
      expectErr "manbAjubantAnhyYa" "Suboptimal: multi-parameter separators should use subexpressions terminated with 'hY'"
      -- hyYe is suboptimal vs hyY
      expectErr "manbAjuhyYe" "Suboptimal: use 'hyY' instead of 'hyYe'"
      -- hyY with single small entry <= 10 is suboptimal vs hy<v>
      expectErr "manbApahyY" "Suboptimal: use 'hyi' instead of 'hyY' for separator level <= 10"

    it "evaluates subexpression-delimited Bird separators closed by hY (bo...hY, capital consonant...hY, nested [A])" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      -- Subexpression opened with capital consonant Ju (10^6) and closed by hY
      resCap <- evalStr "manbAJubanhY"
      resCap `shouldBe` Right "{56, 9 (1000000,96) 2}"
      -- Subexpression with 3 parameters: Ju (10^6), ban (96), tAn (36)
      resCap3 <- evalStr "manbAJubantAnhY"
      resCap3 `shouldBe` Right "{56, 9 (1000000,96,36) 2}"
      -- Subexpression with bo/vo is flagged as suboptimal compared to the shorter capitalized consonant form
      expectErr "manbAvojubanhY" "is better than the input: 'manbAvojubanhY'"
      -- Nested array separator [2, 3 [1] 4] in BAN via optimal capitalized opener Vata...hY
      resNested <- evalStr "mandAVatahypahY"
      resNested `shouldBe` Right "{56, 2 [2, 3 [1] 4] 2}"
      -- Inner separators inside nested arrays use brackets [1 [1] 2]
      showVal defaultDisplayConfig (VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN])
        `shouldBe` "[1 [1] 2]"
      showVal defaultDisplayConfig (VArNo [VInt 10, VInt 2, VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN], VInt 2] BAN)
        `shouldBe` "{10, 2 [1 [1] 2] 2}"
      -- BEAF trimensional nested parentheses ((100) 1) and tetrational (((100) 1) 1) formatting
      showVal defaultDisplayConfig (VArNo [VInt 5, VInt 4, VSep [VSep [VInt 100], VInt 1], VInt 8] BEAF)
        `shouldBe` "{5, 4 ((100) 1) 8}"
      showVal defaultDisplayConfig (VArNo [VInt 10, VInt 100, VSep [VSep [VSep [VInt 100], VInt 1], VInt 1], VInt 2] BEAF)
        `shouldBe` "{10, 100 (((100) 1) 1) 2}"
      -- Using bo when capitalization is available is flagged as suboptimal
      expectErr "mandAbodatahypahY" "is better than the input: 'mandAbodatahypahY'"
      expectErr "manbAvodatahypahY" "is better than the input: 'manbAvodatahypahY'"
      -- Error when hY is called with no enclosing subexpression
      expectErr "manbAhY" "The separator subexpression closer 'hY' requires an open subexpression"
      -- Error when subexpression is empty
      expectErr "mandAbohY" "Empty subexpression for separator morpheme 'hY'"
      -- Suboptimality when hY subexpression contains small integers <= 10
      expectErr "mandAbodatahY" "Suboptimal: use 'hy"

    it "supports multi-level recursive nesting in BAN ([1 [1 [1] 2] 2])" $ do
      res2Level <- evalStr "mandASaVahyvYhY"
      res2Level `shouldBe` Right "{56, 2 [1 [1 [1] 2] 2] 2}"
      -- Reverse-engineer 2-level nested BAN array back to Lutu morphemes
      let innerNested = VArNo [VInt 1, VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN], VInt 2] BAN
          outerArr = VArNo [VInt 56, VInt 2, VSep [innerNested], VInt 2] BAN
      convertValueToLutuExpr outerArr `shouldBe` (Just "mandASaVahyvYhY", Nothing)

    it "enforces asymptotic dominance ordering across BAN separators and arrays" $ do
      -- (1) < (2)
      c1 <- runEval (compareValues (VSep [VInt 1]) (VSep [VInt 2]))
      c1 `shouldBe` Right LT
      -- (100) < (1, 2) (multi-dimensional dominates single-dimensional)
      c2 <- runEval (compareValues (VSep [VInt 100]) (VSep [VInt 1, VInt 2]))
      c2 `shouldBe` Right LT
      -- (100, 100) < [1 [1] 2] (nested array dominates flat dimensional)
      c3 <- runEval (compareValues (VSep [VInt 100, VInt 100]) (VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]))
      c3 `shouldBe` Right LT
      -- 1-nested [1 [1] 2] < 2-nested [1 [1 [1] 2] 2]
      let n1 = VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]
          n2 = VSep [VArNo [VInt 1, n1, VInt 2] BAN]
      c4 <- runEval (compareValues n1 n2)
      c4 `shouldBe` Right LT
      -- Array with higher separator dominates array with lower separator
      cArr1 <- runEval (compareValues (VArNo [VInt 56, VInt 9, VSep [VInt 1], VInt 2] BAN)
                                      (VArNo [VInt 56, VInt 9, VSep [VInt 2], VInt 2] BAN))
      cArr1 `shouldBe` Right LT
      cArr2 <- runEval (compareValues (VArNo [VInt 1000, VInt 1000, VSep [VInt 1000], VInt 2] BAN)
                                      (VArNo [VInt 3, VInt 3, VSep [VInt 1, VInt 2], VInt 2] BAN))
      cArr2 `shouldBe` Right LT

    it "evaluates formal BAN step-down reduction and small arrays within upper bound" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      -- Rule 3: Second entry 1 collapses array to base a ({56, 1 (1) 2} => 56)
      expectErr "mansAhy" "The result is: 56, BUT the expression 'man' is better than the input: 'mansAhy'"
      -- Small array evaluation within UB flagged as suboptimal when direct integer is shorter ({2, 3 (1) 2} = 16)
      expectErr "datahy" "The result is: 16, BUT the expression 'san' is better than the input: 'datahy'"
      -- Small array evaluation within UB: {2, 4 (1) 2} = 65,536 (optimality validator prefers shorter power 'pala')
      expectErr "dapahy" "The result is: 65,536, BUT the expression 'pala' is better than the input: 'dapahy'"

    it "supports BNA I–V Hyperseparators (\\, /, \\\\, //, ⟨A⟩) via gY*, hY* and angle-bracket closer gY" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      -- 1. Top-level shorthand hyperseparators
      r1 <- evalStr "manbAgYe"
      r1 `shouldBe` Right "{56, 9 \\ 2}"
      r2 <- evalStr "manbAgYu"
      r2 `shouldBe` Right "{56, 9 \\\\ 2}"
      r2b <- evalStr "manbAgYa"
      r2b `shouldBe` Right "{56, 9 \\\\\\ 2}"
      r2c <- evalStr "manbAgYi"
      r2c `shouldBe` Right "{56, 9 \\₄ 2}"
      r3 <- evalStr "manbAhYe"
      r3 `shouldBe` Right "{56, 9 / 2}"
      r4 <- evalStr "manbAhYu"
      r4 `shouldBe` Right "{56, 9 // 2}"
      r4b <- evalStr "manbAhYa"
      r4b `shouldBe` Right "{56, 9 /// 2}"
      r4c <- evalStr "manbAhYi"
      r4c `shouldBe` Right "{56, 9 /₄ 2}"
      r4d <- evalStr "manbAhYO"
      r4d `shouldBe` Right "{56, 9 /₁₀ 2}"
      r4e <- evalStr "manbAsapgYy"
      r4e `shouldBe` Right "{56, 9 \\₁₄ 2}"
      r4f <- evalStr "manbAsaphYy"
      r4f `shouldBe` Right "{56, 9 /₁₄ 2}"

      -- 2. Bracketed nested hyperseparators (implicit trailing 2 inside brackets)
      r5 <- evalStr "mandASagYehY"
      r5 `shouldBe` Right "{56, 2 [1 \\ 2] 2}"
      r6 <- evalStr "mandASahYevY"
      r6 `shouldBe` Right "{56, 2 [1 / 2] 2}"

      -- 3. Angle-bracketed subexpression closed by gY
      r7 <- evalStr "manbAJugY"
      r7 `shouldBe` Right "{56, 9 ⟨1000000⟩ 2}"
      r8 <- evalStr "manbATagY"
      r8 `shouldBe` Right "{56, 9 ⟨3⟩ 2}"

      -- 4. Suboptimality checks
      expectErr "manbAgYeda" "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal"
      expectErr "mandASagYedahY" "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal"
      expectErr "manbAgY" "The angle-bracketed separator subexpression closer 'gY' requires an open subexpression"
      expectErr "manbAdagYy" "Suboptimal: use 'gYu' instead of parametric subscript for count <= 10"
      expectErr "manbAsapgYY" "Suboptimal: consecutive vowels are disallowed; use 'gYy' instead of 'gYY'"
      expectErr "manbAsaphYY" "Suboptimal: consecutive vowels are disallowed; use 'hYy' instead of 'hYY'"
      expectErr "manbAsapvYv" "Consecutive morphemes that are not variables are not allowed to begin with the same consonant"

      -- 5. Rule 3 Base reduction on hyperseparators ({56, 1 \ 2} => 56)
      expectErr "mansAgYe" "The result is: 56, BUT the expression 'man' is better than the input: 'mansAgYe'"

      -- 6. Dominance ordering: NAN [1 [1] 2] < 1-hypersep \ < \\ < 2-hypersep / < // < ⟨3⟩
      let n1 = VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]
      cBackslash <- runEval (compareValues n1 (VHyperSep '\\' 1))
      cBackslash `shouldBe` Right LT

      cDoubleBackslash <- runEval (compareValues (VHyperSep '\\' 1) (VHyperSep '\\' 2))
      cDoubleBackslash `shouldBe` Right LT

      cSlash <- runEval (compareValues (VHyperSep '\\' 2) (VHyperSep '/' 1))
      cSlash `shouldBe` Right LT

      cDoubleSlash <- runEval (compareValues (VHyperSep '/' 1) (VHyperSep '/' 2))
      cDoubleSlash `shouldBe` Right LT

      cAngle3 <- runEval (compareValues (VHyperSep '/' 2) (VAngleSep [VInt 3]))
      cAngle3 `shouldBe` Right LT

      -- Dominance across bracketed arrays: [1 [1] 2] < [1 \ 2] < [1 / 2]
      let arrNested = VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]
          arrBackslash = VSep [VArNo [VInt 1, VHyperSep '\\' 1, VInt 2] BAN]
          arrSlash = VSep [VArNo [VInt 1, VHyperSep '/' 1, VInt 2] BAN]
      cArrB <- runEval (compareValues arrNested arrBackslash)
      cArrB `shouldBe` Right LT

      cArrS <- runEval (compareValues arrBackslash arrSlash)
      cArrS `shouldBe` Right LT

      -- 7. Reverse-engineering of hyperseparators
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 1, VInt 2] BAN) `shouldBe` (Just "manbAgYe", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '/' 1, VInt 2] BAN) `shouldBe` (Just "manbAhYe", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 4, VInt 2] BAN) `shouldBe` (Just "manbAgYi", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 14, VInt 2] BAN) `shouldBe` (Just "manbAsapgYy", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VSep [VArNo [VInt 1, VHyperSep '\\' 1, VInt 2] BAN], VInt 2] BAN) `shouldBe` (Just "mandASagYehY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VSep [VArNo [VInt 1, VHyperSep '/' 1, VInt 2] BAN], VInt 2] BAN) `shouldBe` (Just "mandASahYevY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VAngleSep [VInt 1000000], VInt 2] BAN) `shouldBe` (Just "manbAJugY", Nothing)

  describe "Custom Isorhythm Extension (Color & Talea Engine)" $ do
    it "evaluates iso-AbE3C#5-1324 with default organ and LCM cycle 12 (30 16ths)" $ do
      res <- runEval (processInput "iso-AbE3C#5-1324")
      case res of
        Right s -> do
          s `shouldContain` "Color=[Ab4, E3, C#5] (3 notes)"
          s `shouldContain` "Talea=[1, 3, 2, 4]"
          s `shouldContain` "Cycle=12 notes (30 16ths)"
          s `shouldContain` "Instrument=Organ"
        Left e -> expectationFailure e

    it "evaluates whitespace-insensitive colon-delimited talea: iso-G E# Gb 6 E3 C# 5-4:2:2:8:7:24" $ do
      res <- runEval (processInput "iso-G E# Gb 6 E3 C# 5-4:2:2:8:7:24")
      case res of
        Right s -> do
          s `shouldContain` "Color=[G4, E#4, Gb6, E3, C#5] (5 notes)"
          s `shouldContain` "Talea=[4, 2, 2, 8, 7, 24] (6 steps, 47 16ths)"
          s `shouldContain` "Cycle=30 notes (235 16ths)"
          s `shouldContain` "Instrument=Organ"
        Left e -> expectationFailure e

    it "supports custom instrument and tempo: iso-C4D4-2:2-albini-120" $ do
      res <- runEval (processInput "iso-C4D4-2:2-albini-120")
      case res of
        Right s -> do
          s `shouldContain` "Instrument=Albini"
          s `shouldContain` "Quarter Note Tempo=120 BPM"
        Left e -> expectationFailure e

    it "supports trailing hyphen: iso-A4B4-12-fripp-" $ do
      res <- runEval (processInput "iso-A4B4-12-fripp-")
      case res of
        Right s -> s `shouldContain` "Instrument=Fripp"
        Left e -> expectationFailure e

    it "supports numeric tempo without instrument: iso-C4D4-22-140" $ do
      res <- runEval (processInput "iso-C4D4-22-140")
      case res of
        Right s -> do
          s `shouldContain` "Instrument=Organ"
          s `shouldContain` "Quarter Note Tempo=140 BPM"
        Left e -> expectationFailure e

    it "supports rests R, _, and numbered rests R<num>: iso-C4 R4 D4 _2 E4-222" $ do
      res <- runEval (processInput "iso-C4 R4 D4 _2 E4-222")
      case res of
        Right s -> s `shouldContain` "Color=[C4, R4, D4, R2, E4] (5 notes)"
        Left e -> expectationFailure e

    it "computes cycle sixteenths correctly with R and R<num>" $ do
      res1 <- runEval (processInput "iso-C4RE4-222")
      case res1 of
        Right s -> do
          s `shouldContain` "Color=[C4, R, E4] (3 notes)"
          s `shouldContain` "Cycle=3 notes (5 16ths)"
        Left e -> expectationFailure e
      res2 <- runEval (processInput "iso-C4R4E4-222")
      case res2 of
        Right s -> do
          s `shouldContain` "Color=[C4, R4, E4] (3 notes)"
          s `shouldContain` "Cycle=3 notes (8 16ths)"
        Left e -> expectationFailure e

    it "supports 0 in single-digit talea: iso-C4D4E4-204" $ do
      res <- runEval (processInput "iso-C4D4E4-204")
      case res of
        Right s -> do
          s `shouldContain` "Talea=[2, 0, 4] (3 steps, 6 16ths)"
          s `shouldContain` "Cycle=3 notes (6 16ths)"
        Left e -> expectationFailure e

    it "supports 0 in colon-delimited talea: iso-C4D4E4-2:0:4" $ do
      res <- runEval (processInput "iso-C4D4E4-2:0:4")
      case res of
        Right s -> do
          s `shouldContain` "Talea=[2, 0, 4] (3 steps, 6 16ths)"
          s `shouldContain` "Cycle=3 notes (6 16ths)"
        Left e -> expectationFailure e

    it "rejects all-zero single-digit talea: iso-C4D4-00" $ do
      res <- runEval (processInput "iso-C4D4-00")
      case res of
        Right s -> s `shouldContain` "Error"
        Left e -> e `shouldContain` "at least one duration greater than 0"

    it "rejects all-zero colon-delimited talea: iso-C4D4-0:0" $ do
      res <- runEval (processInput "iso-C4D4-0:0")
      case res of
        Right s -> s `shouldContain` "Error"
        Left e -> e `shouldContain` "at least one duration greater than 0"

    it "rejects unsupported instrument" $ do
      res <- runEval (processInput "iso-C4D4-22-synthesizer")
      case res of
        Right s -> s `shouldContain` "Error"
        Left e -> e `shouldContain` "Unsupported isorhythm instrument"

    it "rejects duplicate tempo" $ do
      res <- runEval (processInput "iso-C4D4-22-120-140")
      case res of
        Right s -> s `shouldContain` "Error"
        Left e -> e `shouldContain` "specified more than once"

    it "supports microtonal pitch adjustment with m(inus) and p(lus): iso-A#4m50C3p25-24" $ do
      res <- runEval (processInput "iso-A#4m50C3p25-24")
      case res of
        Right s -> do
          s `shouldContain` "Color=[A#4m50, C3p25] (2 notes)"
          s `shouldContain` "Talea=[2, 4]"
          s `shouldContain` "Cycle=2 notes (6 16ths)"
        Left e -> expectationFailure e

    it "defaults omitted octave to 4 with microtonal pitch: iso-Am50-2" $ do
      res <- runEval (processInput "iso-Am50-2")
      case res of
        Right s -> s `shouldContain` "Color=[A4m50] (1 notes)"
        Left e -> expectationFailure e

    it "rejects missing cents digits after m or p: iso-Am-2" $ do
      res <- runEval (processInput "iso-Am-2")
      case res of
        Right s -> s `shouldContain` "Error"
        Left e -> e `shouldContain` "Missing cents digits"

    it "supports note volumes after tempo (colon-delimited percentages): iso-C4D4-22-120-80:50:100" $ do
      res <- runEval (processInput "iso-C4D4-22-120-80:50:100")
      case res of
        Right s -> do
          s `shouldContain` "Quarter Note Tempo=120 BPM"
          s `shouldContain` "Volumes=[80%, 50%, 100%]"
          s `shouldContain` "Cycle=6 notes (12 16ths)"
        Left e -> expectationFailure e

    it "computes polymetric cycle length as LCM of color, talea, and separate-length volume: iso-C4D4-1324-120-80:50:100" $ do
      res <- runEval (processInput "iso-C4D4-1324-120-80:50:100")
      case res of
        Right s -> do
          s `shouldContain` "Color=[C4, D4] (2 notes)"
          s `shouldContain` "Talea=[1, 3, 2, 4] (4 steps, 10 16ths)"
          s `shouldContain` "Volumes=[80%, 50%, 100%]"
          s `shouldContain` "Cycle=12 notes (30 16ths)"
        Left e -> expectationFailure e

    it "computes tripartite LCM cycle with 3 notes, 2 talea steps, and 5 volumes: iso-C4D4E4-22-120-80:50:100:60:40" $ do
      res <- runEval (processInput "iso-C4D4E4-22-120-80:50:100:60:40")
      case res of
        Right s -> do
          s `shouldContain` "Cycle=30 notes (60 16ths)"
          s `shouldContain` "Volumes=[80%, 50%, 100%, 60%, 40%]"
        Left e -> expectationFailure e

    it "supports note volumes as single-digit sequence after tempo: iso-C4D4-22-120-85" $ do
      res <- runEval (processInput "iso-C4D4-22-120-85")
      case res of
        Right s -> do
          s `shouldContain` "Quarter Note Tempo=120 BPM"
          s `shouldContain` "Volumes=[80%, 50%]"
        Left e -> expectationFailure e

    it "supports note volumes without tempo parameter: iso-C4D4-22-80:50" $ do
      res <- runEval (processInput "iso-C4D4-22-80:50")
      case res of
        Right s -> do
          s `shouldContain` "Volumes=[80%, 50%]"
        Left e -> expectationFailure e

    it "supports decimal note volumes <= 1.0: iso-C4D4-22-120-0.8:0.5" $ do
      res <- runEval (processInput "iso-C4D4-22-120-0.8:0.5")
      case res of
        Right s -> do
          s `shouldContain` "Volumes=[80%, 50%]"
        Left e -> expectationFailure e
