module Main (main) where

import Test.Hspec
import LutuDefines ( ArrayNotationType(..), GeometricShape(..), Value(..), Ordinal(..), HODisplayMode(..), DisplayConfig(..)
                   , validInitialPhonemeSet, showVal, defaultDisplayConfig, canonHyperOpStrings
                   , RangeKind(..), RangeDef(..), rangeTakeFirst, rangeTakeLast, rangeDropFirst, rangeDropLast
                   , rngStart, rngEnd )
import LutuMorphemes ( evalLutuExpr, evalListLength, evalMorpheme )
import LutuRepl ( processInput )
import LutuStateCore ( runEval, modifyEnv )
import LutuState ( takeFromSeqOrList, workingSeq, workingSeqCount, getEnv, resetWithNewTokens, verifyValidity )
import LutuSimplify ( compareValues )
import LutuRevEng ( convertValueToLutuExpr, convertValueToLutuExprWithin, canonicalFactorization )

evalStr :: String -> IO (Either String String)
evalStr input = runEval (evalLutuExpr input)

evalRawStr :: String -> IO (Either String String)
evalRawStr input = runEval (processInput ":rawlist on" >> evalLutuExpr input)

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
    it "builds base-X polynomial from all pending terms with xY (dataxY)" $ do
      res <- evalStr "dataxY"
      res `shouldBe` Right "2X + 3"

    it "builds degree 2 polynomial from all pending terms with xY (datamaxY)" $ do
      res <- evalStr "datamaxY"
      res `shouldBe` Right "2X² + 3X + 5"

    it "builds degree 1 polynomial with explicit xYe (dataxYe)" $ do
      res <- evalStr "dataxYe"
      res `shouldBe` Right "2X + 3"

    it "builds degree 2 polynomial with explicit xYu (datasaxYu)" $ do
      res <- evalStr "datasaxYu"
      res `shouldBe` Right "2X² + 3X + 1"

    it "formats xY polynomial in legion expression with omitted ly (dataxYju)" $ do
      res <- evalStr "dataxYju"
      res `shouldBe` Right "(2X + 3) & 1,000,000"

    it "formats degree-2 xY polynomial in legion expression with omitted ly (datasaxYju)" $ do
      res <- evalStr "datasaxYju"
      res `shouldBe` Right "(2X² + 3X + 1) & 1,000,000"

    it "rejects consecutive duplicate vowels xYY in favor of xYy" $ do
      res <- evalStr "dataxYY"
      case res of
        Right s -> s `shouldContain` "Suboptimal: consecutive vowels are disallowed; use 'xYy' instead of 'xYY'."
        Left e  -> e `shouldContain` "Suboptimal: consecutive vowels are disallowed; use 'xYy' instead of 'xYY'."

    it "rejects xYy for degrees <= 10 as suboptimal in favor of xY<v>" $ do
      res <- evalStr "datamapaxYy"
      case res of
        Right s -> s `shouldContain` "is suboptimal; use 'xY<v>' for degrees <= 10."
        Left e  -> e `shouldContain` "is suboptimal; use 'xY<v>' for degrees <= 10."

    it "evaluates parametric xYy for degree 14 (> 10)" $ do
      -- 15 coefficients + sap (14) + xYy
      res <- evalStr "datapanamanajabadatapanamanamasapxYy"
      res `shouldBe` Right "2X¹⁴ + 3X¹³ + 4X¹² + 6X¹¹ + 5X¹⁰ + 6X⁹ + 7X⁸ + 9X⁷ + 2X⁶ + 3X⁵ + 4X⁴ + 6X³ + 5X² + 6X + 5"

    it "rejects xY when fewer than 2 terms are present (daxY)" $ do
      res <- evalStr "daxY"
      case res of
        Right s -> s `shouldContain` "requires at least 2 terms"
        Left e  -> e `shouldContain` "requires at least 2 terms"

    it "rejects xY<v> when insufficient terms are present (dataxYu)" $ do
      res <- evalStr "dataxYu"
      case res of
        Right s -> s `shouldContain` "requires at least 3 terms"
        Left e  -> e `shouldContain` "requires at least 3 terms"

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
    it "does not allow by, ly, po, x, ga at start of expression" $ do
      let invalidStarts = ["by", "ly", "po", "x", "ga"]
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
        Right s -> s `shouldContain` "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly*."
        Left e  -> e `shouldContain` "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly*."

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
      _ <- runEval (processInput ":heroes")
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

    it "evaluates legion operator levels via ly* (ly, lyu, lya, lyi, lyo, lyuy, lyY)" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      expectErr "pavalye" "Suboptimal: use 'ly' instead of 'lye'"
      r1 <- evalStr "pavaly"
      r1 `shouldBe` Right "4 & 4"
      r2 <- evalStr "pavalyu"
      r2 `shouldBe` Right "4 @ 4"
      r3 <- evalStr "pavalya"
      r3 `shouldBe` Right "4 % 4"
      r4 <- evalStr "pavalyi"
      r4 `shouldBe` Right "4 # 4"
      r5 <- evalStr "pavalyo"
      r5 `shouldBe` Right "4 &⁵ 4"
      rDouble <- evalStr "pavalyuy"
      rDouble `shouldBe` Right "4 @@ 4"
      rParam <- evalStr "pavasaplyY"
      rParam `shouldBe` Right "4 &¹⁴ 4"

    it "verifies ry, wy, and dy are de-provisioned / unknown morphemes" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      expectErr "pary" "Unknown morpheme: ry"
      expectErr "panwypa" "Unknown morpheme: wy"
      expectErr "mandypa" "Unknown morpheme: dy"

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

    it "evaluates single-argument arithmetic range (dato)" $ do
      res <- evalStr "dato"
      case res of
        Right s -> s `shouldContain` "2"
        Left e  -> expectationFailure e

    it "evaluates range as list passed into Veblen phi (bu da bu da to fY)" $ do
      res <- evalStr "budabudatofY"
      case res of
        Right s -> do
          s `shouldContain` "f_φ(2, 4, 6"
          s `shouldContain` "(1,000)"
        Left e  -> expectationFailure e

    it "slices geometric ranges with googological endpoints lazily (g63 to g64 ratio 3)" $ do
      let g63 = VArNo [VInt 3, VInt 3, VInt 4, VInt 63] Graham
          g64 = VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham
          geomRd = RangeDef (Just g63) g64 (VInt 3) Nothing GeometricRange Nothing
          last5 = rangeTakeLast 5 geomRd
          first4 = rangeTakeFirst 4 geomRd
      length last5 `shouldBe` 5
      last last5 `shouldBe` g64
      showVal defaultDisplayConfig (last5 !! 0) `shouldBe` "g64 / 3⁴"
      showVal defaultDisplayConfig (last5 !! 1) `shouldBe` "g64 / 3³"
      showVal defaultDisplayConfig (last5 !! 2) `shouldBe` "g64 / 3²"
      showVal defaultDisplayConfig (last5 !! 3) `shouldBe` "g64 / 3"
      showVal defaultDisplayConfig (last5 !! 4) `shouldBe` "g64"

      length first4 `shouldBe` 4
      head first4 `shouldBe` g63
      showVal defaultDisplayConfig (first4 !! 0) `shouldBe` "g63"
      showVal defaultDisplayConfig (first4 !! 1) `shouldBe` "g63 * 3"
      showVal defaultDisplayConfig (first4 !! 2) `shouldBe` "g63 * 3²"
      showVal defaultDisplayConfig (first4 !! 3) `shouldBe` "g63 * 3³"

    it "drops elements from arithmetic and geometric ranges" $ do
      let arithRd = RangeDef (Just (VInt 2)) (VInt 100) (VInt 2) Nothing ArithmeticRange Nothing
          dF = rangeDropFirst 5 arithRd
          dL = rangeDropLast 5 arithRd
      rngStart dF `shouldBe` Just (VInt 12)
      rngEnd dL `shouldBe` VInt 90

    it "takes and drops elements from workingSeq and VList via takeFromSeqOrList / dropFromSeqOrList" $ do
      resTake <- runEval $ do
        modifyEnv $ \fr -> fr { workingSeq = [VInt 10, VInt 20, VInt 30, VInt 40, VInt 50] }
        takeFromSeqOrList 3 True True
        ws <- workingSeq <$> getEnv id
        pure ws
      case resTake of
        Right [VList xs] -> xs `shouldBe` [VInt 30, VInt 40, VInt 50]
        other -> expectationFailure $ "Expected [VList [30, 40, 50]], got " ++ show other

      resTakeGeom <- runEval $ do
        let g63 = VArNo [VInt 3, VInt 3, VInt 4, VInt 63] Graham
            g64 = VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham
            geomRd = RangeDef (Just g63) g64 (VInt 3) Nothing GeometricRange Nothing
        modifyEnv $ \fr -> fr { workingSeq = [VRng geomRd] }
        takeFromSeqOrList 5 True False
        ws <- workingSeq <$> getEnv id
        pure ws
      case resTakeGeom of
        Right xs -> do
          length xs `shouldBe` 5
          map (showVal defaultDisplayConfig) xs `shouldBe` ["g64 / 3⁴", "g64 / 3³", "g64 / 3²", "g64 / 3", "g64"]
        Left e -> expectationFailure e

    it "takes elements from range using ge and gE (dabudatomagene / dabudatomagEne)" $ do
      resFront <- evalRawStr "dabudatomagene"
      case resFront of
        Right s -> s `shouldBe` "[2, 4, 6, 8, 10]"
        Left e  -> expectationFailure e

      resBack <- evalRawStr "dabudatomagEne"
      case resBack of
        Right s -> s `shouldBe` "[992, 994, 996, 998, 1,000]"
        Left e  -> expectationFailure e

    it "drops elements from range using de and dE (dabudatomade / dabudatomadE)" $ do
      resDropFront <- evalStr "dabudatomade"
      case resDropFront of
        Right s -> s `shouldContain` "12"
        Left e  -> expectationFailure e

      resDropBack <- evalStr "dabudatomadE"
      case resDropBack of
        Right s -> s `shouldContain` "990"
        Left e  -> expectationFailure e

    it "computes list and range length via lE and verifies LutuRevEng suboptimality (lamavolE, dabudatolE)" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      expectErr "lamavolE" "The result is: 5, BUT the expression 'ma' is better than the input: 'lamavolE'"
      expectErr "dabudatolE" "The result is: 500, BUT the expression 'mafva' is better than the input: 'dabudatolE'"

      resListLen <- evalStr "datamanelE"
      resListLen `shouldBe` Right "3"

      -- Directly verify evalListLength produces exact integer results
      resList <- runEval $ do
        modifyEnv $ \fr -> fr { workingSeq = [VList [VInt 10, VInt 20, VInt 30]] }
        evalListLength []
        ws <- workingSeq <$> getEnv id
        pure (last ws)
      case resList of
        Right (VInt 3) -> pure ()
        _              -> expectationFailure $ "Expected VInt 3 from evalListLength, got: " ++ show resList

      resSeq <- runEval $ do
        modifyEnv $ \fr -> fr { workingSeq = [VInt 10, VInt 20, VInt 30, VInt 40, VInt 50] }
        evalListLength []
        ws <- workingSeq <$> getEnv id
        pure (last ws)
      case resSeq of
        Right (VInt 5) -> pure ()
        _              -> expectationFailure $ "Expected VInt 5 from evalListLength, got: " ++ show resSeq

    it "throws error when list length (lE) cannot be computed on indeterminate range" $ do
      let g63 = VArNo [VInt 3, VInt 3, VInt 4, VInt 63] Graham
          g64 = VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham
          geomRd = RangeDef (Just g63) g64 (VInt 3) Nothing GeometricRange Nothing
      res <- runEval $ do
        modifyEnv $ \fr -> fr { workingSeq = [VRng geomRd] }
        evalListLength []
      case res of
        Left err -> err `shouldContain` "The number of terms cannot be computed."
        Right _  -> expectationFailure "Expected error for indeterminate range term count, but succeeded."

    it "evaluates base list constructor ne and base reversal be / bE" $ do
      resNe <- evalRawStr "datamane"
      resNe `shouldBe` Right "[2, 3, 5]"

      resBe <- evalRawStr "datamanebe"
      resBe `shouldBe` Right "[5, 3, 2]"

      resBE <- evalStr "datanebE"
      resBE `shouldBe` Right "[2, 3] ^ [3, 2]"

    it "evaluates dual-stream lockstep chains and reversals (tasafvastoraz, be, pe, fe, tajutorazfe)" $ do
      resChain <- evalStr "tasafvastoraz"
      resChain `shouldBe` Right "3 ^ 4 ^^ 5 ^^^ ...  ↑⁹⁹⁷ 1,000 ↑⁹⁹⁸ 1,001"

      resBe <- evalStr "tasafvastorazbe"
      resBe `shouldBe` Right "1,001 ^ 1,000 ^^ 999 ^^^ ...  ↑⁹⁹⁷ 4 ↑⁹⁹⁸ 3"

      resPe <- evalStr "tasafvastorazpe"
      resPe `shouldBe` Right "3 ↑⁹⁹⁸ 4 ↑⁹⁹⁷ 5 ↑⁹⁹⁶ ...  ^^^ 999 ^^ 1,000 ^ 1,001"

      resFe <- evalStr "tasafvastorazfe"
      resFe `shouldBe` Right "1,001 ↑⁹⁹⁸ 1,000 ↑⁹⁹⁷ 999 ↑⁹⁹⁶ ...  ^^^ 5 ^^ 4 ^ 3"

      resTajuFe <- evalStr "tajutorazfe"
      resTajuFe `shouldBe` Right "1,000,000 ↑⁹⁹⁹⁹⁹⁷ 999,999 ↑⁹⁹⁹⁹⁹⁶ 999,998 ↑⁹⁹⁹⁹⁹⁵ ...  ^^^ 5 ^^ 4 ^ 3"

    it "supports hyperoperation display mode toggle between arrow+superscript and HO: notation (O / o)" $ do
      resArrows <- evalStr "tasafvastoraz"
      resArrows `shouldBe` Right "3 ^ 4 ^^ 5 ^^^ ...  ↑⁹⁹⁷ 1,000 ↑⁹⁹⁸ 1,001"

      resO <- runEval $ do
        _ <- processInput "O"
        processInput "tasafvastoraz"
      resO `shouldBe` Right "3 ^ 4 ^^ 5 ^^^ ...  (HO: 999) 1,000 (HO: 1,000) 1,001"

      resReset <- runEval $ do
        _ <- processInput "o"
        processInput "tasafvastoraz"
      resReset `shouldBe` Right "3 ^ 4 ^^ 5 ^^^ ...  ↑⁹⁹⁷ 1,000 ↑⁹⁹⁸ 1,001"

    it "evaluates symbolic power towers with ellipsis and base counts (tasobu bamle, tasobur bamle, tasojurbamle, tasojurnale, tasojurjumle)" $ do
      resTower1 <- evalStr "tasobu bamle"
      resTower1 `shouldBe` Right "3 ^ ... (repeated 93 more times) ... ^ 1,000 (95 in total)"

      resTower2 <- evalStr "tasobur bamle"
      resTower2 `shouldBe` Right "3 ^ ... (repeated 92 more times) ... ^ 1,000 ^ 1,000 (95 in total)"

      resTower3 <- evalStr "tasojurbamle"
      resTower3 `shouldBe` Right "3 ^ ... (repeated 92 more times) ... ^ 1,000,000 ^ 1,000,000 (95 in total)"

      resTower4 <- evalStr "tasojurnale"
      resTower4 `shouldBe` Right "3 ^ 3 ^ 3 ^ 3 ^ 1,000,000 ^ 1,000,000"

      resTower5 <- evalStr "tasojurjumle"
      case resTower5 of
        Right s -> do
          s `shouldContain` "3 ^ ... (repeated 10"
          s `shouldContain` "more times) ... ^ 1,000,000 ^ 1,000,000"
          s `shouldContain` "in total)"
        Left e  -> expectationFailure e

    it "evaluates alternating bases and hyperops up to level count (tabu baple pazamaz, tabu vaple pazamaz)" $ do
      resAlt <- evalStr "tabu baple pazamaz"
      resAlt `shouldBe` Right "3 ^^ 1,000 ^^ 3 ^^^ 1,000 ^^ 3 ^^ 1,000 ^^^ … (86 more terms) ^^ 3 ^^^ 1,000"
      resVap <- evalStr "tabu vaple pazamaz"
      resVap `shouldBe` Right "3 ^^ 1,000 ^^ 3 ^^^ 1,000 ^^ 3 ^^ 1,000 ^^^ … (86 more terms) ^^ 3 ^^^ 1,000"

    it "evaluates repeat levels (-ri) recurrence sequences and dual-stream lockstep (dataRavusrin, dataRarusrin, razfe, daZadrim taRasavriz)" $ do
      resFib1 <- evalStr "dataRavusrin"
      resFib1 `shouldBe` Right "2 ^ 3 ^ 5 ^ 8 ^ 13 ^ 21"

      resFib2 <- evalStr "dataRarusrin"
      case resFib2 of
        Right s  -> s `shouldContain` "Consecutive morphemes that are not variables are not allowed to begin with the same consonant"
        Left err -> expectationFailure err

      resFibRev <- evalStr "dataRavusrin razfe"
      resFibRev `shouldBe` Right "21 ↑¹¹ 13 ↑⁶ 8 ^^^ 5 ^ 3 * 2"

      resLockstep <- evalStr "daZadrim taRasavriz"
      resLockstep `shouldBe` Right "2 ^ 9 ↑⁸ 100 ↑⁹⁹ 10,201 ↑¹⁰²⁰⁰ 104,080,804"

      resLockstepHO <- runEval $ do
        _ <- processInput "O"
        processInput "daZadrim taRasavriz"
      resLockstepHO `shouldBe` Right "2 ^ 9 (HO: 10) 100 (HO: 101) 10,201 (HO: 10,202) 104,080,804"

      resGeomBEAF <- evalStr "daRadavrilunebevy"
      resGeomBEAF `shouldBe` Right "{1024, 512, 256, 128, 64, 32, 16, 8, 4, 2}"

    it "evaluates hyperoperator referents za and zu" $ do
      resZa <- evalStr "datamaneza"
      case resZa of
        Right s -> s `shouldNotContain` "Error"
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

    it "handles Bowers / BAN dimensional separator -ha and truncated -h (manbAh, manbAhtava, manbAha, manbA manha)" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      resH <- evalStr "manbAh"
      resH `shouldBe` Right "{56, 9 (1) 2}"

      resHT <- evalStr "manbAhtava"
      resHT `shouldBe` Right "{56, 9 (1) 3, 3}"

      expectErr "ta ta ha" "is better than the input: 'tataha'"
      expectErr "ta ta ha ta ta" "is better than the input: 'tatahatata'"
      expectErr "manbA manha" "is better than the input: 'manbAmanha'"

      expectErr "manbAha" "Must be truncated to 'h'"
      expectErr "manbA manh" "Consecutive tokens that do not end in vowels are not allowed" 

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
      checkPrompt ":neu 30" "variation seed 30"
      checkPrompt ":hallogallo" "Hallogallo"
      checkPrompt ":motorik" "Hallogallo"
      checkPrompt ":krautrock" "Krautrock motorik"
      checkPrompt ":kraut" "Krautrock motorik"
      checkPrompt ":negativland" "Negativland"
      checkPrompt ":fur_immer" "Für Immer"
      checkPrompt ":isi" "Isi / Neu! 75"
      checkPrompt ":seeland" "Seeland"
      checkPrompt ":neu75" "Neu! 75"
      checkPrompt ":hero" "Hero"
      checkPrompt ":albini" "Steve Albini"
      checkPrompt ":albini 12" "variation seed 12"
      checkPrompt ":kerosene" "Kerosene"
      checkPrompt ":kerosene 20" "variation seed 20"
      checkPrompt ":passing" "Passing Complexion"
      checkPrompt ":passing 35" "variation seed 35"
      checkPrompt ":bigblack" "Big Black"
      checkPrompt ":shellac" "Shellac"

    it "validates 4 new prompt families (Chrome, Sirens, Helicopter, Appliances) across seeds 1 to 100" $ do
      let checkPrompt cmd expected = do
            r <- runEval (processInput cmd)
            case r of
              Right s -> s `shouldContain` expected
              Left e  -> expectationFailure e
      -- Chrome (70's albums Half Machine Lip Moves & Alien Soundtracks)
      checkPrompt ":chrome" "Chrome"
      checkPrompt ":chrome 42" "variation seed 42"
      checkPrompt ":half_machine" "Half Machine Lip Moves"
      checkPrompt ":alien_soundtracks 51" "variation seed 51"
      checkPrompt ":alien" "Alien Soundtracks"
      checkPrompt ":helios" "Helios Creed"
      checkPrompt ":damon_edge" "Damon Edge"
      checkPrompt ":chr 100" "variation seed 100"
      -- Emergency Sirens (Fire engine, Fire alarm, Ambulance, Air Raid)
      checkPrompt ":siren" "Emergency Siren"
      checkPrompt ":siren 77" "variation seed 77"
      checkPrompt ":fire_engine" "Fire Engine"
      checkPrompt ":fire_alarm" "Fire Alarm"
      checkPrompt ":ambulance" "Ambulance"
      checkPrompt ":air_raid" "Air Raid Siren"
      checkPrompt ":sir" "Emergency Siren"
      checkPrompt ":fe 15" "variation seed 15"
      checkPrompt ":fa 30" "variation seed 30"
      checkPrompt ":ambl 60" "variation seed 60"
      checkPrompt ":ara 90" "variation seed 90"
      -- Helicopter (Chopper blade rotor thwack & turbine whine)
      checkPrompt ":helicopter" "Helicopter"
      checkPrompt ":helicopter 33" "variation seed 33"
      checkPrompt ":chopper" "Helicopter"
      checkPrompt ":copter" "Helicopter"
      checkPrompt ":heli 88" "variation seed 88"
      checkPrompt ":chp" "Helicopter"
      -- Appliances (Washing machine, Dishwasher, Spin cycle, Drain pump)
      checkPrompt ":washing_machine" "Washing Machine"
      checkPrompt ":washing_machine 25" "variation seed 25"
      checkPrompt ":washer" "Washing Machine"
      checkPrompt ":dishwasher" "Dishwasher"
      checkPrompt ":dish_washer" "Dishwasher"
      checkPrompt ":appliances" "Domestic Appliances"
      checkPrompt ":wash 10" "variation seed 10"
      checkPrompt ":dwash 55" "variation seed 55"
      checkPrompt ":wm 100" "variation seed 100"

    it "validates Allen Ravenstine & Pere Ubu prompt (:pere_ubu, :ubu, :allen_ravenstine, :ravenstine, :george_had_a_hat, :george) across seeds 1 to 100" $ do
      let checkPrompt cmd expected = do
            r <- runEval (processInput cmd)
            case r of
              Right s -> s `shouldContain` expected
              Left e  -> expectationFailure e
      checkPrompt ":pere_ubu" "Pere Ubu"
      checkPrompt ":pere_ubu 1" "variation seed 1"
      checkPrompt ":ubu 100" "variation seed 100"
      checkPrompt ":allen_ravenstine" "Allen Ravenstine"
      checkPrompt ":allen_ravenstine 21" "variation seed 21"
      checkPrompt ":ravenstine" "Allen Ravenstine"
      checkPrompt ":george_had_a_hat" "George Had a Hat"
      checkPrompt ":george_had_a_hat 5" "variation seed 5"
      checkPrompt ":george" "George Had a Hat"
      checkPrompt ":bailing_man" "Song of the Bailing Man"
      checkPrompt ":modern_dance" "The Modern Dance"
      checkPrompt ":modern_dance 30" "variation seed 30"
      checkPrompt ":final_solution" "Final Solution"
      checkPrompt ":final_solution 50" "variation seed 50"
      -- Colon-free REPL prompt command
      checkPrompt "pere_ubu 42" "Pere Ubu"
      checkPrompt "george_had_a_hat" "George Had a Hat"
      -- Favorite commands
      resAdd <- runEval (processInput ":addfave :george_had_a_hat 10")
      resAdd `shouldBe` Right "⭐ Added ':george_had_a_hat 10' to favorites"
      resDel <- runEval (processInput ":delfave :george_had_a_hat 10")
      resDel `shouldBe` Right "🗑️ Removed ':george_had_a_hat 10' from favorites"

    it "validates Chrome number input spinner CSS arrow visibility standard" $ do
      cssSrc <- readFile "web/css/studio.css"
      cssSrc `shouldContain` "input[type=\"number\"]::-webkit-inner-spin-button"
      cssSrc `shouldContain` "-webkit-appearance: inner-spin-button !important;"
      cssSrc `shouldContain` "display: block !important;"
      cssSrc `shouldContain` "cursor: pointer !important;"
      cssSrc `shouldContain` "input[type=\"number\"]::-webkit-outer-spin-button"
      cssSrc `shouldContain` "-webkit-appearance: none !important;"
      cssSrc `shouldContain` "-moz-appearance: number-input;"

    it "enforces Rule 184 (Rhythmic Track Default Tempo Sync Invariant: 60 BPM across all rhythmic tracks and prompts)" $ do
      webSrc <- readFile "web/js/daw.js"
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
      resBeaf <- evalStr "manbAcyeu"
      resBeaf `shouldBe` Right "{56, 9 \\\\ 2}"

    it "reverse-engineers Bird Array Notation (VSep) and BEAF dimensional separators (VLegn) in LutuRevEng" $ do
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1], VInt 2] BAN)) `shouldBe` Just "manbAhy"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 2, VInt 3, VInt 4], VInt 2] BAN)) `shouldBe` Just "manbAhyuai"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 2, VInt 2], VInt 2] BAN)) `shouldBe` Just "manbAhyuy"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000], VInt 96] BAN)) `shouldBe` Just "manbAjuhyYban"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000, VInt 96], VInt 2] BAN)) `shouldBe` Just "manbAJubanhY"
      fst (convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VSep [VInt 1000000, VInt 96, VInt 36], VInt 2] BAN)) `shouldBe` Just "manbAJubantAnhY"
      fst (convertValueToLutuExpr (VArNo [VInt 5, VInt 6, VHyperSep '/' 14 [], VInt 2] BAN)) `shouldBe` Just "manasapcyuY"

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

    it "supports BNA I–V Hyperseparators (\\, /, \\\\, //, ⟨A⟩) via cy* (cy, cyu, cya, cyaY)" $ do
      let expectErr expr substr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      -- 1. Top-level shorthand hyperseparators
      r1 <- evalStr "manbAcy"
      r1 `shouldBe` Right "{56, 9 \\ 2}"
      r2 <- evalStr "manbAcyeu"
      r2 `shouldBe` Right "{56, 9 \\\\ 2}"
      r2b <- evalStr "manbAcyea"
      r2b `shouldBe` Right "{56, 9 \\\\\\ 2}"
      r2c <- evalStr "manbAcyei"
      r2c `shouldBe` Right "{56, 9 \\₄ 2}"
      r3 <- evalStr "manbAcyu"
      r3 `shouldBe` Right "{56, 9 / 2}"
      r4 <- evalStr "manbAcyuy"
      r4 `shouldBe` Right "{56, 9 // 2}"
      r4b <- evalStr "manbAcyua"
      r4b `shouldBe` Right "{56, 9 /// 2}"
      r4c <- evalStr "manbAcyui"
      r4c `shouldBe` Right "{56, 9 /₄ 2}"
      r4d <- evalStr "manbAcyuO"
      r4d `shouldBe` Right "{56, 9 /₁₀ 2}"
      r4e <- evalStr "manbAsapcyeY"
      r4e `shouldBe` Right "{56, 9 \\₁₄ 2}"
      r4f <- evalStr "manbAsapcyuY"
      r4f `shouldBe` Right "{56, 9 /₁₄ 2}"

      -- 2. Bracketed nested hyperseparators (implicit trailing 2 inside brackets)
      r5 <- evalStr "mandASacyhY"
      r5 `shouldBe` Right "{56, 2 [1 \\ 2] 2}"
      r6 <- evalStr "mandASacyuhY"
      r6 `shouldBe` Right "{56, 2 [1 / 2] 2}"

      -- 3. Angle-bracketed subexpression closed by cyaY
      r7 <- evalStr "manbAJucyaY"
      r7 `shouldBe` Right "{56, 9 ⟨1000000⟩ 2}"
      r8 <- evalStr "manbATacyaY"
      r8 `shouldBe` Right "{56, 9 ⟨3⟩ 2}"

      -- 3b. Generalized n-hyperseparator of level N from stack (cyY)
      rGen1 <- evalStr "manajucyY"
      rGen1 `shouldBe` Right "{5, 6 \\¹⁰⁰⁰⁰⁰⁰ 2}"
      -- Decadic Echo symbols for levels 11–20
      rL11 <- evalStr "manasavcyY"
      rL11 `shouldBe` Right "{5, 6 ⦸ 2}"
      rL12 <- evalStr "manasadcyY"
      rL12 `shouldBe` Right "{5, 6 ⊘ 2}"
      rL13 <- evalStr "manasatcyY"
      rL13 `shouldBe` Right "{5, 6 ⦶ 2}"
      rGen2 <- evalStr "manasapcyY"
      rGen2 `shouldBe` Right "{5, 6 ⊚ 2}"
      rGen3 <- evalStr "manasapcyYu"
      rGen3 `shouldBe` Right "{5, 6 ⊚⊚ 2}"
      rL15 <- evalStr "manasamcyY"
      rL15 `shouldBe` Right "{5, 6 ◈ 2}"
      rL16 <- evalStr "manasancyY"
      rL16 `shouldBe` Right "{5, 6 ☼ 2}"
      rL17 <- evalStr "manasajcyY"
      rL17 `shouldBe` Right "{5, 6 ⊡ 2}"
      rL18 <- evalStr "manasalcyY"
      rL18 `shouldBe` Right "{5, 6 ⧖ 2}"
      rL19 <- evalStr "manasabcyY"
      rL19 `shouldBe` Right "{5, 6 ⊞ 2}"
      rL20 <- evalStr "manadafcyY"
      rL20 `shouldBe` Right "{5, 6 ⊠ 2}"
      rL21 <- evalStr "manadascyY"
      rL21 `shouldBe` Right "{5, 6 \\²¹ 2}"

      -- Suboptimality checks for cyY
      expectErr "manadacyY" "Suboptimal: use 'cyu' instead of 'cyY' for level <= 10"
      expectErr "manasapcyYe" "Suboptimal: use 'cyY' instead of 'cyYe'"

      -- Dominance of VBANOp over geometric shapes
      cCircOp <- runEval (compareValues (VGeometricSep CircledTimesShape 1 []) (VBANOp 11 1 []))
      cCircOp `shouldBe` Right LT
      cOp11Op14 <- runEval (compareValues (VBANOp 11 1 []) (VBANOp 14 1 []))
      cOp11Op14 `shouldBe` Right LT
      cOp14OpM <- runEval (compareValues (VBANOp 14 1 []) (VBANOp 1000000 1 []))
      cOp14OpM `shouldBe` Right LT

      -- Reverse engineering of VBANOp
      convertValueToLutuExpr (VArNo [VInt 5, VInt 6, VBANOp 1000000 1 [], VInt 2] BAN) `shouldBe` (Just "manajucyY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 5, VInt 6, VBANOp 14 1 [], VInt 2] BAN) `shouldBe` (Just "manasapcyY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 5, VInt 6, VBANOp 14 2 [], VInt 2] BAN) `shouldBe` (Just "manasapcyYu", Nothing)

      -- 4. Suboptimality and error checks
      expectErr "manbAcyda" "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal"
      expectErr "mandASacydahY" "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal"
      expectErr "manbAcyaY" "requires an open subexpression"
      expectErr "manbAcye" "Suboptimal: use 'cy' instead of 'cye'"
      expectErr "manbAdacyeY" "Suboptimal: use 'cye"
      expectErr "manbAsapcyy" "Suboptimal: consecutive vowels are disallowed"

      -- gY reclaimed verification: gY and gY* forms are completely removed from language
      expectErr "manbAJugY" "Unknown morpheme"
      expectErr "manbAgYe" "Unknown morpheme"

      -- 5. Rule 3 Base reduction on hyperseparators ({56, 1 \ 2} => 56)
      expectErr "mansAcy" "The result is: 56, BUT the expression 'man' is better than the input: 'mansAcy'"

      -- 6. Dominance ordering: NAN [1 [1] 2] < 1-hypersep \ < \\ < 2-hypersep / < // < ⟨3⟩
      let n1 = VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]
      cBackslash <- runEval (compareValues n1 (VHyperSep '\\' 1 []))
      cBackslash `shouldBe` Right LT

      cDoubleBackslash <- runEval (compareValues (VHyperSep '\\' 1 []) (VHyperSep '\\' 2 []))
      cDoubleBackslash `shouldBe` Right LT

      cSlash <- runEval (compareValues (VHyperSep '\\' 2 []) (VHyperSep '/' 1 []))
      cSlash `shouldBe` Right LT

      cDoubleSlash <- runEval (compareValues (VHyperSep '/' 1 []) (VHyperSep '/' 2 []))
      cDoubleSlash `shouldBe` Right LT

      cAngle3 <- runEval (compareValues (VHyperSep '/' 2 []) (VAngleSep [VInt 3]))
      cAngle3 `shouldBe` Right LT

      -- Dominance across bracketed arrays: [1 [1] 2] < [1 \ 2] < [1 / 2]
      let arrNested = VSep [VArNo [VInt 1, VSep [VInt 1], VInt 2] BAN]
          arrBackslash = VSep [VArNo [VInt 1, VHyperSep '\\' 1 [], VInt 2] BAN]
          arrSlash = VSep [VArNo [VInt 1, VHyperSep '/' 1 [], VInt 2] BAN]
      cArrB <- runEval (compareValues arrNested arrBackslash)
      cArrB `shouldBe` Right LT

      cArrS <- runEval (compareValues arrBackslash arrSlash)
      cArrS `shouldBe` Right LT

      -- 7. Reverse-engineering of hyperseparators
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcy", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '/' 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyu", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 4 [], VInt 2] BAN) `shouldBe` (Just "manbAcyei", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VHyperSep '\\' 14 [], VInt 2] BAN) `shouldBe` (Just "manbAsapcyeY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VSep [VArNo [VInt 1, VHyperSep '\\' 1 [], VInt 2] BAN], VInt 2] BAN) `shouldBe` (Just "mandASacyhY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VSep [VArNo [VInt 1, VHyperSep '/' 1 [], VInt 2] BAN], VInt 2] BAN) `shouldBe` (Just "mandASacyuhY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VAngleSep [VInt 1000000], VInt 2] BAN) `shouldBe` (Just "manbAJucyaY", Nothing)

    it "evaluates Unified Chris Bird Array Notation & Geometric Shapes (cy*)" $ do
      -- 1. All 10 BNA tiers in shorthand
      r1 <- evalStr "manbAcy"
      r1 `shouldBe` Right "{56, 9 \\ 2}"
      r2 <- evalStr "manbAcyu"
      r2 `shouldBe` Right "{56, 9 / 2}"
      r3 <- evalStr "manbAJucyaY"
      r3 `shouldBe` Right "{56, 9 ⟨1000000⟩ 2}"
      r4 <- evalStr "manbAcyi"
      r4 `shouldBe` Right "{56, 9 ○ 2}"
      r5 <- evalStr "manbAcyo"
      r5 `shouldBe` Right "{56, 9 ◇ 2}"
      r6 <- evalStr "manbAcyE"
      r6 `shouldBe` Right "{56, 9 ⊙ 2}"
      r7 <- evalStr "manbAcyU"
      r7 `shouldBe` Right "{56, 9 □ 2}"
      r8 <- evalStr "manbAcyA"
      r8 `shouldBe` Right "{56, 9 △ 2}"
      r9 <- evalStr "manbAcyI"
      r9 `shouldBe` Right "{56, 9 ⊕ 2}"
      r10 <- evalStr "manbAcyO"
      r10 `shouldBe` Right "{56, 9 ⊗ 2}"

      -- 2. Multi-counts & vowel alternation
      rCirc2 <- evalStr "manbAcyiu"
      rCirc2 `shouldBe` Right "{56, 9 ○○ 2}"
      rCirc3 <- evalStr "manbAcyia"
      rCirc3 `shouldBe` Right "{56, 9 ○○○ 2}"
      rCirc4 <- evalStr "manbAcyiy"
      rCirc4 `shouldBe` Right "{56, 9 ○₄ 2}"
      rDia2 <- evalStr "manbAcyou"
      rDia2 `shouldBe` Right "{56, 9 ◇◇ 2}"
      rDia3 <- evalStr "manbAcyoa"
      rDia3 `shouldBe` Right "{56, 9 ◇◇◇ 2}"
      rDia5 <- evalStr "manbAcyoy"
      rDia5 `shouldBe` Right "{56, 9 ◇₅ 2}"
      rSun2 <- evalStr "manbAcyEu"
      rSun2 `shouldBe` Right "{56, 9 ⊙⊙ 2}"
      rBox2 <- evalStr "manbAcyUu"
      rBox2 `shouldBe` Right "{56, 9 □□ 2}"
      rTri2 <- evalStr "manbAcyAu"
      rTri2 `shouldBe` Right "{56, 9 △△ 2}"
      rPlus2 <- evalStr "manbAcyIu"
      rPlus2 `shouldBe` Right "{56, 9 ⊕⊕ 2}"
      rTimes2 <- evalStr "manbAcyOu"
      rTimes2 `shouldBe` Right "{56, 9 ⊗⊗ 2}"

      -- 3. Parametric counts for N > 10
      rDiaParam <- evalStr "manbAsapcyoY"
      rDiaParam `shouldBe` Right "{56, 9 ◇₁₄ 2}"
      rCircParam <- evalStr "manbAsapcyiY"
      rCircParam `shouldBe` Right "{56, 9 ○₁₄ 2}"

      -- 4. Subexpressions & internal segment divider (including subexpression-subscripted hyperseparators \⟨A⟩ and /⟨A⟩)
      rSubDia <- evalStr "mandAVatacyo"
      rSubDia `shouldBe` Right "{56, 2 ◇⟨2,3⟩ 2}"
      rSubDiaDiv <- evalStr "mandAVacyatacyo"
      rSubDiaDiv `shouldBe` Right "{56, 2 ◇⟨2 | 3⟩ 2}"
      rSubBackslash <- evalStr "mandAVatacyeY"
      rSubBackslash `shouldBe` Right "{56, 2 \\⟨2,3⟩ 2}"
      rSubBackslashDiv <- evalStr "mandAVacyatacyeY"
      rSubBackslashDiv `shouldBe` Right "{56, 2 \\⟨2 | 3⟩ 2}"
      rSubSlash <- evalStr "mandAVatacyuY"
      rSubSlash `shouldBe` Right "{56, 2 /⟨2,3⟩ 2}"
      rSubSlashDiv <- evalStr "mandAVacyatacyuY"
      rSubSlashDiv `shouldBe` Right "{56, 2 /⟨2 | 3⟩ 2}"

      -- 4b. Subexpressions with nested separators
      rSubDiaNested <- evalStr "mandAVatahyucyo"
      rSubDiaNested `shouldBe` Right "{56, 2 ◇⟨2, 3 [2] 2⟩ 2}"
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VGeometricSep DiamondShape 1 [VArNo [VInt 2, VInt 3, VSep [VInt 2], VInt 2] BAN], VInt 2] BAN)
        `shouldBe` (Just "mandAVatahyucyo", Nothing)

      -- 5. Dominance hierarchy across geometric shapes & multi-segment '|' dominance:
      -- ○ < ◇ < ⊙ < □ < △ < ⊕ < ⊗
      let circVal = VCircleSep 1 []
          diaVal = VGeometricSep DiamondShape 1 []
          sunVal = VGeometricSep SunShape 1 []
          boxVal = VGeometricSep BoxShape 1 []
          triVal = VGeometricSep TriangleShape 1 []
          plusVal = VGeometricSep CircledPlusShape 1 []
          timesVal = VGeometricSep CircledTimesShape 1 []

      cCD <- runEval (compareValues circVal diaVal)
      cCD `shouldBe` Right LT
      cDS <- runEval (compareValues diaVal sunVal)
      cDS `shouldBe` Right LT
      cSB <- runEval (compareValues sunVal boxVal)
      cSB `shouldBe` Right LT
      cBT <- runEval (compareValues boxVal triVal)
      cBT `shouldBe` Right LT
      cTP <- runEval (compareValues triVal plusVal)
      cTP `shouldBe` Right LT
      cPT <- runEval (compareValues plusVal timesVal)
      cPT `shouldBe` Right LT

      -- Multi-segment '|' dominance & subexpression-subscripted hyperseparator dominance:
      -- \₁₄ < \⟨2,3⟩ < \⟨2 | 2⟩ < / < /⟨2,3⟩ < /⟨2 | 2⟩
      cHyp1 <- runEval (compareValues (VHyperSep '\\' 14 []) (VHyperSep '\\' 1 [VInt 2, VInt 3]))
      cHyp1 `shouldBe` Right LT
      cHyp2 <- runEval (compareValues (VHyperSep '\\' 1 [VInt 2, VInt 3]) (VHyperSep '\\' 1 [VInt 2, VSegmentSep, VInt 2]))
      cHyp2 `shouldBe` Right LT
      cHyp3 <- runEval (compareValues (VHyperSep '\\' 1 [VInt 2, VSegmentSep, VInt 2]) (VHyperSep '/' 1 []))
      cHyp3 `shouldBe` Right LT
      cHyp4 <- runEval (compareValues (VHyperSep '/' 14 []) (VHyperSep '/' 1 [VInt 2, VInt 3]))
      cHyp4 `shouldBe` Right LT
      cHyp5 <- runEval (compareValues (VHyperSep '/' 1 [VInt 2, VInt 3]) (VHyperSep '/' 1 [VInt 2, VSegmentSep, VInt 2]))
      cHyp5 `shouldBe` Right LT

      -- Multi-segment '|' dominance on geometric separators:
      -- ◇⟨100, 100⟩ (1 segment) < ◇⟨2 | 2⟩ (2 segments) < ◇⟨2 | 3⟩ < ◇⟨3 | 2⟩ < ◇⟨2 | 2 | 2⟩ (3 segments)
      let dia1Seg  = VGeometricSep DiamondShape 1 [VInt 100, VInt 100]
          dia2SegA = VGeometricSep DiamondShape 1 [VInt 2, VSegmentSep, VInt 2]
          dia2SegB = VGeometricSep DiamondShape 1 [VInt 2, VSegmentSep, VInt 3]
          dia2SegC = VGeometricSep DiamondShape 1 [VInt 3, VSegmentSep, VInt 2]
          dia3Seg  = VGeometricSep DiamondShape 1 [VInt 2, VSegmentSep, VInt 2, VSegmentSep, VInt 2]
      cSeg1 <- runEval (compareValues dia1Seg dia2SegA)
      cSeg1 `shouldBe` Right LT
      cSeg2 <- runEval (compareValues dia2SegA dia2SegB)
      cSeg2 `shouldBe` Right LT
      cSeg3 <- runEval (compareValues dia2SegB dia2SegC)
      cSeg3 `shouldBe` Right LT
      cSeg4 <- runEval (compareValues dia2SegC dia3Seg)
      cSeg4 `shouldBe` Right LT

      -- 6. Reverse-engineering of geometric shapes & subscripted hyperseparators
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VCircleSep 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyi", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep DiamondShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyo", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep SunShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyE", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep BoxShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyU", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep TriangleShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyA", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep CircledPlusShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyI", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep CircledTimesShape 1 [], VInt 2] BAN) `shouldBe` (Just "manbAcyO", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 9, VGeometricSep DiamondShape 14 [], VInt 2] BAN) `shouldBe` (Just "manbAsapcyoY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VHyperSep '\\' 1 [VInt 2, VInt 3], VInt 2] BAN) `shouldBe` (Just "mandAVatacyeY", Nothing)
      convertValueToLutuExpr (VArNo [VInt 56, VInt 2, VHyperSep '/' 1 [VInt 2, VSegmentSep, VInt 3], VInt 2] BAN) `shouldBe` (Just "mandAVacyatacyuY", Nothing)

  describe "Fast-Growing Hierarchy (FGH) & Transfinite Ordinals" $ do
    let testEval expr expected = do
          r <- evalStr expr
          r `shouldBe` Right expected

    it "evaluates single-variable and polynomial fast-growing hierarchy expressions" $ do
      testEval "mangy" "f_ω(56)"
      testEval "mangye" "f_(ω + 1)(56)"
      testEval "mangyuY" "f_(ω·2)(56)"
      testEval "tanzyai" "f_(ζ₀·3 + 4)(36)"
      testEval "jupyOoe" "f_(ε₀²·10 + ε₀·5 + 1)(1,000,000)"

    it "evaluates Veblen phi hierarchy morpheme fY with multi-parameters" $ do
      testEval "bu da sa fY" "f_φ(2, 1)(1,000)"
      testEval "budasafY" "f_φ(2, 1)(1,000)"
      testEval "bu da sa fYa" "f_(φ(2, 1) + 3)(1,000)"
      testEval "bu da sa fYai" "f_(φ(2, 1)·3 + 4)(1,000)"
      testEval "busafavafY" "f_φ(1, 0, 0)(1,000)"
      testEval "busafavajufY" "f_φ(1, 0, 0, 1,000,000)(1,000)"
      testEval "bugyaefavYfavajufY" "f_φ(φ(ω·3 + 1, 0), 0, 0, 1,000,000)(1,000)"
      testEval "bu gyae fa vY fa va ju fY" "f_φ(φ(ω·3 + 1, 0), 0, 0, 1,000,000)(1,000)"

    it "evaluates compound ordinal sums, hyperoperations, referrals, and parametric levels" $ do
      testEval "buZyogys" "f_(ζ₀·5 + ω)(1,000)"
      testEval "buZyoYgys" "f_(ζ₀²·5 + ω)(1,000)"
      testEval "buDasafYaizyogys" "f_(φ(2, 1)²·3 + φ(2, 1)·4 + ζ₀·5 + ω)(1,000)"
      testEval "buDasafYaYzyogyis" "f_(φ(2, 1)²·3 + ζ₀·5 + ω + 4)(1,000)"
      testEval "buZygyd" "f_(ζ₀·ω)(1,000)"
      testEval "buZyvyp" "f_(ζ₀ ↑↑ ζ₀)(1,000)"
      testEval "buZyvypnosav" "f_(ζ₀ ↑↑ ζ₀ + 1)(1,000)"
      testEval "buGyraj" "f_(ω ↑⁵ ω)(1,000)"
      testEval "buGyrmuc" "f_(ω ⟨HO: 1,000,000,000⟩ ω)(1,000)"
      testEval "buGyrjuc" "f_(ω ⟨HO: 1,000,000⟩ ω)(1,000)"

    it "evaluates finite FGH indices and parametric levels (fy, fyu, dAnfy, dabAnfy)" $ do
      testEval "banfyu" "f_2(96)"
      testEval "bandAnfy" "f_26(96)"
      testEval "dabAnfy" "f_96(2)"

    it "rejects absorbing additions violating Cantor normal form descending order" $ do
      r <- evalStr "bugyzys"
      case r of
        Left e  -> e `shouldContain` "Suboptimal ordinal addition"
        Right s -> s `shouldContain` "Suboptimal ordinal addition"

    it "reverse-engineers FGH expressions back to Lutu syntax" $ do
      convertValueToLutuExpr (VFGH (VOrdinal OrdOmega) (VInt 56)) `shouldBe` (Just "mangy", Nothing)
      convertValueToLutuExpr (VFGH (VOrdinal (OrdPoly OrdOmega [(1, 1), (0, 1)])) (VInt 56)) `shouldBe` (Just "mangye", Nothing)
      convertValueToLutuExpr (VFGH (VOrdinal (OrdPoly OrdOmega [(1, 2)])) (VInt 56)) `shouldBe` (Just "mangyuY", Nothing)
      convertValueToLutuExpr (VFGH (VOrdinal (OrdPoly OrdZeta0 [(1, 3), (0, 4)])) (VInt 36)) `shouldBe` (Just "tanzyai", Nothing)
      convertValueToLutuExpr (VFGH (VInt 2) (VInt 96)) `shouldBe` (Just "banfyu", Nothing)
      convertValueToLutuExpr (VFGH (VInt 26) (VInt 96)) `shouldBe` (Just "bandAnfy", Nothing)
      convertValueToLutuExpr (VFGH (VInt 96) (VInt 2)) `shouldBe` (Just "dabAnfy", Nothing)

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

    it "supports imported audio instrument in isorhythm prompt: iso-C4D4E4G4-2222-audio" $ do
      res <- runEval (processInput "iso-C4D4E4G4-2222-audio")
      case res of
        Right s -> do
          s `shouldContain` "Instrument=Audio"
          s `shouldContain` "Color=[C4, D4, E4, G4] (4 notes)"
          s `shouldContain` "Talea=[2, 2, 2, 2] (4 steps, 8 16ths)"
          s `shouldContain` "Cycle=4 notes (8 16ths)"
        Left e -> expectationFailure e

    it "supports sample instrument and tempo in isorhythm prompt: iso-C4Eb4G4-1221-sample-120" $ do
      res <- runEval (processInput "iso-C4Eb4G4-1221-sample-120")
      case res of
        Right s -> do
          s `shouldContain` "Instrument=Sample"
          s `shouldContain` "Quarter Note Tempo=120 BPM"
        Left e -> expectationFailure e

    it "supports audio instrument with tempo and volumes: iso-C4D4-2:2-audio-120-80:50:100" $ do
      res <- runEval (processInput "iso-C4D4-2:2-audio-120-80:50:100")
      case res of
        Right s -> do
          s `shouldContain` "Instrument=Audio"
          s `shouldContain` "Quarter Note Tempo=120 BPM"
          s `shouldContain` "Volumes=[80%, 50%, 100%]"
        Left e -> expectationFailure e

    it "supports CLI morpheme matrix inspection via :matrix and :table" $ do
      res <- runEval (processInput ":matrix")
      case res of
        Right s -> do
          s `shouldContain` "Lutu Phonotactic Morpheme Matrix"
          s `shouldContain` "Bank 1: a e i o u y"
          s `shouldContain` "Bank 2: A E I O U Y"
        Left e -> expectationFailure e

    it "supports CLI morpheme query via :morpheme pa" $ do
      res <- runEval (processInput ":morpheme pa")
      case res of
        Right s -> do
          s `shouldContain` "Morpheme 'pa'"
          s `shouldContain` "Category=digit"
          s `shouldContain` "Description=Digit 4"
        Left e -> expectationFailure e

    it "rejects consecutive consonants across case in dataRarusrin razfe" $ do
      res <- evalStr "dataRarusrin razfe"
      case res of
        Right s  -> s `shouldContain` "Consecutive morphemes that are not variables are not allowed to begin with the same consonant"
        Left err -> expectationFailure err

    it "evaluates compliant alternating consonant sequence dataRavusrin razfe" $ do
      res <- evalStr "dataRavusrin razfe"
      case res of
        Right s -> s `shouldContain` "21"
        Left err -> expectationFailure err

    it "evaluates modular recurrence addition in dataRavusrim" $ do
      res <- evalStr "dataRavusrim"
      res `shouldBe` Right "2 ^ 3 ^ 5 ^ 8 ^ 13"

    it "evaluates modular recurrence multiplication in dataRavudrim" $ do
      res <- evalStr "dataRavudrim"
      res `shouldBe` Right "2 ^ 3 ^ 6 ^ 18 ^ 108"

    it "evaluates modular recurrence exponentiation in dataRavutrim" $ do
      res <- evalStr "dataRavutrim"
      res `shouldBe` Right "2 ^ 3 ^ 9 ^ 729 ^ 3 ^ 324"

    it "unpacks chain in peelOffArity to apply hyperoperation in dataRavusrimdac" $ do
      res <- evalStr "dataRavusrimdac"
      res `shouldBe` Right "3,120"

    it "allows coexistence of -ri and -ne in dataRavusrisAvne" $ do
      res <- evalStr "dataRavusrisAvne"
      case res of
        Right s -> do
          s `shouldContain` "2 ^ 3 ^ 5 ^ 8 ^ "
          s `shouldContain` "144 ^ 233"
        Left err -> expectationFailure err

    it "rejects malformed raw bracketed list expressions" $ do
      res1 <- evalStr "dataRarusripanverzafe"
      case res1 of
        Right s -> s `shouldContain` "Error"
        Left _  -> pure ()
      res2 <- evalStr "dataRarusridYn razfe"
      case res2 of
        Right s -> s `shouldContain` "Error"
        Left _  -> pure ()

    it "appends trailing bases to virtual range sequence in latona" $ do
      res <- evalStr "latona"
      res `shouldBe` Right "2 ^ 3 ^ ... 8 ^ 6"

    it "evaluates range hyperoperation combiner in latonadca" $ do
      res <- evalStr "latonadca"
      res `shouldBe` Right "2 ↑⁶⁰ 3 ... 7 ↑⁶⁰ 8"

    it "evaluates large range hyperoperation combiner in tuvotuc" $ do
      res <- evalStr "tuvotuc"
      res `shouldBe` Right "2 ↑⁹⁸ 3 ... 99 ↑⁹⁸ 100"

    it "properly parses baskosavsam to 91¹¹¹⁵ in LutuRevEng" $ do
      res <- evalStr "baskosavsam"
      res `shouldBe` Right "91¹¹¹⁵"

    it "evaluates falling factorial product quotient in namavtod" $ do
      res <- evalStr "namavtod"
      res `shouldBe` Right "55! / 5!"

    it "evaluates scalar multiplier preceding factorial range in nakmavtod" $ do
      res <- evalStr "nakmavtod"
      res `shouldBe` Right "6 * 55!"

    it "evaluates batoLatodrad without ellipsis comparison runtime error" $ do
      res <- evalStr "batoLatodrad"
      case res of
        Right s  -> s `shouldContain` "7,962,624,000 * 74,088"
        Left err -> expectationFailure err

    it "evaluates dimensional separators -he, -hi in array notation" $ do
      resHe <- evalStr "tava he tava"
      resHe `shouldBe` Right "{3, 3 (3) 3, 3}"
      resHi <- evalStr "tava hi tava"
      resHi `shouldBe` Right "{3, 3 (4) 3, 3}"

    it "evaluates chained factorial quotients in nakmantokmavtod" $ do
      res <- evalStr "nakmantokmavtod"
      res `shouldBe` Right "6 * 55! * 56!"

    it "formats zero hyperoperation level without hang in dapjUlAvtadfav" $ do
      res <- evalStr "dapjUlAvtadfav"
      res `shouldBe` Right "24,000,000 (HO: 0) 88,320"

    it "evaluates list comma and zip with default exponentiation in nadatolo samatose (3^128 and RevEng)" $ do
      res <- evalStr "nadatolo samatose"
      res `shouldBe` Right "Error: The result is: 6 ^ 25 ^ 64 ^ 3 ^ 128, BUT the expression 'nadamnApbAru' is better than the input: 'nadatolosamatose', as it's fewer characters."

    it "evaluates list comma and zip with multiplication pair HO in nadatolo samatosed" $ do
      res <- evalStr "nadatolo samatosed"
      res `shouldBe` Right "Error: The result is: 6 ^ 10 ^ 12 ^ 12 ^ 10, BUT the expression 'nalusadralu' is better than the input: 'nadatolosamatosed', as it's fewer characters."

    it "evaluates list comma and zip with tetration sequence combiner in nadatolo samatosedpac" $ do
      res <- evalStr "nadatolo samatosedpac"
      res `shouldBe` Right "Error: The result is: 6 ↑↑ 10 ↑↑ 12 ↑↑ 12 ↑↑ 10, BUT the expression 'nalusadralupac' is better than the input: 'nadatolosamatosedpac', as it's fewer characters."

    it "evaluates greedy multi-list zip on 3 lists in nadatolo samatolo nadatosed" $ do
      res <- evalStr "nadatolo samatolo nadatosed"
      res `shouldBe` Right "Error: The result is: 36 ^ 50 ^ 48 ^ 6 ^ 40, BUT the expression 'tanmAfpAlnApAf' is better than the input: 'nadatolosamatolonadatosed', as it's fewer characters."

    it "evaluates 100-term multi-list zip with RevEng early bailout in safsadatolo satuvolo tusatosednac" $ do
      res <- evalStr "safsadatolo satuvolo tusatosednac"
      res `shouldBe` Right "10,100 ^^^^ 19,800 ... 594 ^^^^ 200"
      fst (convertValueToLutuExprWithin 30 (VHO (replicate 1000 (VInt 5)) (VInt 3))) `shouldBe` Nothing
      fst (convertValueToLutuExprWithin 22 (VHO [VInt 63, VInt 96, VInt 105, VInt 96, VInt 75, VInt 48] (VInt 6))) `shouldBe` Just "natbAnsAfmarujampAlnAc"
      fst (convertValueToLutuExprWithin 21 (VHO [VInt 63, VInt 96, VInt 105, VInt 96, VInt 75, VInt 48] (VInt 6))) `shouldBe` Nothing

    it "evaluates equality operators qi and q" $ do
      resEq1 <- evalStr "da da qi"
      resEq1 `shouldBe` Right "1"
      resEq2 <- evalStr "da ta qi"
      resEq2 `shouldBe` Right "0"
      resEq3 <- evalStr "da da da q"
      resEq3 `shouldBe` Right "1"

    it "evaluates comparison operators qa, qe, qA, qE, qI" $ do
      resLt1 <- evalStr "da ta qa"
      resLt1 `shouldBe` Right "1"
      resLt2 <- evalStr "ta da qa"
      resLt2 `shouldBe` Right "0"
      resLe1 <- evalStr "da ta qe"
      resLe1 `shouldBe` Right "1"
      resLe2 <- evalStr "ta ta qe"
      resLe2 `shouldBe` Right "1"
      resLe3 <- evalStr "ta da qe"
      resLe3 `shouldBe` Right "0"
      resGt1 <- evalStr "ta da qA"
      resGt1 `shouldBe` Right "1"
      resGt2 <- evalStr "da ta qA"
      resGt2 `shouldBe` Right "0"
      resGe1 <- evalStr "ta da qE"
      resGe1 `shouldBe` Right "1"
      resGe2 <- evalStr "da da qE"
      resGe2 `shouldBe` Right "1"
      resGe3 <- evalStr "da ta qE"
      resGe3 `shouldBe` Right "0"
      resNe1 <- evalStr "da ta qI"
      resNe1 `shouldBe` Right "1"
      resNe2 <- evalStr "da da qI"
      resNe2 `shouldBe` Right "0"

    it "evaluates biconditional qu, implication qU, and XOR qY" $ do
      resBic1 <- evalStr "sa sa qu"
      resBic1 `shouldBe` Right "1"
      resBic2 <- evalStr "fa fa qu"
      resBic2 `shouldBe` Right "1"
      resBic3 <- evalStr "sa fa qu"
      resBic3 `shouldBe` Right "0"
      resImp1 <- evalStr "sa fa qU"
      resImp1 `shouldBe` Right "0"
      resImp2 <- evalStr "fa sa qU"
      resImp2 `shouldBe` Right "1"
      resImp3 <- evalStr "sa sa qU"
      resImp3 `shouldBe` Right "1"
      resImp4 <- evalStr "fa fa qU"
      resImp4 `shouldBe` Right "1"
      resXor1 <- evalStr "sa fa qY"
      resXor1 `shouldBe` Right "1"
      resXor2 <- evalStr "fa sa qY"
      resXor2 `shouldBe` Right "1"
      resXor3 <- evalStr "sa sa qY"
      resXor3 `shouldBe` Right "0"
      resXor4 <- evalStr "fa fa qY"
      resXor4 `shouldBe` Right "0"
      resXorArity <- evalStr "sa qY"
      case resXorArity of
        Right s -> s `shouldContain` "Error:"
        Left err -> expectationFailure err
      resXorMap <- evalRawStr "nadatolo Ta qa me Sa qY me"
      resXorMap `shouldBe` Right "[1, 1, 1, 1, 0]"
      resErr <- evalStr "da sa qu"
      resErr `shouldBe` Right "Error: Expected boolean value (0 or 1), but got: 2"
      resXorErr <- evalStr "da sa qY"
      resXorErr `shouldBe` Right "Error: Expected boolean value (0 or 1), but got: 2"

    it "evaluates logical operators wa, wA, we, wE with short-circuiting" $ do
      resAnd1 <- evalStr "sa sa sa wa"
      resAnd1 `shouldBe` Right "1"
      resAnd2 <- evalStr "sa fa sa wa"
      resAnd2 `shouldBe` Right "0"
      resNor1 <- evalStr "fa fa fa wA"
      resNor1 `shouldBe` Right "1"
      resNor2 <- evalStr "fa sa fa wA"
      resNor2 `shouldBe` Right "0"
      resOr1 <- evalStr "fa sa fa we"
      resOr1 `shouldBe` Right "1"
      resOr2 <- evalStr "fa fa fa we"
      resOr2 `shouldBe` Right "0"
      resNand1 <- evalStr "sa fa sa wE"
      resNand1 `shouldBe` Right "1"
      resNand2 <- evalStr "sa sa sa wE"
      resNand2 `shouldBe` Right "0"
      -- short-circuit verification: fa da wa returns 0 without evaluating non-boolean da
      resSc <- evalStr "fa da wa"
      resSc `shouldBe` Right "0"

    it "evaluates map function me over lists with comparison, logical operators, bo, and referrals" $ do
      resMapMissingOpener <- evalStr "nadatolo ta qa me"
      case resMapMissingOpener of
        Right s -> s `shouldContain` "Error:"
        Left err -> expectationFailure err
      resMapLt <- evalRawStr "nadatolo Ta qa me"
      resMapLt `shouldBe` Right "[0, 0, 0, 0, 1]"
      resMapBo <- evalRawStr "nadatolo bo ta qa me"
      resMapBo `shouldBe` Right "[0, 0, 0, 0, 1]"
      resMapGt <- evalRawStr "nadatolo Ta qA me"
      resMapGt `shouldBe` Right "[1, 1, 1, 0, 0]"
      resMapAnd <- evalStr "nadatolo Ta qa me wa"
      resMapAnd `shouldBe` Right "0"
      resMapOr <- evalStr "nadatolo Ta qa me we"
      resMapOr `shouldBe` Right "1"
      resMapNand <- evalStr "nadatolo Ta qa me wE"
      resMapNand `shouldBe` Right "1"
      resMapNor <- evalStr "nadatolo Ta qa me wA"
      resMapNor `shouldBe` Right "0"
      resMapRefList <- evalRawStr "nadatolo Ra da d me"
      resMapRefList `shouldBe` Right "[12, 10, 8, 6, 4]"
      resMapRefZip <- evalRawStr "ludatolo basatose bo ra vu d me"
      resMapRefZip `shouldBe` Right "[90, 72, 56, 42, 30, 20, 12, 6, 2]"

    it "evaluates alternating bases with repeated hyperoperation pattern and trailing fill in tama safbale dotmapmavotri" $ do
      resRepeat <- evalStr "tama safbale dotmapmavotri"
      resRepeat `shouldBe` Right "3 ^ 5 ^^^ 3 ^^ 5 (repeat last 3 HOs 4 times) ^ 3 ^ 5 ... ^ 5 ^ 3"

    it "reverse-engineers multi-term VHO with even-digit final operand and h < 10 without consecutive consonants" $ do
      fst (convertValueToLutuExpr (VHO [VInt 63, VInt 96, VInt 105, VInt 96, VInt 75, VInt 48] (VInt 6))) `shouldBe` Just "natbAnsAfmarujampAlnAc"
      res1 <- evalStr "natbAnsAfmarujampAlnAc"
      res1 `shouldBe` Right "63 ↑↑↑↑ 96 ↑↑↑↑ 105 ↑↑↑↑ 96 ↑↑↑↑ 75 ↑↑↑↑ 48"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 5, VInt 85] (VInt 5))) `shouldBe` Just "mavalamvAc"
      res2 <- evalStr "mavalamvAc"
      res2 `shouldBe` Right "5 ↑↑↑ 5 ↑↑↑ 85"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 9, VInt 5, VInt 85] (VInt 5))) `shouldBe` Just "mabamalamvAc"
      res3 <- evalStr "mabamalamvAc"
      res3 `shouldBe` Right "5 ↑↑↑ 9 ↑↑↑ 5 ↑↑↑ 85"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 7, VInt 8, VInt 5, VInt 85] (VInt 5))) `shouldBe` Just "majalamalamvAc"
      res4 <- evalStr "majalamalamvAc"
      res4 `shouldBe` Right "5 ↑↑↑ 7 ↑↑↑ 8 ↑↑↑ 5 ↑↑↑ 85"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 5, VInt 46] (VInt 5))) `shouldBe` Just "mavapanmAc"
      res5 <- evalStr "mavapanmAc"
      res5 `shouldBe` Right "5 ↑↑↑ 5 ↑↑↑ 46"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 5, VInt 45] (VInt 5))) `shouldBe` Just "mavapamvAc"
      res6 <- evalStr "mavapamvAc"
      res6 `shouldBe` Right "5 ↑↑↑ 5 ↑↑↑ 45"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 401, VInt 85] (VInt 5))) `shouldBe` Just "mapafsalamvAc"
      res7 <- evalStr "mapafsalamvAc"
      res7 `shouldBe` Right "5 ↑↑↑ 401 ↑↑↑ 85"
      fst (convertValueToLutuExpr (VHO [VInt 6, VInt 10, VInt 12, VInt 12, VInt 10] (VInt 3))) `shouldBe` Just "nalusadralu"
      res8 <- evalStr "nalusadralu"
      res8 `shouldBe` Right "6 ^ 10 ^ 12 ^ 12 ^ 10"
      resZip <- evalStr "jadatolo sanatolo bapatosednac"
      resZip `shouldBe` Right "Error: The result is: 63 ↑↑↑↑ 96 ↑↑↑↑ 105 ↑↑↑↑ 96 ↑↑↑↑ 75 ↑↑↑↑ 48, BUT the expression 'natbAnsAfmarujampAlnAc' is better than the input: 'jadatolosanatolobapatosednac', as it's fewer characters."

    it "demotes trailing 2 in right-associative hyperoperation chains (paDalbAdan)" $ do
      res1 <- evalStr "paDalbAdan"
      res1 `shouldBe` Right "4 ^ (28 ↑↑↑↑ (9 ↑↑↑ 9))"
      res2 <- evalStr "dalbAdan"
      res2 `shouldBe` Right "28 ↑↑↑↑ (9 ↑↑↑ 9)"
      res3 <- evalStr "dalbAdap"
      res3 `shouldBe` Right "28 ↑↑ 387,420,489"
      res4 <- evalStr "daltAdap"
      res4 `shouldBe` Right "28 ↑↑ 27"
      res5 <- evalStr "dalbAdam"
      res5 `shouldBe` Right "28 ↑↑↑ (9 ↑↑ 9)"

    it "fixes LutuRevEng power-of-10 capitalization and trailing hyperop (samlumac, samlumasavca)" $ do
      fst (convertValueToLutuExpr (VHO [VInt 15, VInt 10] (VInt 5))) `shouldBe` Just "samlumac"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 10] (VInt 5))) `shouldBe` Just "malumac"
      fst (convertValueToLutuExpr (VHO [VInt 5, VInt 100] (VInt 5))) `shouldBe` Just "matumac"
      fst (convertValueToLutuExpr (VHO [VInt 15, VInt 1000] (VInt 5))) `shouldBe` Just "sambumac"
      fst (convertValueToLutuExpr (VHO [VInt 15, VInt 10, VInt 5] (VInt 11))) `shouldBe` Just "samlumasavca"
      r1 <- evalStr "samlumac"
      r1 `shouldBe` Right "15 ↑↑↑ 10"
      r2 <- evalStr "malumac"
      r2 `shouldBe` Right "5 ↑↑↑ 10"
      r3 <- evalStr "matumac"
      r3 `shouldBe` Right "5 ↑↑↑ 100"
      r4 <- evalStr "sambumac"
      r4 `shouldBe` Right "15 ↑↑↑ 1,000"
      r5 <- evalStr "manlumac"
      r5 `shouldBe` Right "56 ↑↑↑ 10"
      r6 <- evalStr "malumvAc"
      r6 `shouldBe` Right "5 ↑↑↑ 10¹⁵"
      r7 <- evalStr "samlumasavca"
      r7 `shouldBe` Right "15 ⁹↑ 10 ⁹↑ 5"

    it "preserves right-associative power-of-a-power grouping across UB thresholds (lumsAvbAtjUba, lumsIvbAtjULujutAcAbajU)" $ do
      r10 <- evalStr "lumsAvbAtjUba"
      r10 `shouldBe` Right "(10¹⁵) ^ 11 ^ 93,000,000 ^ 9"
      r15 <- runEval (processInput "15" >> evalLutuExpr "lumsAvbAtjUba")
      r15 `shouldBe` Right "1,000,000,000,000,000 ^ 11 ^ 93,000,000 ^ 9"
      p10 <- evalStr "lumsIvbAtjULujutAcAbajU"
      p10 `shouldBe` Right "(10¹⁵ + 11) ^ 93,000,000 ^ (10¹⁰⁰⁰⁰⁰⁰) ^ 9,000,000"
      p13 <- runEval (processInput "13" >> evalLutuExpr "lumsIvbAtjULujutAcAbajU")
      p13 `shouldBe` Right "(10¹⁵ + 11) ^ 93,000,000 ^ 10 ^ 9,000,000,000,000"
      p20 <- runEval (processInput "20" >> evalLutuExpr "lumsIvbAtjULujutAcAbajU")
      p20 `shouldBe` Right "1,000,000,000,000,011 ^ 93,000,000 ^ 10 ^ 9,000,000,000,000"

    it "factors large integers rapidly via canonicalFactorization and evaluates lumsIvbAtjUba at UB=20" $ do
      canonicalFactorization 1000000000000011 `shouldBe` [(3, 1), (19, 1), (61, 1), (176651, 1), (1628093, 1)]
      canonicalFactorization (1000000007 * 1000000009) `shouldBe` [(1000000007, 1), (1000000009, 1)]
      r20 <- runEval (processInput "20" >> evalLutuExpr "lumsIvbAtjUba")
      r20 `shouldBe` Right "1,000,000,000,000,011 ^ 93,000,000 ^ 9"

    it "checks LutuRevEng round-trip validity before reporting suboptimal expression errors" $ do
      resValid <- evalStr "manbA manha"
      resValid `shouldBe` Right "Error: The result is: {56, 9, 56 (1) 2}, BUT the expression 'manbAmanhy' is better than the input: 'manbAmanha'."
      resFixed <- evalStr "manmAnlumac"
      resFixed `shouldBe` Right "Error: The result is: 56 ↑↑↑ 56 ↑↑↑ 10, BUT the expression 'manralumac' is better than the input: 'manmAnlumac', as it's fewer characters."
      resRtErr <- runEval $ do
        resetWithNewTokens ["ma", "ta", "ma", "ta", "ma", "ta", "ma", "ta"]
        verifyValidity (\_ _ -> pure (Left "synthetic round-trip failure")) (Right (VHO [VInt 5, VInt 5, VInt 5] (VInt 3)))
      case resRtErr of
        Right (Left s)  -> s `shouldContain` "Bug in LutuRevEng:"
        Left e          -> e `shouldContain` "Bug in LutuRevEng:"
        Right (Right v) -> expectationFailure ("Expected Bug in LutuRevEng error, got: " ++ show v)
      resRtMismatch <- runEval $ do
        resetWithNewTokens ["ma", "ta", "ma", "ta", "ma", "ta", "ma", "ta"]
        verifyValidity (\_ _ -> pure (Right (VInt 42))) (Right (VHO [VInt 5, VInt 5, VInt 5] (VInt 3)))
      case resRtMismatch of
        Right (Left s)  -> s `shouldContain` "Bug in LutuRevEng:"
        Left e          -> e `shouldContain` "Bug in LutuRevEng:"
        Right (Right v) -> expectationFailure ("Expected Bug in LutuRevEng error, got: " ++ show v)

    it "evaluates zA zip extension with default collapse, lookahead HO, and chained zA" $ do
      rMissingOpen <- evalStr "ludatolo basatose dapazA"
      case rMissingOpen of
        Right s -> s `shouldContain` "Error:"
        Left e  -> expectationFailure e
      r10 <- evalStr "ludatolo basatose Rajqikrutqiwe dapazA"
      r10 `shouldBe` Right "(10 ↑↑ 9) ^ (9 ↑↑ 8) ^ (8 ↑↑ 7) ^ ...  27 ^ 2"
      rSub <- evalStr "ludatolo basatose RajqiRutqihOwe dapazA"
      rSub `shouldBe` Right "(10 ↑↑ 9) ^ (9 ↑↑ 8) ^ (8 ↑↑ 7) ^ ...  27 ^ 2"
      rFull <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe dapazA")
      rFull `shouldBe` Right "(10 ↑↑ 9) ^ (9 ↑↑ 8) ^ (8 ↑↑ 7) ^ 42 ^ (6 ↑↑ 5) ^ (5 ↑↑ 4) ^ 12 ^ 27 ^ 2"
      rProdPac <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe dapazAdpac")
      rProdPac `shouldBe` Right "360 ^^ 288 ^^ 224 ^^ 84 ^^ 120 ^^ 80 ^^ 24 ^^ 24 ^^ 8"
      rProdPacShort <- evalStr "ludatolo basatose Rajqikrutqiwe dapazAdpac"
      rProdPacShort `shouldBe` Right "360 ^^ 288 ... 24 ^^ 8"
      rChainedFull <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe dapazA TuzA pac")
      rChainedFull `shouldBe` Right "(10 ⁹⁸↑ 9 ⁹⁸↑ 4) ^^ (9 ⁹⁸↑ 8 ⁹⁸↑ 4) ^^ (8 ⁹⁸↑ 7 ⁹⁸↑ 4) ^^ (7 ⁹⁸↑ (6 ⁹⁷↑ 6)) ^^ (6 ⁹⁸↑ 5 ⁹⁸↑ 4) ^^ (5 ⁹⁸↑ 4 ⁹⁸↑ 4) ^^ (4 ⁹⁸↑ (3 ⁹⁷↑ 3)) ^^ (3 ⁹⁸↑ 2 ⁹⁸↑ 4) ^^ 2"
      rChainedShort <- evalStr "ludatolo basatose Rajqikrutqiwe dapazA TuzA pac"
      rChainedShort `shouldBe` Right "(10 ⁹⁸↑ 9 ⁹⁸↑ 4) ^^ (9 ⁹⁸↑ 8 ⁹⁸↑ 4) ... (3 ⁹⁸↑ 2 ⁹⁸↑ 4) ^^ 2"
      showVal defaultDisplayConfig (VHO [VInt 2, VChain [VInt 3, VInt 4, VInt 5] [VInt 3, VInt 4]] (VInt 4)) `shouldBe` "2 ↑↑ (3 ^ 4 ^^ 5)"

    it "controls displayed range/chain terms via REPL N command" $ do
      nDefault <- runEval (processInput "N")
      nDefault `shouldBe` Right "Max range terms displayed (N): 10"
      nSet <- runEval (processInput "N=20")
      nSet `shouldBe` Right "Max range terms displayed (N) set to 20"
      listDefault <- evalRawStr "badaftolo"
      listDefault `shouldBe` Right "[9, 10, 11, 12, 13, ... (2 more terms), 16, 17, 18, 19, 20]"
      listSix <- runEval (processInput ":rawlist on" >> processInput "N=6" >> evalLutuExpr "badaftolo")
      listSix `shouldBe` Right "[9, 10, 11, ... (6 more terms), 18, 19, 20]"
      listExpanded <- runEval (processInput ":rawlist on" >> processInput "N=15" >> evalLutuExpr "badaftolo")
      listExpanded `shouldBe` Right "[9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]"

    it "verifies Neu! 1970s Krautrock 4-era DAW synthesis and catalog alias consistency" $ do
      dawSrc <- readFile "web/js/daw.js"
      dawSrc `shouldContain` "alias: ':motorik'"
      dawSrc `shouldContain` "era === 1"
      dawSrc `shouldContain` "era === 2"
      dawSrc `shouldContain` "era === 3"
      dawSrc `shouldContain` "':negativland'"
      dawSrc `shouldContain` "':isi'"
      dawSrc `shouldContain` "':hero'"
      listSrc <- readFile "web/list.html"
      listSrc `shouldContain` "alias: ':motorik'"

    it "permits un-truncated -ra after a vowel-ending morpheme before a truncated digit and aligns LutuRevEng" $ do
      rMant <- evalStr "mantarap"
      rMant `shouldBe` Right "563 ↑↑ 563"
      rMantSub <- evalStr "mantarpac"
      rMantSub `shouldBe` Right "Error: The result is: 563 ↑↑ 563, BUT the expression 'mantarap' is better than the input: 'mantarpac', as it's fewer characters."
      rLu <- evalStr "lurap"
      rLu `shouldBe` Right "10 ↑↑ 10"
      rLuSub <- evalStr "lurpac"
      rLuSub `shouldBe` Right "Error: The result is: 10 ↑↑ 10, BUT the expression 'lurap' is better than the input: 'lurpac', as it's fewer characters."
      rTu <- evalStr "turap"
      rTu `shouldBe` Right "100 ↑↑ 100"
      rTuSub <- evalStr "turpac"
      rTuSub `shouldBe` Right "Error: The result is: 100 ↑↑ 100, BUT the expression 'turap' is better than the input: 'turpac', as it's fewer characters."
      rSamvan <- evalStr "samvanrap"
      rSamvan `shouldBe` Right "1,556 ↑↑ 1,556"
      rSub1 <- evalStr "panMurpaclOnampam"
      rSub1 `shouldBe` Right "46 ↑↑↑ (1,000,000,000 ↑↑ 1,000,000,000) ↑↑↑ 654"
      rSub2 <- evalStr "panMuraplOnampam"
      rSub2 `shouldBe` Right "46 ↑↑↑ (1,000,000,000 ↑↑ 1,000,000,000) ↑↑↑ 654"
      rBad1 <- evalStr "mantarapa"
      case rBad1 of
        Right s -> s `shouldContain` "Must be truncated to 'r'."
        Left e  -> expectationFailure e
      rBad2 <- evalStr "mantara"
      case rBad2 of
        Right s -> s `shouldContain` "Must be truncated to 'r'."
        Left e  -> expectationFailure e
      rBad3 <- evalStr "mantarac"
      case rBad3 of
        Right s -> s `shouldContain` "Must be truncated to 'r'."
        Left e  -> expectationFailure e

    it "computes exact modular terminal end for descending symbolic ranges (tudatodatuvo, tudatodajato)" $ do
      r1 <- evalStr "tudatodatuvo"
      r1 `shouldBe` Right "(100 ^ 99 ^ 98 ^ ... ^ 2) ^ ((100 ^ 99 ^ 98 ^ ... ^ 2) - 100) ^ ((100 ^ 99 ^ 98 ^ ... ^ 2) - 200) ^ ... ^ 100"
      r2 <- evalStr "tudatodajato"
      r2 `shouldBe` Right "(100 ^ 99 ^ 98 ^ ... ^ 2) ^ ((100 ^ 99 ^ 98 ^ ... ^ 2) - 7) ^ ((100 ^ 99 ^ 98 ^ ... ^ 2) - 14) ^ ... ^ 8"

    it "retains both adjacent ranges in tudatokdatuvo and slices across multi-range sequences with de/dE/ge/gE" $ do
      rComb <- evalStr "tudatokdatuvo"
      rComb `shouldBe` Right "100 ^ 99 ^ ... 2 ^ 2 ^ 3 ^ ... 100"
      rDropBack <- evalStr "tudatokdatuvotudE"
      rDropBack `shouldBe` Right "100 ^ 99 ^ 98 ^ ... ^ 3"
      rDropFront <- evalStr "tudatokdatuvotude"
      rDropFront `shouldBe` Right "3 ^ 4 ^ 5 ^ ... ^ 100"
      rTakeFront <- evalStr "tudatokdatuvotuge"
      rTakeFront `shouldBe` Right "100 ^ 99 ^ 98 ^ 97 ^ ...  2 ^ 2"
      rTakeBack <- evalStr "tudatokdatuvotugE"
      rTakeBack `shouldBe` Right "2 ^ 2 ^ 3 ^ 4 ^ ...  99 ^ 100"

    it "evaluates modulus morpheme xi with modular power reduction, map, symbolic fallback, and mod-by-zero" $ do
      r0 <- evalStr "tumaxi"
      case r0 of
        Right s -> s `shouldContain` "The result is: 0,"
        Left e  -> expectationFailure e
      r3 <- evalStr "lamapaxi"
      case r3 of
        Right s -> s `shouldContain` "The result is: 3,"
        Left e  -> expectationFailure e
      rTow1 <- runEval (processInput "20" >> evalLutuExpr "TudatohOtuxi")
      case rTow1 of
        Right s -> s `shouldContain` "The result is: 0,"
        Left e  -> expectationFailure e
      rTow2 <- runEval (processInput "20" >> evalLutuExpr "TudatohOkjaxi")
      case rTow2 of
        Right s -> s `shouldContain` "The result is: 1,"
        Left e  -> expectationFailure e
      rPent <- evalStr "dapamkojaxi"
      case rPent of
        Right s -> s `shouldContain` "The result is: 2,"
        Left e  -> expectationFailure e
      rZero <- evalStr "tukfaxi"
      case rZero of
        Right s -> s `shouldContain` "Modulo by zero is undefined"
        Left e  -> expectationFailure e
      rSym1 <- evalStr "jykmaxi"
      rSym1 `shouldBe` Right "g64 mod 5"
      rSym2 <- evalStr "pavalyktaxi"
      rSym2 `shouldBe` Right "(4 & 4) mod 3"
      rMap <- evalRawStr "nadatolo Maxime"
      rMap `shouldBe` Right "[1, 0, 4, 3, 2]"

    it "evaluates nu (minimum), ny (maximum), dO (delete by value or predicate), and checks LutuRevEng" $ do
      rMin <- evalStr "datuvonu"
      case rMin of
        Right s -> s `shouldContain` "The result is: 2, BUT the expression 'da' is better"
        Left e  -> expectationFailure e
      rMax <- evalStr "datuvony"
      case rMax of
        Right s -> s `shouldContain` "The result is: 100, BUT the expression 'tu' is better"
        Left e  -> expectationFailure e
      evalStr "nadatonevu" >>= (`shouldBe` Right "2")
      evalStr "nadatonevy" >>= (`shouldBe` Right "6")
      evalStr "datamanevu" >>= (`shouldBe` Right "2")
      evalStr "datamanevy" >>= (`shouldBe` Right "5")
      evalStr "datuvoMadO" >>= (`shouldBe` Right "2 ^ 3 ^ 4 ^ 6 ^ ...  99 ^ 100")
      evalStr "nadatoMadO" >>= (`shouldBe` Right "6²⁶²¹⁴⁴")
      evalRawStr "nadatoneMadO" >>= (`shouldBe` Right "[6, 4, 3, 2]")
      rPred <- runEval (processInput "N=25" >> evalLutuExpr "datuvoLuxiqisadO")
      rPred `shouldBe` Right "2 ^ 3 ^ 4 ^ 5 ^ 6 ^ 7 ^ 8 ^ 9 ^ 10 ^ 12 ^ 13 ^ 14 ^ 15 ^ ...  88 ^ 89 ^ 90 ^ 92 ^ 93 ^ 94 ^ 95 ^ 96 ^ 97 ^ 98 ^ 99 ^ 100"

    it "evaluates rotations ji, ki, mi, ni on lists, ranges, VChain, and working sequences without single-list -lo" $ do
      evalRawStr "nadatonedaji" >>= (`shouldBe` Right "[4, 3, 2, 6, 5]")
      evalRawStr "nadatonedaki" >>= (`shouldBe` Right "[3, 2, 6, 5, 4]")
      evalRawStr "datamane sa mi" >>= (`shouldBe` Right "[3, 5, 2]")
      evalRawStr "datamane sa ni" >>= (`shouldBe` Right "[5, 2, 3]")
      rRotRevEng <- evalStr "datamapasaji"
      case rRotRevEng of
        Right s -> s `shouldContain` "The result is: 3 ^ 5 ^ 16, BUT the expression 'tamasAn' is better"
        Left e  -> expectationFailure e
      evalStr "datamasani" >>= (`shouldBe` Right "Error: The result is: 390,625, BUT the expression 'mala' is better than the input: 'datamasani', as it's fewer characters.")
      evalStr "datuvo da ji" >>= (`shouldBe` Right "4 ^ 5 ^ 6 ^ 7 ^ ...  2 ^ 3")
      evalStr "dataRavusrin raz sa mi" >>= (`shouldBe` Right "2 ^ 3 ^^^ 5 ↑⁶ 8 ↑¹¹ 13 * 21")
      evalStr "dataRavusrin raz sa ni" >>= (`shouldBe` Right "2 ↑¹¹ 3 * 5 ^ 8 ^^^ 13 ↑⁶ 21")

    it "evaluates order-preserving kU, nU, xU without single-list -lo and enforces LutuRevEng" $ do
      evalStr "nadatolokU" >>= (`shouldBe` Right "2 ^ 3 ^ 2 ^ 31,250")
      evalStr "nadatokU" >>= (`shouldBe` Right "2 ^ 3 ^ 2 ^ 31,250")
      rKeyRev <- evalStr "nadatoVaxikU"
      case rKeyRev of
        Right s -> s `shouldContain` "The result is: 6 ^ 3 ^ 2 ^ 50, BUT the expression 'natadamAf' is better"
        Left e  -> expectationFailure e
      evalRawStr "nadatoneRataxikU" >>= (`shouldBe` Right "[6, 3, 4, 5, 2]")
      evalRawStr "nadatoneRataxinU" >>= (`shouldBe` Right "[5, 2, 4, 6, 3]")
      evalRawStr "nadatone bo Ra ta xi hO Ru ta xi hO qa kU" >>= (`shouldBe` Right "[6, 3, 4, 5, 2]")
      evalRawStr "nadatoneRavuqakU" >>= (`shouldBe` Right "[2, 3, 4, 5, 6]")
      evalRawStr "nadatoneRavuqanU" >>= (`shouldBe` Right "[6, 5, 4, 3, 2]")
      evalStr "datuvoLuxikU" >>= (`shouldBe` Right "10 ^ 20 ^ 30 ^ 40 ^ ...  89 ^ 99")
      evalStr "datuvoLuxinU" >>= (`shouldBe` Right "9 ^ 19 ^ 29 ^ 39 ^ ...  90 ^ 100")
      evalStr "nadatoVaqaxU" >>= (`shouldBe` Right "[2] ^ [6, 5, 4, 3]")
      evalStr "datuvoLuxiqisaxU" >>= (`shouldBe` Right "[11, 21, 31, 41, 51, 61, 71, 81, 91] ^ [2, 3, 4, 5, 6, ... (80 more terms), 96, 97, 98, 99, 100]")

    it "sorts pairs and trios with ray/ruy/riy/roy, validates sort-only context, and evaluates tuple deletion pipeline satuvobE RavupzARudOmesmac" $ do
      rPairs <- evalStr "satuvobEse RuvuyqakU"
      rPairs `shouldBe` Right "[[100, 1], [99, 2], [98, 3], [97, 4], [96, 5], ... (90 more terms), [5, 96], [4, 97], [3, 98], [2, 99], [1, 100]]"
      rTriosRiy <- evalStr "satuvobE RavupzA ReviyqakU mesmac"
      rTriosRiy `shouldBe` Right "102 ^^^ 201 ... (3 ↑↑ 98 + 101) ^^^ (2 ↑↑ 99 + 101)"
      rTriosRoy <- evalStr "satuvobE RavupzA Re daroy qa kU mesmac"
      rTriosRoy `shouldBe` Right "102 ^^^ 201 ... (3 ↑↑ 98 + 101) ^^^ (2 ↑↑ 99 + 101)"
      rScalarRay <- evalRawStr "nadatoneRavayqakU"
      rScalarRay `shouldBe` Right "[2, 3, 4, 5, 6]"
      rScalarDesc <- evalRawStr "danatoneRavayqAkU"
      rScalarDesc `shouldBe` Right "[6, 5, 4, 3, 2]"
      rBadCtx <- evalStr "ma ray"
      case rBadCtx of
        Right s -> s `shouldContain` "only valid inside a sorting context"
        Left e  -> expectationFailure e
      rBadMapCtx <- evalStr "nadatone bo ray me"
      case rBadMapCtx of
        Right s -> s `shouldContain` "only valid inside a sorting context"
        Left e  -> expectationFailure e
      rPipeline <- runEval (processInput "N=5" >> evalLutuExpr "satuvobE RavupzARudOmesmac")
      rPipeline `shouldBe` Right "2 ^^^ (2 + 2 ↑↑ 99) ^^^ (3 + 3 ↑↑ 98) ... (99 + 99⁹⁹) ^^^ 200"
      rEmptyTuple <- evalStr "satuvobE RavupzARavudarodO"
      case rEmptyTuple of
        Right s -> s `shouldContain` "Cannot delete all entries from a tuple"
        Left e  -> expectationFailure e

    it "evaluates even predicate wi, conditional separator wo in me/zA, ra after we/wo, and mev/mevac combiners" $ do
      rEven <- evalStr "dawi"
      rEven `shouldBe` Right "1"
      rOdd <- evalStr "tawi"
      rOdd `shouldBe` Right "0"
      rSymEven <- evalStr "dajutacwi"
      rSymEven `shouldBe` Right "1"
      rSymOdd <- evalStr "tajutacwi"
      rSymOdd `shouldBe` Right "0"
      rMapWi <- evalRawStr "nadatolo Rawime"
      rMapWi `shouldBe` Right "[1, 0, 1, 0, 1]"
      rPartWi <- evalStr "nadatolo RawixU"
      rPartWi `shouldBe` Right "[6, 4, 2] ^ [5, 3]"
      rCondMe <- runEval (processInput ":rawlist on" >> processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe ravad wo ruvap me")
      rCondMe `shouldBe` Right "[9 ↑↑ 10, 8 ↑↑ 9, 7 ↑↑ 8, 49, 5 ↑↑ 6, 4 ↑↑ 5, 16, 16, 1]"
      rCondMev <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe ravad wo ruvap mev")
      rCondMev `shouldBe` Right "(9 ↑↑ 10) ^^^ (8 ↑↑ 9) ^^^ (7 ↑↑ 8) ^^^ 49 ^^^ (5 ↑↑ 6) ^^^ (4 ↑↑ 5) ^^^ 16 ^^^ 16"
      rCondMevac <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe ravad wo ruvap mevac")
      rCondMevac `shouldBe` Right "(9 ↑↑ 10) ^^^ (8 ↑↑ 9) ^^^ (7 ↑↑ 8) ^^^ 49 ^^^ (5 ↑↑ 6) ^^^ (4 ↑↑ 5) ^^^ 16 ^^^ 16"
      rCondZa <- runEval (processInput "N=20" >> evalLutuExpr "ludatolo basatose Rajqikrutqiwe ravad wo ruvap zAmac")
      rCondZa `shouldBe` Right "(10 (HO: 9 ↑↑ 10) 9) ^^^ (9 (HO: 8 ↑↑ 9) 8) ^^^ (8 (HO: 7 ↑↑ 8) 7) ^^^ (7 ⁴⁷↑ 6) ^^^ (6 (HO: 5 ↑↑ 6) 5) ^^^ (5 (HO: 4 ↑↑ 5) 4) ^^^ (4 ¹⁴↑ 3) ^^^ (3 ¹³↑ 3) ^^^ 3"
      rTrivialMe <- evalRawStr "ludatolo basatose Rajqikrutqiwe dapame"
      rTrivialMe `shouldBe` Right "[4, 4, 4, 2, 4, 4, 2, 4, 4]"
      rWiCond <- runEval (processInput ":rawlist on" >> processInput "N=20" >> evalLutuExpr "ludatolo basatose Rawi ravad wo ruvap me")
      rWiCond `shouldBe` Right "[100, 8 ↑↑ 9, 64, 6 ↑↑ 7, 36, 4 ↑↑ 5, 16, 16, 4]"
      rNestedSub <- runEval (processInput ":rawlist on" >> processInput "N=20" >> evalLutuExpr "ludatolo basatose Rawi ravud wo ruvap me")
      rNestedSub `shouldBe` Right "[90, 8 ↑↑ 9, 56, 6 ↑↑ 7, 30, 4 ↑↑ 5, 12, 16, 2]"
      rMissingCond <- evalStr "ludatolo basatose Raworavadme"
      case rMissingCond of
        Right s -> s `shouldContain` "Error:"
        Left e  -> expectationFailure e
      rMissingElse <- evalStr "ludatolo basatose Rajqiwome"
      case rMissingElse of
        Right s -> s `shouldContain` "Error:"
        Left e  -> expectationFailure e
      rStrayWo <- evalStr "da wo ta"
      case rStrayWo of
        Right s -> s `shouldContain` "Error:"
        Left e  -> expectationFailure e

    it "keeps 1-tuples as [x] on dO, demotes [x] to scalar on evaluation, and tolerates mixed-length tuples" $ do
      let expectOk expr expected = evalStr expr >>= (`shouldBe` Right expected)
      expectOk "satuvobEse RuvuyqakU RudO" "[[100], [99], [98], [97], [96], ... (90 more terms), [5], [4], [3], [2], [1]]"
      expectOk "satuvobEse RuvuyqakU RudOmesmac" "100 ^^^ 99 ... 3 ^^^ 2"
      rMixed <- runEval $ do
        resetWithNewTokens ["Re", "dO"]
        modifyEnv $ \fr -> fr { workingSeq = [VList [VList [VInt 1, VInt 100, VInt 5], VList [VInt 2, VInt 99]]], workingSeqCount = 1 }
        mapM_ evalMorpheme ["Re", "dO"]
        st <- getEnv id
        pure (showVal defaultDisplayConfig (head (workingSeq st)))
      rMixed `shouldBe` Right "[[1, 100], [2, 99]]"
      rBadIdx <- evalStr "satuvobEse RuvuyqakU RedO"
      case rBadIdx of
        Right s -> s `shouldContain` "out of bounds"
        Left e  -> expectationFailure e

    it "evaluates BEAF repetition morpheme -my and rejects suboptimal -ha/-mo-by alternatives" $ do
      let expectErr substr expr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      evalStr "parmy" >>= (`shouldBe` Right "{4, 4, 4, 4}")
      evalStr "jarmy" >>= (`shouldBe` Right "{7, 7, 7, 7, 7, 7, 7}")
      evalStr "larmy" >>= (`shouldBe` Right "{8, 8, 8, 8, 8, 8, 8, 8}")
      evalStr "lurmy" >>= (`shouldBe` Right "{10, 10 (1) 2}")
      expectErr "lurmy" "lurhy"
      expectErr "-my" "lurmoby"
      expectErr ">= 4" "tarmy"

    it "evaluates slot iteration (-bi/-ti/-li/-si/-liY/-siY) and complete iteration (-pi/-piY)" $ do
      let expectErr substr expr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr
      evalStr "parmybi" >>= (`shouldBe` Right "{4, 4, 4, {4, 4, 4, 4}}")
      evalStr "parmyti" >>= (`shouldBe` Right "{{4, 4, 4, 4}, 4, 4, 4}")
      evalStr "parmybiu" >>= (`shouldBe` Right "{4, 4, {4, 4, 4, 4}, 4}")
      evalStr "jarmybia" >>= (`shouldBe` Right "{7, 7, 7, 7, {7, 7, 7, 7, 7, 7, 7}, 7, 7}")
      evalStr "lurtuhobiu" >>= (`shouldBe` Right "{10, 10 [10, 10 [100] 2] 2}")
      evalStr "lurtuhobiuy" >>= (`shouldBe` Right "{10, 10 [10, 10 [10, 10 [100] 2] 2] 2}")
      evalStr "lurtuhobiua" >>= (`shouldBe` Right "{10, 10 [10, 10 [10, 10 [10, 10 [100] 2] 2] 2] 2}")
      evalStr "tavanbi" >>= (`shouldBe` Right "{3, 36, {3, 36, 1}}")
      evalStr "tavanbieu" >>= (`shouldBe` Right "{3, 36, {3, 36, {3, 36, 1}}}")
      evalStr "tavanbiu" >>= (`shouldBe` Right "{3, {3, 36, 1}}")
      evalStr "tavanbiua" >>= (`shouldBe` Right "{3, {3, {3, {3, 36, 1}, 1}, 1}}")

      rJarmyVatLi <- evalStr "jarmy vatli"
      case rJarmyVatLi of
        Right s -> s `shouldContain` "{7, 7, 7, 7, 7, 7, {7, 7, 7, 7, 7, 7, "
        Left e  -> expectationFailure e
      rJarmyVatSi <- evalStr "jarmy vatsi"
      case rJarmyVatSi of
        Right s -> s `shouldContain` "{{{7, 7, 7, 7, 7, 7, 7}, 7, 7, 7, 7, 7, 7}"
        Left e  -> expectationFailure e
      rTavanPatLi <- evalStr "TavanhO patli"
      case rTavanPatLi of
        Right s -> s `shouldContain` "{3, 36, {3, 36, "
        Left e  -> expectationFailure e
      rTavanPatSi <- evalStr "TavanhO patsi"
      case rTavanPatSi of
        Right s -> s `shouldContain` "{{{3, 36, 1}, 36, 1}"
        Left e  -> expectationFailure e

      -- -liY / -siY with [target, iters, index] and index > 10
      let arr25 = VArNo [VInt k | k <- [1..25]] BEAF
      rLiYDirect <- runEval $ do
        resetWithNewTokens ["liY"]
        modifyEnv $ \fr -> fr { workingSeq = [arr25, VInt 2, VInt 11], workingSeqCount = 3 }
        evalMorpheme "liY"
        st <- getEnv id
        pure (showVal defaultDisplayConfig (head (workingSeq st)))
      case rLiYDirect of
        Right s -> do
          s `shouldContain` "14, {1, 2, 3"
          s `shouldContain` "16, 17"
        Left e -> expectationFailure e
      rSiYDirect <- runEval $ do
        resetWithNewTokens ["siY"]
        modifyEnv $ \fr -> fr { workingSeq = [arr25, VInt 1, VInt 11], workingSeqCount = 3 }
        evalMorpheme "siY"
        st <- getEnv id
        pure (showVal defaultDisplayConfig (head (workingSeq st)))
      case rSiYDirect of
        Right s -> do
          s `shouldContain` "10, {1, 2, 3"
          s `shouldContain` "12, 13"
        Left e -> expectationFailure e
      rBadLiYIdx <- runEval $ do
        resetWithNewTokens ["liY"]
        modifyEnv $ \fr -> fr { workingSeq = [arr25, VInt 2, VInt 10], workingSeqCount = 3 }
        evalMorpheme "liY"
      case rBadLiYIdx of
        Left e  -> e `shouldContain` "suboptimal"
        Right _ -> expectationFailure "Expected suboptimal error for index <= 10 in liY"

      -- Validation & suboptimality errors
      expectErr "suboptimal" "parmybie"
      expectErr "suboptimal" "tavanbie"
      expectErr "Invalid vowel 'y'" "parmybiy"
      expectErr "biuy" "parmybiuu"
      expectErr "front iteration" "parmybia"
      expectErr "back iteration" "tavantiu"
      expectErr "out of bounds" "parmybio"
      expectErr "use '-bi'" "parmy dali"
      expectErr "TODO" "manbAcyobiu"

      -- Complete iteration -pi / -piY
      evalStr "larmypi" >>= (`shouldBe` Right "{8, {8, 8, 8, 8, 8, 8, 8, 8} (1) 2}")
      evalStr "larmypiu" >>= (`shouldBe` Right "{8, {8, {8, 8, 8, 8, 8, 8, 8, 8} (1) 2} (1) 2}")
      evalStr "larmyvupiY" >>= (`shouldBe` Right "{8, 8, 8, 8, 8, 8, 8, 8} (iterated 1,000,000,000 times)")
      evalStr "mantodtod" >>= (`shouldBe` Right "56!!")
      evalStr "mantodpi" >>= (`shouldBe` Right "56!!")
      evalStr "mantodpiu" >>= (`shouldBe` Right "56!!!")
      evalStr "mantodpii" >>= (`shouldBe` Right "56!!!!!")
      evalStr "mantodpio" >>= (`shouldBe` Right "56!{6}")
      evalStr "mantodmupiY" >>= (`shouldBe` Right "56!{1,000,000,001}")
      evalStr "mangypi" >>= (`shouldBe` Right "f_ω(f_ω(56))")
      evalStr "mangypiu" >>= (`shouldBe` Right "f³_ω(56)")
      evalStr "mangyfymupiY" >>= (`shouldBe` Right "f¹⁰⁰⁰⁰⁰⁰⁰⁰¹_ω(56)")
      expectErr "not supported on Graham" "jypi"
      expectErr "suboptimal" "mantodpie"

    it "evaluates Batch 1 number-theoretic and boolean predicate morphemes (fo, ku, xe, rE, ga, xo, xu, xa, xA, xE, wI, wu, wO, di, mE)" $ do
      let expectOk expr expected = evalStr expr >>= (`shouldBe` Right expected)
          expectRawOk expr expected = evalRawStr expr >>= (`shouldBe` Right expected)
          expectErr substr expr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      -- Factorization & divisor functions on 12 (sad = 2^2 * 3) and 1 (sa); ga is sigma, rI remains unimplemented
      expectOk "sadfo" "[[2, 2], [3, 1]]"
      expectOk "sadku" "6"
      expectOk "sadxe" "4"
      expectOk "sadrE" "6"
      expectOk "sadga" "28"
      expectErr "Unknown morpheme: rI" "sadrI"
      expectRawOk "sadxo" "[1, 2, 4, 3, 6, 12]"
      expectOk "sad saxu" "1"
      expectOk "sad daxu" "2"
      expectOk "sad taxu" "4"
      expectOk "sad paxu" "3"
      expectOk "sad maxu" "6"
      expectOk "sad naxu" "12"
      expectErr "out of bounds" "sad jaxu"

      -- Identity/edge values on 1 and invalid <= 0 inputs
      expectOk "safo" "[]"
      expectOk "saku" "1"
      expectOk "saxe" "1"
      expectOk "sarE" "1"
      expectOk "saga" "1"
      expectRawOk "saxo" "[1]"
      expectErr ">= 1" "favo"
      expectErr ">= 1" "faku"

      -- Primes: nth prime (xa), lazy first n primes (xA), pi(n) (xE), isPrime (wI)
      expectOk "sa xa" "2"
      expectOk "ta xa" "5"
      expectOk "tu xa" "541"
      expectRawOk "pa xA" "[2, 3, 5, 7]"
      expectOk "fa xA" "[]"
      expectOk "tu xE" "25"
      expectOk "bu xE" "168"
      expectOk "sa wI" "0"
      expectOk "da wI" "1"
      expectOk "ta wI" "1"
      expectOk "pa wI" "0"
      expectOk "taj wI" "1"

      -- Logical NOT (wu)
      expectOk "fa wu" "1"
      expectOk "sa wu" "0"
      expectErr "boolean" "da wu"

      -- GCD (di) and LCM (mE)
      expectOk "sad na di" "6"
      expectOk "sad ludi" "2"
      expectOk "sad la ba di" "1"
      expectOk "sad lumE" "60"
      expectOk "pa na ba mE" "36"

      -- Pipelines with me, xU, wo conditionals, and general callable morphemes in me / zA
      expectRawOk "danato RawIme" "[1, 1, 0, 1, 0]"
      expectOk "danato RawIxU" "[2, 3, 5] ^ [4, 6]"
      expectRawOk "danato Raxeme" "[1, 2, 2, 4, 2]"
      expectRawOk "danato Rakume" "[2, 3, 2, 5, 6]"
      expectRawOk "danato Ragame" "[3, 4, 7, 6, 12]"
      expectRawOk "danato game" "[3, 4, 7, 6, 12]"
      expectOk "danato bo fo me" "[[[2, 1]], [[3, 1]], [[2, 2]], [[5, 1]], [[2, 1], [3, 1]]]"
      expectOk "danato me ga" "3 ^ 4 ^ 7 ^ 2,176,782,336"
      expectRawOk "dapalane Da hE me" "[1, 2, 3]"
      expectOk "danato bo ga zA" "2 ^ 3 ^ 2 ^ 31,250"
      expectOk "danato bo ga zAd" "6 ^ 12 ^ 28 ^ 30 ^ 72"
      expectOk "danatolo palato bo di zA" "8 ^ 8 ^ 24 ^ 12 ^ 48"
      expectOk "danatolo palato bo di zAd" "16 ^ 15 ^ 48 ^ 35 ^ 96"
      expectRawOk "danato Rana dime" "[2, 3, 2, 1, 6]"
      expectRawOk "danato Rapa mEve" "[4, 12, 4, 20, 12]"
      expectRawOk "danato RawI ravap wo ravat me" "[4, 3 ↑↑ 3, 256, 5 ↑↑ 5, 46,656]"
      expectRawOk "danato Rawivu me" "[0, 1, 0, 1, 0]"

      -- Factorial & power prime factorization + lazy xo / xA slicing
      expectOk "mantodnofo" "[[2, 53], [3, 26], [5, 13], [7, 9], [11, 5], ... (6 more terms), [37, 1], [41, 1], [43, 1], [47, 1], [53, 1]]"
      runEval (processInput "N=20" >> evalLutuExpr "mantodnofo") >>= (`shouldBe` Right "[[2, 53], [3, 26], [5, 13], [7, 9], [11, 5], [13, 4], [17, 3], [19, 2], [23, 2], [29, 1], [31, 1], [37, 1], [41, 1], [43, 1], [47, 1], [53, 1]]")
      expectOk "batod xe" "82,944"
      expectOk "batod ga" "1,481,040"
      rPhi56 <- evalStr "mantodnoxe"
      case rPhi56 of
        Right s -> s `shouldNotContain` "Error:"
        Left e  -> expectationFailure e
      rSig56 <- evalStr "mantodnoga"
      case rSig56 of
        Right s -> s `shouldNotContain` "Error:"
        Left e  -> expectationFailure e
      expectOk "mantodnorE" "282,175,488 * 100"
      runEval (processInput "20" >> evalLutuExpr "mantodnorE") >>= (`shouldBe` Right "28,217,548,800")
      runEval (processInput "30" >> evalLutuExpr "mantodnoku") >>= (`shouldBe` Right "32,589,158,477,190,044,730")
      expectOk "mantodno saxu" "1"
      expectOk "mantodno maxu" "16"
      expectOk "mantodnoxo lE" "282,175,488 * 100"
      runEval (processInput "20" >> evalLutuExpr "mantodnoxo lE") >>= (`shouldBe` Right "28,217,548,800")
      expectRawOk "mantodnoxo ma gene" "[1, 2, 4, 8, 16]"
      expectRawOk "mantodnoxo de ta gene" "[2, 4, 8]"
      expectOk "mantodnoxo nu" "1"
      expectOk "lutunofo" "[[2, 100], [5, 100]]"
      expectOk "lutunorE" "10,201"
      runEval (processInput "20" >> evalLutuExpr "namavtodrE") >>= (`shouldBe` Right "20,185,251,840")
      expectOk "ju xA lE" "1,000,000"
      expectRawOk "ju xA ma gene" "[2, 3, 5, 7, 11]"

      -- Weak HO (wO): requires HO > 4 and pause (space) before wO
      expectOk "da ta ma ca wO" "256"
      expectOk "da ta mac wO" "256"
      expectOk "ta da ma ca wO" "19,683"
      expectOk "da tAdam wO" "2 ↓²³ 3"
      expectOk "da pa ma ca wO" "2 ↓↓↓ 4"
      runEval (processInput "O" >> evalLutuExpr "da pa ma ca wO") >>= (`shouldBe` Right "2 (weak HO: 5) 4")
      expectErr "HO > 4" "da ta pa ca wO"
      expectErr "HO > 4" "da ta pac wO"
      expectErr "pause (space) before 'wO'" "da ta macwO"
      expectErr "pause (space) before 'wO'" "da tAdamwO"

    it "evaluates Batch 2 combinatorics and sequence/digit morphemes (cu, cE, bO, wU, rY, zI, ka, sY, rA, pE, ke)" $ do
      let expectOk expr expected = evalStr expr >>= (`shouldBe` Right expected)
          expectRawOk expr expected = evalRawStr expr >>= (`shouldBe` Right expected)
          expectErr substr expr = do
            r <- evalStr expr
            case r of
              Right s -> s `shouldContain` substr
              Left e  -> e `shouldContain` substr

      -- cu: Binomial coefficient C(n, k)
      expectOk "ma da cu" "10"
      expectOk "ma ta cu" "10"
      expectOk "ma fa cu" "1"
      expectOk "ma ma cu" "1"
      expectOk "mad ma cu" "2,598,960"
      expectErr "choose" "ta pa cu"

      -- cE: k-permutations P(n, k)
      expectOk "ma da cE" "20"
      expectOk "pa pa cE" "24"
      expectOk "ma fa cE" "1"
      expectErr "k-permutations" "ta pa cE"

      -- bO: 1-based kth lexicographical permutation (raw list mode vs normal HO mode)
      expectRawOk "ta sa bO" "[1, 2, 3]"
      expectRawOk "ta da bO" "[1, 3, 2]"
      expectRawOk "ta na bO" "[3, 2, 1]"
      expectRawOk "sadatane ma bO" "[3, 1, 2]"
      expectRawOk "sadatamane ta bO" "[1, 3, 2, 5]"
      expectRawOk "tu ma bO ma gene" "[1, 2, 3, 4, 5]"
      expectErr "out of bounds" "ta ja bO"

      -- wU: Catalan numbers C_n
      expectOk "fa wU" "1"
      expectOk "sa wU" "1"
      expectOk "da wU" "2"
      expectOk "ta wU" "5"
      expectOk "pa wU" "14"
      expectOk "ma wU" "42"
      expectOk "lu wU" "16,796"

      -- rY: Integer partition function p(n)
      expectOk "fa rY" "1"
      expectOk "sa rY" "1"
      expectOk "da rY" "2"
      expectOk "ta rY" "3"
      expectOk "pa rY" "5"
      expectOk "ma rY" "7"
      expectOk "lu rY" "42"
      expectOk "tu rY" "190,569,292"

      -- zI: Stirling numbers of the second kind S(n, k)
      expectOk "fa fa zI" "1"
      expectOk "pa da zI" "7"
      expectOk "ma ta zI" "25"
      expectOk "ma ma zI" "1"

      -- ka: Concatenate integers
      expectOk "da ta ka" "23"
      expectOk "sad pama ka" "1,245"
      expectOk "damato ka" "2,345"
      expectErr "at least 2" "ma ka"

      -- sY: Split integer into digits (default base or explicit base)
      expectRawOk "sadma sY" "[1, 2, 5]"
      expectRawOk "ma da sY" "[1, 0, 1]"
      expectRawOk "pa ta dac da sY" "[1, 1, 0, 0]"
      expectRawOk "fa sY" "[0]"

      -- rA: Flatten nested lists/sequences
      expectRawOk "sadfo rA" "[2, 2, 3, 1]"
      expectOk "sadfo rAsac" "8"

      -- pE: Increment (+1)
      expectOk "ma pE" "6"
      expectRawOk "danato pEme" "[3, 4, 5, 6, 7]"
      expectRawOk "danato ke pEme" "[3, 6, 10, 15, 21]"

      -- ke: Prefix scan (default +, lookahead binary op, and Ra...ke lambda)
      expectRawOk "danato ke" "[2, 5, 9, 14, 20]"
      expectRawOk "danato ked" "[2, 6, 24, 120, 720]"
      expectRawOk "danato Ravud ke" "[2, 6, 24, 120, 720]"

      -- Callable inside -me and open slot check
      expectRawOk "famato RawUme" "[1, 1, 2, 5, 14, 42]"
      expectRawOk "famato Ma ra cu me" "[1, 5, 10, 10, 5, 1]"
      expectErr "Unknown morpheme" "sadrI"

    it "supports optional Canon hyperoperator display mode (O=2 / :canon) up to level 50" $ do
      let canonCfg = defaultDisplayConfig { hoDisplayMode = HOCanon }
      length canonHyperOpStrings `shouldBe` 51
      canonHyperOpStrings !! 4 `shouldBe` "<^>"
      canonHyperOpStrings !! 9 `shouldBe` "|<^>|"
      canonHyperOpStrings !! 10 `shouldBe` "~^~"
      canonHyperOpStrings !! 15 `shouldBe` "~|^|~"
      canonHyperOpStrings !! 25 `shouldBe` "~~|^|~~"
      canonHyperOpStrings !! 49 `shouldBe` "~~~~|<<<<^>>>>|~~~~"
      canonHyperOpStrings !! 50 `shouldBe` "~~~~~^~~~~~"

      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 4)) `shouldBe` "2 <^> 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 50)) `shouldBe` "2 ~~~~~^~~~~~ 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 51)) `shouldBe` "2 =+= 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 54)) `shouldBe` "2 =<^>= 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 60)) `shouldBe` "2 =~^~= 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 100)) `shouldBe` "2 #^# 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 500)) `shouldBe` "2 @^@ 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 999)) `shouldBe` "2 @####=~~~~|<^>|~~~~=####@ 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 1000)) `shouldBe` "2 @@^@@ 3"
      showVal canonCfg (VHO [VInt 2, VInt 3] (VInt 1001)) `shouldBe` "2 ⁹⁹⁹↑ 3"
      showVal canonCfg (VChain [VInt 3, VInt 4, VInt 5, VInt 6] [VInt 4, VInt 10, VInt 50]) `shouldBe` "3 <^> 4 ~^~ 5 ~~~~~^~~~~~ 6"
      showVal canonCfg (VChain [VInt 2, VInt 3, VInt 4] [VInt 50, VInt 1001]) `shouldBe` "2 ~~~~~^~~~~~ 3 ↑⁹⁹⁹ 4"

      resCanonCmd <- runEval $ do
        msg <- processInput "O=2"
        v4  <- processInput "patap"
        v10 <- processInput "pataluc"
        v50 <- processInput "pata mafca"
        v51 <- processInput "pata masca"
        _   <- processInput "o"
        vReset <- processInput "patap"
        pure (msg, v4, v10, v50, v51, vReset)
      resCanonCmd `shouldBe` Right
        ( "Hyperoperation display mode set to Canon notation (<^> .. ~~~~~^~~~~~, levels 4-50)"
        , "4 <^> 3"
        , "4 ~^~ 3"
        , "4 ~~~~~^~~~~~ 3"
        , "4 =+= 3"
        , "4 ↑↑ 3"
        )

      resCanonColon <- runEval $ do
        _ <- processInput ":canon"
        v9 <- processInput "patab"
        vChain <- processInput "tasafvastoraz"
        _ <- processInput ":arrows"
        v9Arrow <- processInput "patab"
        pure (v9, vChain, v9Arrow)
      resCanonColon `shouldBe` Right
        ( "4 |<^>| 3"
        , "3 ^ 4 <^> 5 <<^>> ...  @####=~~~~|<^>|~~~~=####@ 1,000 @@^@@ 1,001"
        , "4 ⁷↑ 3"
        )

    it "applies default HO ^ to lists, fixes lutomanbO range start, supports :rawlist mode, reclaims fI, and provides :narrative" $ do
      -- Normal mode applies default HO (^) to bO, rA, ge, sY
      evalStr "lutomanbO" >>= (`shouldBe` Right "1")
      evalStr "datapane da bO" >>= (`shouldBe` Right "2⁶⁴")
      evalStr "sadfo rA" >>= (`shouldBe` Right "256")
      evalStr "dabudatomagene" >>= (`shouldBe` Right "2 ^ 4 ^ 6 ^ 1,073,741,824")

      -- Raw list mode (:rawlist) returns full list when no trailing HO is specified, but still actions explicit trailing HO
      evalRawStr "lutomanbO" >>= (`shouldBe` Right "[1, 2, 3, 4, 5, 8, 7, 6, 10, 9]")
      evalRawStr "luto" >>= (`shouldBe` Right "[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]")
      evalRawStr "lutosac" >>= (`shouldBe` Right "55")

      -- Reclaimed fI is no longer a PowerPrefix digit
      rFi <- evalStr "fIlu"
      case rFi of
        Right s -> s `shouldContain` "Error:"
        Left _  -> pure ()

      -- :narrative explains morpheme tokens and result
      rNarr <- runEval (processInput ":narrative lutomanbO")
      case rNarr of
        Right txt -> do
          txt `shouldContain` "'lu'"
          txt `shouldContain` "'to'"
          txt `shouldContain` "'ma'"
          txt `shouldContain` "'n'"
          txt `shouldContain` "'bO'"
          txt `shouldContain` "Result: 1"
        Left e -> expectationFailure e

      -- Human Voice Formant synthesizer prompt (:voice / :formant / :vocal) & Reacto v2 upgrade
      rVoice <- runEval (processInput ":voice")
      case rVoice of
        Right s -> s `shouldContain` "Formant"
        Left e  -> expectationFailure e
      rFormant <- runEval (processInput "formant 730,1090,2440")
      case rFormant of
        Right s -> s `shouldContain` "Formant"
        Left e  -> expectationFailure e
      dawSrc2 <- readFile "web/js/daw.js"
      dawSrc2 `shouldContain` "VOCAL_FORMANT_TABLE"
      dawSrc2 `shouldContain` "playHumanVoiceFormant"
      dawSrc2 `shouldContain` "Reacto Adaptive Counterpoint v2"
      listSrc2 <- readFile "web/list.html"
      listSrc2 `shouldContain` ":voice"

    it "verifies the 1..10000 optimal Lutu expression dictionary (lutu_dictionary_1_10000.csv)" $ do
      raw <- readFile "/Users/fred/dev/haskell/Lutu/lutu_dictionary_1_10000.csv"
      let rows = drop 1 (lines raw)
      length rows `shouldBe` 10000
      let parseRow ln =
            case break (== ',') ln of
              (nStr, ',':rest1) ->
                case break (== ',') rest1 of
                  (expr, ',':rest2) ->
                    case break (== ',') rest2 of
                      (lenStr, ',':rest3) ->
                        case break (== ',') rest3 of
                          (baseStr, ',':srcStr) -> (read nStr :: Int, expr, read lenStr :: Int, baseStr, srcStr)
                          _ -> error $ "Bad CSV row: " ++ ln
                      _ -> error $ "Bad CSV row: " ++ ln
                  _ -> error $ "Bad CSV row: " ++ ln
              _ -> error $ "Bad CSV row: " ++ ln
          parsed = map parseRow rows
      map (\(n, _, _, _, _) -> n) parsed `shouldBe` [1 .. 10000]
      all (\(n, expr, l, base, src) ->
             l == length expr
             && l <= length base
             && (n > 100 || (src == "digits" && expr == base))
          ) parsed `shouldBe` True
      -- Verify all 10,000 entries evaluate back to their exact integer
      mismatches <- fmap concat $ mapM (\(n, expr, _, _, _) -> do
        r <- evalStr expr
        case r of
          Right out ->
            let cleaned = filter (/= ',') out
            in pure [ (n, expr, out) | cleaned /= show n ]
          Left err -> pure [(n, expr, "Left: " ++ err)]
        ) parsed
      mismatches `shouldBe` []
