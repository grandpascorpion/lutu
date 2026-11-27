{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE FlexibleContexts #-}

module LutuRepl (runEval, runRepl, processInput, helpString) where

import LutuDefines (minEvalPower, maxEvalPower, CommaMode(..), HODisplayMode(..), consonants)
import LutuMorphemes (evalLutuExpr, narrateLutuExpr, stripWhitespace, getMorphemeMeta) 

import LutuState ( Eval, debugInit, disableDebug, enableDebugToFile, enableDebugToExprFile, enableDebugStdout, setDebugDir, getDebugDir, readCacheFromFile
                 , saveCacheToFile, setEvalUBPowerOf10, disableTokenDisplay, enableTokenDisplay
                 , initialEvalState, runEval, inWebMode, getCacheFileName, setCacheFileName, getDebugFileName, setDebugFileName, FileStatus(..)
                 , getExprHistory, getExprCache, getFromExprCache, getLastCommand, getResultCache, purgeCaches, saveOffExprAndResult, saveLastExpr
                 , setCommaMode, setHODisplayMode, getMaxRangeTermsDisplayed, setMaxRangeTermsDisplayed, getRawListMode, setRawListMode, throwLutuError
                 )

import Control.Monad (foldM, when)
import Control.Monad.State (liftIO, put, get, gets)
import Text.Read (readMaybe)
import Data.Char (isDigit, isSpace, toLower, toUpper, isAlpha, digitToInt)
import Data.Maybe (isJust)
import Data.List (intercalate, isPrefixOf)
import Data.List.Split (splitOn)
import System.Exit (exitSuccess)
import System.FilePath ((</>))

--------------------------------------------------------------------------------
runRepl :: IO ()
runRepl = do 
  result <- runEval repl
  case result of 
    Left e  -> putStrLn ("Error: " ++ e)
    Right _ -> pure ()

repl :: Eval ()
repl = do
  liftIO $ putStrLn helpString
  put initialEvalState
  loop

-----------------------
data NumberParse = NumberNotInRange Integer | NumberInRange Int | NonNumber 
                   deriving (Show, Eq)

parseEvalUB :: String -> NumberParse
parseEvalUB s =
  case readMaybe s of
    Just n -> if n >= minEvalPower && n <= maxEvalPower
              then NumberInRange n
              else NumberNotInRange $ fromIntegral n
    _      -> NonNumber

helpString :: String
helpString = "\n" ++ (intercalate "\n\t" ss) ++ "\n"
             where ss = [ "LUTU Repl Input Guide:"
                        , ""
                        , "A        : Short for Again, meaning replay the last expression"
                        , "B=<file> : Set default deBug file name (default: debug.out)"
                        , "b        : Get default debug file name"
                        , "C        : Print expression cache"
                        , "c        : Print result cache"
                        , "D        : Enable debugging information to STDOUT"
                        , "D=       : Enable debugging to expr-specific file(s) (Same as below but you omit <file>)"
                        , "D=<file> : Enable debugging to <file> (which also resets the default debug file name)"
                        , "d        : Disable debugging"
                        , "H        : Display this help message"
                        , "h        : Print expression history"
                        , "K=<file> : Set default cache file name (default: lutu.cache)"
                        , "k        : Get default cache file name"
                        , "M        : Reset to default comma mode (equivalent to M=0: non-array commas enabled, array/range internal commas disabled)"
                        , "M=<0..3> : Set Comma Formatting Mode (0: M=0 [Default], 1: Auto-Semicolon, 2: Double-space comma, 3: Force Semicolon)"
                        , "m        : Disable ALL thousand-separator commas"
                        , "N        : Get max range/chain terms displayed (default: 10)"
                        , "N=<n>    : Set max range/chain terms displayed to <n> (>= 1)"
                        , "O / O=1  : Set Hyperoperation Display Mode to '(HO: n)' text notation"
                        , "O=2      : Set Hyperoperation Display Mode to Canon notation (<^> .. ~~~~~^~~~~~, levels 4-50)"
                        , "o / O=0  : Reset Hyperoperation Display Mode to standard arrow+superscript (↑ⁿ⁻²) [Default]"
                        , "P/p      : Purge the caches"
                        , "Q/q      : Quit (Only quits from command line"
                        , "R        : Read in the cache (or R=<filename> to read from that file)"
                        , "S        : Save the cache (or S=<filename> to save to that file)"
                        , "T        : Enable token display"
                        , "t        : Disable token display"
                        , "Y=<dir>  : Set debug/cache directorY (default: ./debug)"
                        , "y        : Get debug/cache directory\n"
                        , "Positive Integer (" ++ show minEvalPower ++ "-" ++ show maxEvalPower ++ "):"
                        , "           Exp such that 10 ^ exp is the direct evaulation upper bound).  Note: Setting this purges the cache.\n"
                        , "Otherwise: Input will try to be interpreted as a word in the Lutu language\n"
                        , "Notes: All whitespace is stripped from input"
                        , "       Multiple commands can be executed by separating them with commas" 
                        ]

-------------------------------------------
-------------------------------------------
responseToEmptyInput :: String
responseToEmptyInput = "No Input Provided"

loop :: Eval ()
loop = do
  liftIO $ putStrLn "\n========================================\nEnter expression(s):"
  rawLine <- liftIO getLine
  liftIO $ putStrLn ""
  resp <- processInput rawLine

  if resp == responseToEmptyInput
  then pure ()
  else (liftIO $ putStrLn resp)

  loop 

processInput :: String -> Eval String
processInput line = do 
  let trimmed = dropWhile isSpace line
  let lowerInput = map (\c -> if c >= 'A' && c <= 'Z' then toEnum (fromEnum c + 32) else c) trimmed
  let isAddFave = isPrefixOf ":addfave" lowerInput || isPrefixOf ":addfav" lowerInput || isPrefixOf "addfave" lowerInput || isPrefixOf "addfav" lowerInput
  let isDelFave = isPrefixOf ":delfave" lowerInput || isPrefixOf ":delfav" lowerInput || isPrefixOf "delfave" lowerInput || isPrefixOf "delfav" lowerInput
  let isFavesCmd = lowerInput `elem` [":favorites", "favorites", ":faves", "faves", ":favs", "favs"]
  if isAddFave
    then let arg = dropWhile isSpace (dropWhile (not . isSpace) trimmed)
             items = splitFaveItems arg
         in return $ formatAddFaveResult items
  else if isDelFave
    then let arg = dropWhile isSpace (dropWhile (not . isSpace) trimmed)
             items = splitFaveItems arg
         in return $ formatDelFaveResult items
  else if isFavesCmd
    then return "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  else if isPrefixOf ":morpheme" lowerInput || isPrefixOf "morpheme" lowerInput
    then let arg = dropWhile isSpace (dropWhile (not . isSpace) trimmed)
         in case words arg of
              [m] -> return $ formatMorphemeInfo m
              _   -> return "Usage: :morpheme <morpheme> (e.g. :morpheme pa)"
  else if lowerInput `elem` [":matrix", "matrix", ":table", "table"]
    then return formatMorphemeMatrix
  else if lowerInput `elem` [":rawlist", "rawlist", ":raw", "raw"]
    then do
      cur <- getRawListMode
      let nxt = not cur
      setRawListMode nxt
      return $ "Raw list mode " ++ (if nxt then "ON (default trailing HO skipped for list/range results)" else "OFF (default HO ^ applied)")
  else if lowerInput `elem` [":rawlist on", "rawlist on", ":raw on", "raw on", ":rawlist true", ":rawlist 1"]
    then do
      setRawListMode True
      return "Raw list mode ON (default trailing HO skipped for list/range results)"
  else if lowerInput `elem` [":rawlist off", "rawlist off", ":raw off", "raw off", ":rawlist false", ":rawlist 0"]
    then do
      setRawListMode False
      return "Raw list mode OFF (default HO ^ applied)"
  else if isPrefixOf ":narrative" lowerInput || isPrefixOf "narrative " lowerInput || lowerInput == "narrative"
       || isPrefixOf ":narr" lowerInput || isPrefixOf "narr " lowerInput || lowerInput == "narr"
    then let arg = dropWhile isSpace (dropWhile (not . isSpace) trimmed)
         in narrateLutuExpr arg
  else if isPrefixOf ":audio " trimmed || isPrefixOf ":loadwav " trimmed || isPrefixOf ":audiotrack " trimmed
    then let p = dropWhile isSpace (dropWhile (/= ' ') trimmed)
         in if null p
              then return "🎵 Usage: :audio <path_to_audio_file>"
              else return $ "🎵 Loading audio track from path: " ++ p
  else if let bare = dropWhile (== ':') lowerInput
              pfxMatch kw = isPrefixOf kw bare &&
                            let rest = drop (length kw) bare
                                afterDigits = dropWhile isDigit rest
                            in null afterDigits || isSpace (head afterDigits)
          in any pfxMatch ["voice", "formant", "vocal", "vow"]
    then return $ "🗣️ Human Voice Formant Synthesizer active (" ++ trimmed ++ ")"
  else if lowerInput == ":list" || lowerInput == "list" || lowerInput == ":prompts" || lowerInput == ":list window" || lowerInput == ":list standalone" || lowerInput == ":list pop" || lowerInput == ":list popup" || lowerInput == ":prompts window"
    then return "📋 Special Audio Prompts Directory opened in separate window"
  else if lowerInput == "clean" || isPrefixOf "clean " lowerInput
    then let arg = dropWhile isSpace (drop 5 lowerInput)
         in case words arg of
              ["master"]   -> return "✨ All Master effects reset to zero (Volume, Tempo & Panning preserved)"
              ["track", t] -> return $ "✨ All effects on Track " ++ t ++ " reset to zero (Volume, Tempo & Panning preserved)"
              [t]          -> return $ "✨ All effects on Track " ++ t ++ " reset to zero (Volume, Tempo & Panning preserved)"
              []           -> return "✨ All effects on Master and tracks reset to zero (Volume, Tempo & Panning preserved)"
              _            -> return "✨ All effects reset to zero (Volume, Tempo & Panning preserved)"
  else if lowerInput == "reset" || isPrefixOf "reset " lowerInput
    then let arg = dropWhile isSpace (drop 5 lowerInput)
         in case words arg of
              ["master"]   -> return "🔄 Master factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
              ["track", t] -> return $ "🔄 Track " ++ t ++ " factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
              [t]          -> return $ "🔄 Track " ++ t ++ " factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
              []           -> return "🔄 Master and all tracks factory reset to defaults"
              _            -> return "🔄 Factory reset to defaults completed"
  else do 
    let trim s = reverse (dropWhile (`elem` " \t\r\n") (reverse (dropWhile (`elem` " \t\r\n") s)))
        subExprs = filter (not . null) $ map trim $ splitOn "," line
    results <- mapM processInputImpl subExprs
    let combined = zip3 [1 :: Int ..] subExprs results

    pure $ if length combined <= 1
           then case results of
                  []    -> responseToEmptyInput
                  (r:_) -> r
           else intercalate "\n\n" $ map formatResult combined
  where formatResult (n, expr, result) = show n ++ ") " ++ expr ++ ": " ++ result

processInputImpl :: String -> Eval String
processInputImpl line =
  case stripWhitespace line of
    "A"          -> replayLastCmd
    ('B':'=':fp) -> setDefaultDebugNameCmd fp
    "b"          -> getDefaultDebugNameCmd
    "C"          -> showExprCacheCmd
    "c"          -> showResultCacheCmd
    "D"          -> enableDebugStdoutCmd
    ('D':'=':fp) -> enableDebugFileCmd fp
    "d"          -> disableDebugCmd
    "H"          -> return helpString
    "h"          -> showHistoryCmd
    ('K':'=':fp) -> setDefaultCacheNameCmd fp
    "k"          -> getDefaultCacheNameCmd
    "M"          -> setCommaModeCmd CommaNoArray
    "m"          -> setCommaModeCmd CommaAllDisabled
    "M=0"        -> setCommaModeCmd CommaNoArray
    "M=1"        -> setCommaModeCmd CommaArrayAutoSemi
    "M=2"        -> setCommaModeCmd CommaArrayDoubleSpace
    "M=3"        -> setCommaModeCmd CommaArrayForceSemi
    "N"          -> getMaxRangeTermsDisplayedCmd
    ('N':'=':s)  -> setMaxRangeTermsDisplayedCmd s
    ('N':s) | not (null s) && all isDigit s -> setMaxRangeTermsDisplayedCmd s
    "O"          -> setHODisplayModeCmd HOText
    "O=1"        -> setHODisplayModeCmd HOText
    "O=2"        -> setHODisplayModeCmd HOCanon
    "O=0"        -> setHODisplayModeCmd HOArrows
    "o"          -> setHODisplayModeCmd HOArrows
    "P"          -> purgeCachesCmd
    "p"          -> purgeCachesCmd
    "Q"          -> quitCmd
    "q"          -> quitCmd
    "R"          -> readCacheCmdDflt
    ('R':'=':fp) -> readCacheCmd fp
    "S"          -> saveCacheCmdDflt
    ('S':'=':fp) -> saveCacheCmd fp
    "T"          -> enableTokenDisplayCmd
    "t"          -> disableTokenDisplayCmd
    ('Y':'=':dr) -> setDebugDirCmd dr
    "y"          -> getDebugDirCmd
    (':' : rest) -> handleColonPrompt (':' : rest)
    expr | isCustomIsoPrompt expr -> handleCustomIsorhythm expr
    expr ->
      let lower = map (\c -> if c >= 'A' && c <= 'Z' then toEnum (fromEnum c + 32) else c) expr
      in case lookupPromptMsg (':' : lower) of
           Just _  -> handleColonPrompt (':' : lower)
           Nothing ->
             let (base, digits) = span (not . isDigit) lower
             in if not (null digits) && ((length digits <= 2 && digits /= "0" && digits /= "00") || digits == "100")
                  then case lookupPromptMsg (':' : base) of
                         Just _  -> handleColonPrompt (':' : lower)
                         Nothing -> evalCatchallCmd expr
                  else evalCatchallCmd expr

handleColonPrompt :: String -> Eval String
handleColonPrompt rawCmd = do
  let cmd = map (\c -> if c >= 'A' && c <= 'Z' then toEnum (fromEnum c + 32) else c) rawCmd
  case words cmd of
    (c : _) | c `elem` [":addfave", ":addfav", "addfave", "addfav"] ->
      let arg = dropWhile isSpace (dropWhile (not . isSpace) (dropWhile isSpace rawCmd))
          items = splitFaveItems arg
      in return $ formatAddFaveResult items
    (c : _) | c `elem` [":delfave", ":delfav", "delfave", "delfav"] ->
      let arg = dropWhile isSpace (dropWhile (not . isSpace) (dropWhile isSpace rawCmd))
          items = splitFaveItems arg
      in return $ formatDelFaveResult items
    [c] | c `elem` [":favorites", "favorites", ":favs", "favs", ":faves", "faves"] ->
      return "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
    [c] | c `elem` [":matrix", "matrix", ":table", "table"] ->
      return formatMorphemeMatrix
    [c] | c `elem` [":ho", "ho"] ->
      setHODisplayModeCmd HOText
    [c] | c `elem` [":arrows", "arrows", ":arrow", "arrow"] ->
      setHODisplayModeCmd HOArrows
    [c] | c `elem` [":canon", "canon"] ->
      setHODisplayModeCmd HOCanon
    [c] | c `elem` [":rawlist", "rawlist", ":raw", "raw"] -> do
      cur <- getRawListMode
      let nxt = not cur
      setRawListMode nxt
      return $ "Raw list mode " ++ (if nxt then "ON (default trailing HO skipped for list/range results)" else "OFF (default HO ^ applied)")
    [c, arg] | c `elem` [":rawlist", "rawlist", ":raw", "raw"], map toLower arg `elem` ["on", "true", "1"] -> do
      setRawListMode True
      return "Raw list mode ON (default trailing HO skipped for list/range results)"
    [c, arg] | c `elem` [":rawlist", "rawlist", ":raw", "raw"], map toLower arg `elem` ["off", "false", "0"] -> do
      setRawListMode False
      return "Raw list mode OFF (default HO ^ applied)"
    (c : rest) | c `elem` [":narrative", "narrative", ":narr", "narr"] ->
      narrateLutuExpr (unwords rest)
    (c : rest) | c `elem` [":morpheme", "morpheme"] ->
      case rest of
        [m] -> return $ formatMorphemeInfo m
        _   -> return "Usage: :morpheme <morpheme> (e.g. :morpheme pa)"
    [":shepard", "tone"] -> return "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
    (":clean" : rest)  -> case rest of
      ["master"]   -> return "✨ All Master effects reset to zero (Volume, Tempo & Panning preserved)"
      ["track", t] -> return $ "✨ All effects on Track " ++ t ++ " reset to zero (Volume, Tempo & Panning preserved)"
      [t]          -> return $ "✨ All effects on Track " ++ t ++ " reset to zero (Volume, Tempo & Panning preserved)"
      []           -> return "✨ All effects on Master and tracks reset to zero (Volume, Tempo & Panning preserved)"
      _            -> return "✨ All effects reset to zero (Volume, Tempo & Panning preserved)"
    (":reset" : rest)  -> case rest of
      ["master"]   -> return "🔄 Master factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
      ["track", t] -> return $ "🔄 Track " ++ t ++ " factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
      [t]          -> return $ "🔄 Track " ++ t ++ " factory reset to defaults (Volume, Tempo, Panning & all effects reset)"
      []           -> return "🔄 Master and all tracks factory reset to defaults"
      _            -> return "🔄 Factory reset to defaults completed"
    _ -> case lookupPromptMsg cmd of
      Just msg -> return msg
      Nothing
        | isCustomIsoPrompt cmd -> handleCustomIsorhythm rawCmd
        | otherwise ->
            -- Check for prompt with 1 to 3 digit seed (1-100)
            let (base, digits) = span (not . isDigit) cmd
            in if not (null digits) && ((length digits <= 2 && digits /= "0" && digits /= "00") || digits == "100")
                 then case lookupPromptMsg base of
                        Just msg -> return $ msg ++ " (variation seed " ++ digits ++ ")"
                        Nothing  -> evalCatchallCmd rawCmd
                 else evalCatchallCmd rawCmd

lookupPromptMsg :: String -> Maybe String
lookupPromptMsg p = case p of
  ":pause"            -> Just "⏸️ Audio engine paused (frozen in place)"
  ":p"                -> Just "⏸️ Audio engine paused (frozen in place)"
  ":resume"           -> Just "🔊 Audio engine resumed"
  ":techno"           -> Just "⚡ 4/4 136 BPM Techno Layer added to A/V Studio tracks"
  ":mary"             -> Just "🐑 'Mary Had A Little Lamb' Layer added to A/V Studio tracks"
  ":monks"            -> Just "🧘 Tibetan Gyuto Tantric Monks Overtone Drone playing"
  ":gyuto"            -> Just "🧘 Tibetan Gyuto Tantric Monks Overtone Drone playing"
  ":thunder"          -> Just "⛈️ Thunder & Lightning atmospheric shockwave playing"
  ":lightning"        -> Just "⛈️ Thunder & Lightning atmospheric shockwave playing"
  ":rain"             -> Just "🌧️ Rain atmosphere with micro-droplets playing"
  ":wind"             -> Just "🌬️ Howling whistling wind gusts playing"
  ":whale"            -> Just "🐋 Whale song organic vocalization playing"
  ":metal"            -> Just "🔨 Loud metallic anvil & plate percussion playing"
  ":anvil"            -> Just "🔨 Loud metallic anvil & plate percussion playing"
  ":zappa"            -> Just "🎶 Frank Zappa-style polyrhythmic rosewood marimba tuplets playing"
  ":marimba"          -> Just "🎶 Frank Zappa-style polyrhythmic rosewood marimba tuplets playing"
  ":isorhythm"        -> Just "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)..."
  ":iso"              -> Just "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)..."
  ":ligeti"           -> Just "👻 György Ligeti / Penderecki micropolyphonic choral cluster cloud playing"
  ":penderecki"       -> Just "👻 Krzysztof Penderecki microtonal string/choral sound mass playing"
  ":choir"            -> Just "👻 Spooky choral formant cluster cloud playing"
  ":voice"            -> Just "🗣️ Human Voice 3-Formant Vocal Tract Synthesizer playing (F1/F2/F3 vowels)"
  ":formant"          -> Just "🗣️ Human Voice 3-Formant Vocal Tract Synthesizer playing (F1/F2/F3 vowels)"
  ":vocal"            -> Just "🗣️ Human Voice 3-Formant Vocal Tract Synthesizer playing (F1/F2/F3 vowels)"
  ":cloud"            -> Just "👻 Microtonal atmospheric vocal cluster cloud playing"
  ":spooky"           -> Just "👻 Spooky micropolyphonic choir texture playing"
  ":whitehouse"       -> Just "⚡ Whitehouse extreme power electronics / synth screech playing"
  ":todie"            -> Just "⚡ Whitehouse 'To Die' screaming analog synthesizer noise playing"
  ":whitewhip"        -> Just "⚡ Whitehouse 'The White Whip' punishing harsh noise wall playing"
  ":throbbinggristle" -> Just "🩸 Throbbing Gristle industrial electronic texture playing"
  ":hamburgerlady"    -> Just "🩸 Throbbing Gristle 'Hamburger Lady' eerie decaying industrial tape loop playing"
  ":japanoise"        -> Just "⚡ Merzbow / Japanoise harsh noise feedback cluster playing"
  ":texas"            -> Just "🪚 Texas Chainsaw industrial metallic buzzing drone playing"
  ":chainsaw"         -> Just "🪚 Two-stroke engine chainsaw with pull-cord start and throttle revs playing"
  ":bandsaw"          -> Just "⚙️ Industrial band saw screaming through hardened steel with motor load playing"
  ":steelbandsaw"     -> Just "⚙️ Industrial band saw screaming through hardened steel with motor load playing"
  ":sawsteel"         -> Just "⚙️ Industrial band saw screaming through hardened steel with motor load playing"
  ":hat"              -> Just "🎩 Little Man summoned in waves with top hat"
  ":lochness"         -> Just "🦕 Loch Ness monster summoned in waves"
  ":nessie"           -> Just "🦕 Loch Ness monster summoned in waves"
  ":shining"          -> Just "👻 The Shining sinister Moog drone & screeching cluster playing"
  ":feedback"         -> Just "🎸 Larsen guitar/microphone acoustic feedback loop playing"
  ":larsen"           -> Just "🎸 Larsen guitar/microphone acoustic feedback loop playing"
  ":elephant"         -> Just "🐘 Elephant resonant brass trumpet vocalization playing"
  ":trumpet"          -> Just "🐘 Elephant resonant brass trumpet vocalization playing"
  ":gunshot"          -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":shot"             -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":pistol"           -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":pinkfloyd"        -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":emily"            -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":seeemilyplay"     -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":insects"          -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":insect"           -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":cicada"           -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":cricket"          -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":stockhausen"      -> Just "📡 Karlheinz Stockhausen Cologne electronic studio ring-modulated sine bursts playing"
  ":preparedpiano"    -> Just "🎹 John Cage prepared piano damped metallic bolt & screw clangs playing"
  ":cage"             -> Just "🎹 John Cage prepared piano damped metallic bolt & screw clangs playing"
  ":random"           -> Just "🎲 Pure aleatory procedural entropy audio playing"
  ":entropy"          -> Just "🎲 Pure aleatory procedural entropy audio playing"
  ":ipanema"          -> Just "🏖️ 'The Girl from Ipanema' Bossa Nova Layer playing"
  ":theremin"         -> Just "📻 Ethereal vacuum-tube Theremin heterodyne glissando playing"
  ":glassslide"       -> Just "🎸 Bottleneck glass slide acoustic/resonator guitar riff playing"
  ":slide"            -> Just "🎸 Bottleneck glass slide acoustic/resonator guitar riff playing"
  ":whammybar"        -> Just "⚡ Electric guitar whammy bar divebomb & flutter vibrato playing"
  ":whammy"           -> Just "⚡ Electric guitar whammy bar divebomb & flutter vibrato playing"
  ":list"             -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":prompts"          -> Just "📋 Special Audio Prompts Directory opened in separate window"
  "list"              -> Just "📋 Special Audio Prompts Directory opened in separate window"
  "prompts"           -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":list window"      -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":list standalone"  -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":list pop"         -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":list popup"       -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":prompts window"   -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":listwindow"       -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":liststandalone"   -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":listpop"          -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":listpopup"        -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":promptswindow"    -> Just "📋 Special Audio Prompts Directory opened in separate window"
  "listwindow"        -> Just "📋 Special Audio Prompts Directory opened in separate window"
  "promptswindow"     -> Just "📋 Special Audio Prompts Directory opened in separate window"
  ":mellotron"        -> Just "🎻 Mellotron M400 vintage magnetic tape strings playing"
  ":heroes"           -> Just "🎸 Robert Fripp 'Heroes' infinite feedback singing guitar playing"
  ":fripp"            -> Just "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing"
  ":frippertronics"   -> Just "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing"
  ":eno"              -> Just "🎹 Brian Eno ambient tape soundscape & sparse piano/bells playing"
  ":shepard"          -> Just "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
  ":shepardtone"      -> Just "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
  ":splash"           -> Just "💧 Water surface splash, bubble resonance & droplet spray playing"
  ":water"            -> Just "💧 Water surface splash, bubble resonance & droplet spray playing"
  ":plane"            -> Just "✈️ Jet aircraft taking off: rising dual turbine whistle & concussive blast playing"
  ":florianhecker"    -> Just "🔬 Florian Hecker algorithmic microsound: granular clicks & chirps playing"
  ":hecker"           -> Just "🔬 Florian Hecker algorithmic microsound: granular clicks & chirps playing"
  ":moroder"          -> Just "🪩 Giorgio Moroder 16th-note analog disco bassline with resonant Moog sweep playing"
  ":doombass"         -> Just "🎸 Doom sludge fuzz bass drone with crushing sub-harmonic distortion playing"
  ":doom"             -> Just "🎸 Doom sludge fuzz bass drone with crushing sub-harmonic distortion playing"
  ":walkingbass"      -> Just "🎻 Jazz acoustic upright walking bass with swing feel and woody resonance playing"
  ":walking"          -> Just "🎻 Jazz acoustic upright walking bass with swing feel and woody resonance playing"
  ":djent"            -> Just "⚡ 8-string palm-muted staccato djent guitar chugs with punchy attack playing"
  ":asmr"             -> Just "🎧 Binaural ASMR triggers: soft whispers, mic taps, crinkles & ear brushing playing"
  ":voltage"          -> Just "⚡ High-voltage electricity: Tesla coil arcs, crackling sparks & 60Hz transformer hum playing"
  ":seagulls"         -> Just "🐦 Coastal seagulls calling and flock cries playing"
  ":seagull"          -> Just "🐦 Coastal seagulls calling and flock cries playing"
  ":brushes"          -> Just "🥁 Jazz snare wire brush stirs, swishes and taps playing"
  ":brush"            -> Just "🥁 Jazz snare wire brush stirs, swishes and taps playing"
  ":duck"             -> Just "🦆 Mallard duck acoustic quacks and vocalizations playing"
  ":quack"            -> Just "🦆 Mallard duck acoustic quacks and vocalizations playing"
  ":kickdrum"         -> Just "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing"
  ":bassdrum"         -> Just "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing"
  ":kick"             -> Just "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing"
  ":bd"               -> Just "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing"
  ":flanger_sweep"    -> Just "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing"
  ":jet_stream"       -> Just "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing"
  ":flanger"          -> Just "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing"
  ":chiptune_arcade"  -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":bitcrush_8bit"    -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":chiptune"         -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":arcade"           -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":dalek_ringmod"    -> Just "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing"
  ":metallic_clang"   -> Just "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing"
  ":dalek"            -> Just "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing"
  ":funky_clav_wah"   -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":auto_wah_groove"  -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":clav"             -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":wah"              -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":modular_drone"    -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":buchla_bongo"     -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":modular"          -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":buchla"           -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":tibetan_singing_bowl" -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":singing_bowl"     -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":bowl"             -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":gamelan_pelog"    -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":gamelan_slendro"  -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":gamelan"          -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":pelog"            -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":slendro"          -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":whistle"          -> Just "😙 Expressive human whistling with melodic vibrato & portamento playing"
  ":whs"              -> Just "😙 Expressive human whistling with melodic vibrato & portamento playing"
  ":wsl"              -> Just "😙 Expressive human whistling with melodic vibrato & portamento playing"
  ":whi"              -> Just "😙 Expressive human whistling with melodic vibrato & portamento playing"
  ":crying"           -> Just "😭 Expressive human crying vocalization (whimpering to bawling) playing"
  ":cry"              -> Just "😭 Expressive human crying vocalization (whimpering to bawling) playing"
  ":cr"               -> Just "😭 Expressive human crying vocalization (whimpering to bawling) playing"
  ":gristleizer"      -> Just "🎛️ Carter Gristleizer VCF/VCA pulse and sweep playing"
  ":gristle"          -> Just "🎛️ Carter Gristleizer VCF/VCA pulse and sweep playing"
  ":gz"               -> Just "🎛️ Carter Gristleizer VCF/VCA pulse and sweep playing"
  ":grz"              -> Just "🎛️ Carter Gristleizer VCF/VCA pulse and sweep playing"
  ":very_friendly"    -> Just "🏭 Throbbing Gristle 'Very Friendly' industrial 16th-note analog chug playing"
  ":chug"             -> Just "🏭 Throbbing Gristle 'Very Friendly' industrial 16th-note analog chug playing"
  ":vf"               -> Just "🏭 Throbbing Gristle 'Very Friendly' industrial 16th-note analog chug playing"
  ":chg"              -> Just "🏭 Throbbing Gristle 'Very Friendly' industrial 16th-note analog chug playing"
  ":cabaret_voltaire" -> Just "📼 Cabaret Voltaire early Sheffield industrial (Nag Nag Nag / No Escape / Sluggin' Fer Jesus) playing"
  ":cv"               -> Just "📼 Cabaret Voltaire early Sheffield industrial (Nag Nag Nag / No Escape / Sluggin' Fer Jesus) playing"
  ":cabaret"          -> Just "📼 Cabaret Voltaire early Sheffield industrial (Nag Nag Nag / No Escape / Sluggin' Fer Jesus) playing"
  ":cabvol"           -> Just "📼 Cabaret Voltaire early Sheffield industrial (Nag Nag Nag / No Escape / Sluggin' Fer Jesus) playing"
  ":nagnagnag"        -> Just "📼 Cabaret Voltaire 'Nag Nag Nag' relentless fuzz-bass ostinato & Synthi sweep playing"
  ":nag"              -> Just "📼 Cabaret Voltaire 'Nag Nag Nag' relentless fuzz-bass ostinato & Synthi sweep playing"
  ":no_escape"        -> Just "📼 Cabaret Voltaire 'No Escape' motorik drum box, fuzz riff & shortwave squelch playing"
  ":noescape"         -> Just "📼 Cabaret Voltaire 'No Escape' motorik drum box, fuzz riff & shortwave squelch playing"
  ":slugging"         -> Just "📼 Cabaret Voltaire 'Sluggin' Fer Jesus' Sheffield dub-funk bassline & preacher tape cut-up playing"
  ":sluggin"          -> Just "📼 Cabaret Voltaire 'Sluggin' Fer Jesus' Sheffield dub-funk bassline & preacher tape cut-up playing"
  ":jesus"            -> Just "📼 Cabaret Voltaire 'Sluggin' Fer Jesus' Sheffield dub-funk bassline & preacher tape cut-up playing"
  ":pere_ubu"         -> Just "🎩 Pere Ubu & Allen Ravenstine (George Had a Hat / Modern Dance / Final Solution) EML 101 synth & post-punk groove playing"
  ":pereubu"          -> Just "🎩 Pere Ubu & Allen Ravenstine (George Had a Hat / Modern Dance / Final Solution) EML 101 synth & post-punk groove playing"
  ":ubu"              -> Just "🎩 Pere Ubu & Allen Ravenstine (George Had a Hat / Modern Dance / Final Solution) EML 101 synth & post-punk groove playing"
  ":allen_ravenstine" -> Just "🎛️ Allen Ravenstine (Pere Ubu) EML 101 analog synthesizer chirps, S&H bursts & sirens playing"
  ":allen"            -> Just "🎛️ Allen Ravenstine (Pere Ubu) EML 101 analog synthesizer chirps, S&H bursts & sirens playing"
  ":ravenstine"       -> Just "🎛️ Allen Ravenstine (Pere Ubu) EML 101 analog synthesizer chirps, S&H bursts & sirens playing"
  ":george_had_a_hat" -> Just "🎩 Pere Ubu 'George Had a Hat' (1982) off-kilter post-punk groove & Ravenstine EML synth chirps playing"
  ":georgehadahat"    -> Just "🎩 Pere Ubu 'George Had a Hat' (1982) off-kilter post-punk groove & Ravenstine EML synth chirps playing"
  ":george"           -> Just "🎩 Pere Ubu 'George Had a Hat' (1982) off-kilter post-punk groove & Ravenstine EML synth chirps playing"
  ":bailing_man"      -> Just "🎩 Pere Ubu 'Song of the Bailing Man' (1982) avant post-punk & Ravenstine EML synth playing"
  ":song_of_the_bailing_man" -> Just "🎩 Pere Ubu 'Song of the Bailing Man' (1982) avant post-punk & Ravenstine EML synth playing"
  ":modern_dance"     -> Just "🏭 Pere Ubu 'The Modern Dance' (1978) industrial train screech & EML oscillator sync sirens playing"
  ":final_solution"   -> Just "⚡ Pere Ubu 'Final Solution' (1976) garage-punk fuzz-bass drive & twin-oscillator divebombs playing"
  ":neubauten"        -> Just "🔩 Einstürzende Neubauten scrap-metal spring-tank percussion, power-drill noise & Bargeld vocal shriek playing"
  ":einsturzende"     -> Just "🔩 Einstürzende Neubauten scrap-metal spring-tank percussion, power-drill noise & Bargeld vocal shriek playing"
  ":kollaps"          -> Just "🔩 Einstürzende Neubauten 'Kollaps' scrap-metal spring-tank percussion & Bargeld vocal shriek playing"
  ":en"               -> Just "🔩 Einstürzende Neubauten scrap-metal spring-tank percussion, power-drill noise & Bargeld vocal shriek playing"
  ":coil"             -> Just "🌘 Coil esoteric industrial: Fairlight/PPG bell chimes, ritual timpani & Horse Rotorvator brass swells playing"
  ":rotorvator"       -> Just "🌘 Coil 'Horse Rotorvator' ritual timpani, PPG bells & backwards brass swells playing"
  ":horse_rotorvator" -> Just "🌘 Coil 'Horse Rotorvator' ritual timpani, PPG bells & backwards brass swells playing"
  ":scatology"        -> Just "🌘 Coil 'Scatology' esoteric industrial chimes & subterranean bass playing"
  ":cl"               -> Just "🌘 Coil esoteric industrial: Fairlight/PPG bell chimes, ritual timpani & Horse Rotorvator brass swells playing"
  ":tdream"           -> Just "🌌 Tangerine Dream 'Phaedra / Rubycon' ratcheting Moog 960 analog sequencer & phaser Mellotron playing"
  ":tangerine_dream"  -> Just "🌌 Tangerine Dream 'Phaedra / Rubycon' ratcheting Moog 960 analog sequencer & phaser Mellotron playing"
  ":phaedra"          -> Just "🌌 Tangerine Dream 'Phaedra' ratcheting Moog 960 analog sequencer & phaser Mellotron playing"
  ":rubycon"          -> Just "🌌 Tangerine Dream 'Rubycon' ratcheting Moog 960 analog sequencer & phaser Mellotron playing"
  ":tdr"              -> Just "🌌 Tangerine Dream 'Phaedra / Rubycon' ratcheting Moog 960 analog sequencer & phaser Mellotron playing"
  ":ondesmartenot"    -> Just "🎹 Ondes Martenot (1928) bague ribbon glissando with Palme 12-string & Métallique gong resonators playing"
  ":ondes_martenot"   -> Just "🎹 Ondes Martenot (1928) bague ribbon glissando with Palme 12-string & Métallique gong resonators playing"
  ":ondes"            -> Just "🎹 Ondes Martenot (1928) bague ribbon glissando with Palme 12-string & Métallique gong resonators playing"
  ":messiaen"         -> Just "🎹 Ondes Martenot (1928) bague ribbon glissando with Palme 12-string & Métallique gong resonators playing"
  ":om"               -> Just "🎹 Ondes Martenot (1928) bague ribbon glissando with Palme 12-string & Métallique gong resonators playing"
  ":waterphone"       -> Just "💧 Richard Waters Waterphone: bowed bronze rods over water-filled steel resonator bowl playing"
  ":waters"           -> Just "💧 Richard Waters Waterphone: bowed bronze rods over water-filled steel resonator bowl playing"
  ":wp"               -> Just "💧 Richard Waters Waterphone: bowed bronze rods over water-filled steel resonator bowl playing"
  ":wph"              -> Just "💧 Richard Waters Waterphone: bowed bronze rods over water-filled steel resonator bowl playing"
  ":lee_perry"        -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":leeperry"         -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":black_ark"        -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":blackark"         -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":king_tubby"       -> Just "🎛️ King Tubby / Lee 'Scratch' Perry 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":dub"              -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":lp"               -> Just "🎛️ Lee 'Scratch' Perry Black Ark 1970s Kingston dub: heavy sub-bass, spring-tank thunderclap & Space Echo skank playing"
  ":silver_apples"    -> Just "🛸 Silver Apples (1968) Simeon 9-oscillator telegraph sweeps & Danny Taylor tribal pulse playing"
  ":silverapples"     -> Just "🛸 Silver Apples (1968) Simeon 9-oscillator telegraph sweeps & Danny Taylor tribal pulse playing"
  ":oscillations"     -> Just "🛸 Silver Apples 'Oscillations' (1968) Simeon 9-oscillator telegraph sweeps & tribal pulse playing"
  ":simeon"           -> Just "🛸 Silver Apples (1968) Simeon 9-oscillator telegraph sweeps & Danny Taylor tribal pulse playing"
  ":sa"               -> Just "🛸 Silver Apples (1968) Simeon 9-oscillator telegraph sweeps & Danny Taylor tribal pulse playing"
  ":shortwave"        -> Just "📻 Cold War Shortwave Numbers Station (The Conet Project): interval chimes, heterodyne whistle & cipher voice playing"
  ":numbers_station"  -> Just "📻 Cold War Shortwave Numbers Station (The Conet Project): interval chimes, heterodyne whistle & cipher voice playing"
  ":conet"            -> Just "📻 Cold War Shortwave Numbers Station (The Conet Project): interval chimes, heterodyne whistle & cipher voice playing"
  ":lincolnshire"     -> Just "📻 Cold War Shortwave Numbers Station (Lincolnshire Poacher): interval chimes, heterodyne whistle & cipher voice playing"
  ":sw"               -> Just "📻 Cold War Shortwave Numbers Station (The Conet Project): interval chimes, heterodyne whistle & cipher voice playing"
  ":drwho"            -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop bass gallop & wobbulator glissando playing"
  ":doctor_who"       -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop gallop & wobbulator glissando playing"
  ":delia"            -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop gallop & wobbulator glissando playing"
  ":radiophonic"      -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop gallop & wobbulator glissando playing"
  ":bbc"              -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop gallop & wobbulator glissando playing"
  ":dw"               -> Just "🌀 BBC Radiophonic Workshop / Delia Derbyshire (1963): spliced tape-loop gallop & wobbulator glissando playing"
  ":tee"              -> Just "🚂 Kraftwerk 'Trans-Europe Express' (1977) metallic rail rhythm, Synthanorma sequence & Orchestron choir playing"
  ":transeurope"      -> Just "🚂 Kraftwerk 'Trans-Europe Express' (1977) metallic rail rhythm, Synthanorma sequence & Orchestron choir playing"
  ":trans_europe_express" -> Just "🚂 Kraftwerk 'Trans-Europe Express' (1977) metallic rail rhythm, Synthanorma sequence & Orchestron choir playing"
  ":kraftwerk"        -> Just "🚂 Kraftwerk 'Trans-Europe Express' (1977) metallic rail rhythm, Synthanorma sequence & Orchestron choir playing"
  ":kw"               -> Just "🚂 Kraftwerk 'Trans-Europe Express' (1977) metallic rail rhythm, Synthanorma sequence & Orchestron choir playing"
  ":halleluwah"       -> Just "🥁 Can 'Halleluwah / Tago Mago' (1971) Jaki Liebezeit funk-mantra drumming, Czukay tape splice & ring-mod organ playing"
  ":hallewah"         -> Just "🥁 Can 'Halleluwah / Tago Mago' (1971) Jaki Liebezeit funk-mantra drumming, Czukay tape splice & ring-mod organ playing"
  ":can"              -> Just "🥁 Can 'Halleluwah / Tago Mago' (1971) Jaki Liebezeit funk-mantra drumming, Czukay tape splice & ring-mod organ playing"
  ":tago_mago"        -> Just "🥁 Can 'Tago Mago' (1971) Jaki Liebezeit funk-mantra drumming, Czukay tape splice & ring-mod organ playing"
  ":vitamin_c"        -> Just "🥁 Can 'Vitamin C / Ege Bamyasi' (1972) Jaki Liebezeit funk-mantra drumming & organ stabs playing"
  ":hal"              -> Just "🥁 Can 'Halleluwah / Tago Mago' (1971) Jaki Liebezeit funk-mantra drumming, Czukay tape splice & ring-mod organ playing"
  ":autobahn"         -> Just "🛣️ Kraftwerk 'Autobahn' (1974) Minimoog octave-chug bass, Doppler car pass & soaring flute/synth melody playing"
  ":ab"               -> Just "🛣️ Kraftwerk 'Autobahn' (1974) Minimoog octave-chug bass, Doppler car pass & soaring flute/synth melody playing"
  ":neu"              -> Just "⚡ Neu! 'Hallogallo' (1972) Klaus Dinger 4/4 Apache motorik beat & Michael Rother phased guitar drone playing"
  ":hallogallo"       -> Just "⚡ Neu! 'Hallogallo' (1972) Klaus Dinger 4/4 Apache motorik beat & Michael Rother phased guitar drone playing"
  ":motorik"          -> Just "⚡ Neu! 'Hallogallo' (1972) Klaus Dinger 4/4 Apache motorik beat & Michael Rother phased guitar drone playing"
  ":krautrock"        -> Just "⚡ Neu! (1972–1975) Krautrock motorik beat & Michael Rother phased guitar drone playing"
  ":kraut"            -> Just "⚡ Neu! (1972–1975) Krautrock motorik beat & Michael Rother phased guitar drone playing"
  ":negativland"      -> Just "🔨 Neu! 'Negativland' (1972) industrial jackhammer drill, bowed metal & cavernous motorik groove playing"
  ":fur_immer"        -> Just "⚡ Neu! 'Für Immer' (1973) hypnotic motorik drive & distorted guitar drone playing"
  ":isi"              -> Just "🌅 Neu! 'Isi / Neu! 75' (1975) soaring melodic Kosmische glide & Harmonium pads playing"
  ":seeland"          -> Just "🌅 Neu! 'Seeland' (1975) warm Kosmische Harmonium pads & clean chorus guitar playing"
  ":neu75"            -> Just "🌅 Neu! 'Neu! 75' (1975) dual-drummer Kosmische glide & proto-punk motorik playing"
  ":hero"             -> Just "🔥 Neu! 'Hero' (1975) Klaus Dinger overdriven proto-punk double-snare motorik surge playing"
  ":kerosene"         -> Just "🎸 Steve Albini 'Kerosene' (Big Black 1986) aluminum-neck guitar drone, searing tritone riffs & Roland drum machine playing"
  ":ker"              -> Just "🎸 Steve Albini 'Kerosene' (Big Black 1986) aluminum-neck guitar drone, searing tritone riffs & Roland drum machine playing"
  ":passing"          -> Just "🎸 Steve Albini 'Passing Complexion' (Big Black 1986) razor-sharp guitar scrapes, buzzsaw overdrive & jagged syncopations playing"
  ":pass"             -> Just "🎸 Steve Albini 'Passing Complexion' (Big Black 1986) razor-sharp guitar scrapes, buzzsaw overdrive & jagged syncopations playing"
  ":passing_complexion" -> Just "🎸 Steve Albini 'Passing Complexion' (Big Black 1986) razor-sharp guitar scrapes, buzzsaw overdrive & jagged syncopations playing"
  ":albini"           -> Just "🎸 Steve Albini guitar sound across Big Black & Shellac (Kerosene / Passing Complexion / Bad Penny / Prayer to God) playing"
  ":steve_albini"     -> Just "🎸 Steve Albini guitar sound across Big Black & Shellac (Kerosene / Passing Complexion / Bad Penny / Prayer to God) playing"
  ":bigblack"         -> Just "🎸 Big Black (Steve Albini) aluminum-neck guitar clang, copper-pick bite & Roland drum machine playing"
  ":shellac"          -> Just "🎸 Shellac (Steve Albini) Travis Bean TB1000S, Intersound IVP preamp & explosive dynamic tension playing"
  ":bad_penny"        -> Just "🎸 Big Black 'Bad Penny' industrial noise-rock grinding power riff playing"
  ":badpenny"         -> Just "🎸 Big Black 'Bad Penny' industrial noise-rock grinding power riff playing"
  ":chrome"           -> Just "🚀 Chrome (Damon Edge & Helios Creed) space-punk acid fuzz guitar, machine loops & alien sirens playing"
  ":half_machine"     -> Just "🚀 Chrome 'Half Machine Lip Moves' (1979) space-punk acid fuzz guitar, machine loops & alien sirens playing"
  ":alien_soundtracks" -> Just "🚀 Chrome 'Alien Soundtracks' (1977) space-punk acid fuzz guitar, machine loops & alien sirens playing"
  ":alien"            -> Just "🚀 Chrome 'Alien Soundtracks' space-punk acid fuzz guitar, machine loops & alien sirens playing"
  ":helios"           -> Just "🚀 Chrome (Helios Creed) acid fuzz guitar feedback & sci-fi space-punk playing"
  ":damon_edge"       -> Just "🚀 Chrome (Damon Edge) tape loop cutups, machine rhythm & alien sirens playing"
  ":chr"              -> Just "🚀 Chrome (Damon Edge & Helios Creed) space-punk acid fuzz guitar, machine loops & alien sirens playing"
  ":siren"            -> Just "🚨 Emergency Siren: European two-tone horn, wailing alarm, ambulance Yelp & air raid klaxon playing"
  ":fire_engine"      -> Just "🚒 Fire Engine: European two-tone Martinshorn / US mechanical siren wail & diesel rumble playing"
  ":fire_alarm"       -> Just "🚨 Fire Alarm: Code-3 temporal evacuation claxon horn & school bell alarm playing"
  ":ambulance"        -> Just "🚑 Ambulance: Rapid electronic Yelp/Wail siren with Doppler shift playing"
  ":air_raid"         -> Just "📢 Air Raid Siren: Cold War civil defense mechanical siren spin-up groan & peak wail playing"
  ":alarm"            -> Just "🚨 Emergency warning siren and evacuation claxon playing"
  ":sir"              -> Just "🚨 Emergency Siren: European two-tone horn, wailing alarm, ambulance Yelp & air raid klaxon playing"
  ":fe"               -> Just "🚒 Fire Engine: European two-tone Martinshorn / US mechanical siren wail & diesel rumble playing"
  ":fa"               -> Just "🚨 Fire Alarm: Code-3 temporal evacuation claxon horn & school bell alarm playing"
  ":ambl"             -> Just "🚑 Ambulance: Rapid electronic Yelp/Wail siren with Doppler shift playing"
  ":ara"              -> Just "📢 Air Raid Siren: Cold War civil defense mechanical siren spin-up groan & peak wail playing"
  ":helicopter"       -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":chopper"          -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":copter"           -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":heli"             -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":hlc"              -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":chp"              -> Just "🚁 Helicopter: Concussive rotor blade chop, turboshaft jet engine whine & Doppler flyby playing"
  ":washing_machine"  -> Just "🧺 Washing Machine: Rhythmic agitation motor cycles, sloshing water & high-speed spin cycle whine playing"
  ":washer"           -> Just "🧺 Washing Machine: Rhythmic agitation motor cycles, sloshing water & high-speed spin cycle whine playing"
  ":dishwasher"       -> Just "🍽️ Dishwasher: Rotating spray arms, pressurized water jets & circulation pump hum playing"
  ":dish_washer"      -> Just "🍽️ Dishwasher: Rotating spray arms, pressurized water jets & circulation pump hum playing"
  ":appliances"       -> Just "🧺 Domestic Appliances: Washing machine agitation/spin cycles & dishwasher rotating water sprayers playing"
  ":appliance"        -> Just "🧺 Domestic Appliances: Washing machine agitation/spin cycles & dishwasher rotating water sprayers playing"
  ":wash"             -> Just "🧺 Washing Machine: Rhythmic agitation motor cycles, sloshing water & high-speed spin cycle whine playing"
  ":dwash"            -> Just "🍽️ Dishwasher: Rotating spray arms, pressurized water jets & circulation pump hum playing"
  ":wm"               -> Just "🧺 Washing Machine: Rhythmic agitation motor cycles, sloshing water & high-speed spin cycle whine playing"
  -- Short 1-3 letter / acronym prompt aliases
  ":tec"              -> Just "⚡ 4/4 136 BPM Techno Layer added to A/V Studio tracks"
  ":tc"               -> Just "⚡ 4/4 136 BPM Techno Layer added to A/V Studio tracks"
  ":mry"              -> Just "🐑 'Mary Had A Little Lamb' Layer added to A/V Studio tracks"
  ":my"               -> Just "🐑 'Mary Had A Little Lamb' Layer added to A/V Studio tracks"
  ":mnk"              -> Just "🧘 Tibetan Gyuto Tantric Monks Overtone Drone playing"
  ":gy"               -> Just "🧘 Tibetan Gyuto Tantric Monks Overtone Drone playing"
  ":th"               -> Just "⛈️ Thunder & Lightning atmospheric shockwave playing"
  ":lt"               -> Just "⛈️ Thunder & Lightning atmospheric shockwave playing"
  ":rn"               -> Just "🌧️ Rain atmosphere with micro-droplets playing"
  ":wd"               -> Just "🌬️ Howling whistling wind gusts playing"
  ":wn"               -> Just "🌬️ Howling whistling wind gusts playing"
  ":wh"               -> Just "🐋 Whale song organic vocalization playing"
  ":met"              -> Just "🔨 Loud metallic anvil & plate percussion playing"
  ":mt"               -> Just "🔨 Loud metallic anvil & plate percussion playing"
  ":zap"              -> Just "🎶 Frank Zappa-style polyrhythmic rosewood marimba tuplets playing"
  ":zp"               -> Just "🎶 Frank Zappa-style polyrhythmic rosewood marimba tuplets playing"
  ":mb"               -> Just "🎶 Frank Zappa-style polyrhythmic rosewood marimba tuplets playing"
  ":ir"               -> Just "🎶 Auditioning Medieval Isorhythm (Talea Rhythm + Color Melodic Pitch Cycles)..."
  ":mel"              -> Just "🎻 Mellotron M400 vintage magnetic tape strings playing"
  ":str"              -> Just "🎻 Mellotron M400 vintage magnetic tape strings playing"
  ":ch"               -> Just "👻 Spooky choral formant cluster cloud playing"
  ":vc"               -> Just "👻 Spooky choral formant cluster cloud playing"
  ":hr"               -> Just "🎸 Robert Fripp 'Heroes' infinite feedback singing guitar playing"
  ":bw"               -> Just "🎸 Robert Fripp 'Heroes' infinite feedback singing guitar playing"
  ":fr"               -> Just "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing"
  ":fp"               -> Just "📼 Robert Fripp dual-tape-loop sound-on-sound delay playing"
  ":amb"              -> Just "🎹 Brian Eno ambient tape soundscape & sparse piano/bells playing"
  ":shp"              -> Just "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
  ":spl"              -> Just "💧 Water surface splash, bubble resonance & droplet spray playing"
  ":wt"               -> Just "💧 Water surface splash, bubble resonance & droplet spray playing"
  ":lig"              -> Just "👻 György Ligeti / Penderecki micropolyphonic choral cluster cloud playing"
  ":pen"              -> Just "👻 Krzysztof Penderecki microtonal string/choral sound mass playing"
  ":cld"              -> Just "👻 Microtonal atmospheric vocal cluster cloud playing"
  ":spk"              -> Just "👻 Spooky micropolyphonic choir texture playing"
  ":whh"              -> Just "⚡ Whitehouse extreme power electronics / synth screech playing"
  ":td"               -> Just "⚡ Whitehouse 'To Die' screaming analog synthesizer noise playing"
  ":ww"               -> Just "⚡ Whitehouse 'The White Whip' punishing harsh noise wall playing"
  ":tg"               -> Just "🩸 Throbbing Gristle industrial electronic texture playing"
  ":hl"               -> Just "🩸 Throbbing Gristle 'Hamburger Lady' eerie decaying industrial tape loop playing"
  ":jn"               -> Just "⚡ Merzbow / Japanoise harsh noise feedback cluster playing"
  ":tx"               -> Just "🪚 Texas Chainsaw industrial metallic buzzing drone playing"
  ":cs"               -> Just "🪚 Two-stroke engine chainsaw with pull-cord start and throttle revs playing"
  ":bs"               -> Just "⚙️ Industrial band saw screaming through hardened steel with motor load playing"
  ":sbs"              -> Just "⚙️ Industrial band saw screaming through hardened steel with motor load playing"
  ":shn"              -> Just "👻 The Shining sinister Moog drone & screeching cluster playing"
  ":sh"               -> Just "👻 The Shining sinister Moog drone & screeching cluster playing"
  ":fb"               -> Just "🎸 Larsen guitar/microphone acoustic feedback loop playing"
  ":lar"              -> Just "🎸 Larsen guitar/microphone acoustic feedback loop playing"
  ":el"               -> Just "🐘 Elephant resonant brass trumpet vocalization playing"
  ":tr"               -> Just "🐘 Elephant resonant brass trumpet vocalization playing"
  ":gun"              -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":sht"              -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":pst"              -> Just "💥 Gunshot supersonic shockwave and concussive blast playing"
  ":pf"               -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":em"               -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":sep"              -> Just "🌈 1967 Pink Floyd 'See Emily Play' psychedelic Farfisa organ swell playing"
  ":ins"              -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":cic"              -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":crk"              -> Just "🦗 Summer nocturnal insects & cicada stridulations playing"
  ":stk"              -> Just "📡 Karlheinz Stockhausen Cologne electronic studio ring-modulated sine bursts playing"
  ":shz"              -> Just "📡 Karlheinz Stockhausen Cologne electronic studio ring-modulated sine bursts playing"
  ":pp"               -> Just "🎹 John Cage prepared piano damped metallic bolt & screw clangs playing"
  ":cg"               -> Just "🎹 John Cage prepared piano damped metallic bolt & screw clangs playing"
  ":rnd"              -> Just "🎲 Pure aleatory procedural entropy audio playing"
  ":ent"              -> Just "🎲 Pure aleatory procedural entropy audio playing"
  ":ip"               -> Just "🏖️ 'The Girl from Ipanema' Bossa Nova Layer playing"
  ":thm"              -> Just "📻 Ethereal vacuum-tube Theremin heterodyne glissando playing"
  ":gsl"              -> Just "🎸 Bottleneck glass slide acoustic/resonator guitar riff playing"
  ":sld"              -> Just "🎸 Bottleneck glass slide acoustic/resonator guitar riff playing"
  ":whm"              -> Just "⚡ Electric guitar whammy bar divebomb & flutter vibrato playing"
  ":pl"               -> Just "✈️ Jet aircraft taking off: rising dual turbine whistle & concussive blast playing"
  ":fh"               -> Just "🔬 Florian Hecker algorithmic microsound: granular clicks & chirps playing"
  ":hck"              -> Just "🔬 Florian Hecker algorithmic microsound: granular clicks & chirps playing"
  ":mor"              -> Just "🪩 Giorgio Moroder 16th-note analog disco bassline with resonant Moog sweep playing"
  ":mr"               -> Just "🪩 Giorgio Moroder 16th-note analog disco bassline with resonant Moog sweep playing"
  ":db"               -> Just "🎸 Doom sludge fuzz bass drone with crushing sub-harmonic distortion playing"
  ":dm"               -> Just "🎸 Doom sludge fuzz bass drone with crushing sub-harmonic distortion playing"
  ":wb"               -> Just "🎻 Jazz acoustic upright walking bass with swing feel and woody resonance playing"
  ":wkb"              -> Just "🎻 Jazz acoustic upright walking bass with swing feel and woody resonance playing"
  ":dj"               -> Just "⚡ 8-string palm-muted staccato djent guitar chugs with punchy attack playing"
  ":as"               -> Just "🎧 Binaural ASMR triggers: soft whispers, mic taps, crinkles & ear brushing playing"
  ":vlt"              -> Just "⚡ High-voltage electricity: Tesla coil arcs, crackling sparks & 60Hz transformer hum playing"
  ":elc"              -> Just "⚡ High-voltage electricity: Tesla coil arcs, crackling sparks & 60Hz transformer hum playing"
  ":sg"               -> Just "🐦 Coastal seagulls calling and flock cries playing"
  ":br"               -> Just "🥁 Jazz snare wire brush stirs, swishes and taps playing"
  ":dk"               -> Just "🦆 Mallard duck acoustic quacks and vocalizations playing"
  ":qk"               -> Just "🦆 Mallard duck acoustic quacks and vocalizations playing"
  ":kd"               -> Just "🥁 Drummer bass drum instrument: punchy to feathered to boomy playing"
  ":fl"               -> Just "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing"
  ":flg"              -> Just "✈️ Jet Flanger: Resonant comb-filtered sub-bass sweep & jet whoosh playing"
  ":chi"              -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":arc"              -> Just "👾 8-Bit Chiptune Arcade: Quantized pulse-wave arpeggio & retro game SFX playing"
  ":dlk"              -> Just "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing"
  ":rm"               -> Just "🛸 Dalek Ring Modulator: Robotic speech formant & inharmonic metallic bell clangs playing"
  ":clv"              -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":fcw"              -> Just "🎛️ Funky Clavinet Wah: Envelope-follower resonant auto-wah funk groove playing"
  ":mod"              -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":bch"              -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":md"               -> Just "🎛️ Buchla Modular Drone: West Coast FM bongo plucks & generative vactrol texture playing"
  ":tsb"              -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":sb"               -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":bwl"              -> Just "🧘 Tibetan Singing Bowl: Bronze acoustic bell overtones & meditative rim friction playing"
  ":gam"              -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":pel"              -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":sln"              -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":gp"               -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":gs"               -> Just "🏮 Indonesian Gamelan Ensemble: Bronze metallophone kotekan & ombak beating playing"
  ":addfave"          -> Just "⭐ Usage: :addfave <expression_or_prompt>"
  ":addfav"           -> Just "⭐ Usage: :addfave <expression_or_prompt>"
  "addfave"           -> Just "⭐ Usage: :addfave <expression_or_prompt>"
  "addfav"            -> Just "⭐ Usage: :addfave <expression_or_prompt>"
  ":delfave"          -> Just "🗑️ Usage: :delfave <expression_or_prompt>"
  ":delfav"           -> Just "🗑️ Usage: :delfave <expression_or_prompt>"
  "delfave"           -> Just "🗑️ Usage: :delfave <expression_or_prompt>"
  "delfav"            -> Just "🗑️ Usage: :delfave <expression_or_prompt>"
  ":favorites"        -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  ":favs"             -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  ":faves"            -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  "favorites"         -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  "favs"              -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  "faves"             -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  ":audio"            -> Just "🎵 Audio track loader: load an audio file (.wav, .mp3) as a dedicated track"
  ":audiotrack"       -> Just "🎵 Audio track loader: load an audio file (.wav, .mp3) as a dedicated track"
  ":loadwav"          -> Just "🎵 Audio track loader: load an audio file (.wav, .mp3) as a dedicated track"
  _                   -> Nothing

splitFaveItems :: String -> [String]
splitFaveItems raw =
  let trimmed = dropWhile isSpace (reverse (dropWhile isSpace (reverse raw)))
  in if null trimmed
       then []
     else if ',' `elem` trimmed
       then filter (not . null) $ map trimOne (splitOn "," trimmed)
       else groupWords (words trimmed)
  where
    trimOne s =
      let t = dropWhile isSpace (reverse (dropWhile isSpace (reverse s)))
      in stripCmdPrefix t

    stripCmdPrefix s =
      let lower = map toLower s
      in if isPrefixOf ":addfave " lower || isPrefixOf ":addfav " lower || isPrefixOf "addfave " lower || isPrefixOf "addfav " lower
           then dropWhile isSpace (dropWhile (not . isSpace) s)
         else if isPrefixOf ":delfave " lower || isPrefixOf ":delfav " lower || isPrefixOf "delfave " lower || isPrefixOf "delfav " lower
           then dropWhile isSpace (dropWhile (not . isSpace) s)
         else s

    groupWords [] = []
    groupWords (w1:w2:rest)
      | isKnownPrompt w1 && not (null w2) && all isDigit w2 && (let n = (read w2 :: Int) in n >= 1 && n <= 100)
      = (stripCmdPrefix w1 ++ " " ++ w2) : groupWords rest
    groupWords (w:rest) = stripCmdPrefix w : groupWords rest

    isKnownPrompt p =
      let clean = map toLower (if not (null p) && head p == ':' then drop 1 p else p)
      in clean `elem` [ "albini", "steve_albini", "bigblack", "shellac", "kerosene", "ker", "passing", "pass", "passing_complexion", "badpenny", "bad_penny"
                      , "heroes", "bowie", "eno", "fripp", "berlin", "tdream", "tangerine_dream", "phaedra", "rubycon", "frankie", "froese", "mellotron"
                      , "ondesmartenot", "om", "ondes", "messiaen", "waterphone", "wp", "waters"
                      , "lee_perry", "lp", "black_ark", "king_tubby", "dub"
                      , "silver_apples", "sa", "oscillations", "simeon"
                      , "shortwave", "sw", "numbers_station", "conet", "lincolnshire"
                      , "drwho", "dw", "delia", "radiophonic", "bbc"
                      , "tee", "kw", "kraftwerk", "transeurope", "autobahn", "ab"
                      , "halleluwah", "hallewah", "can", "tago_mago", "vitamin_c", "hal"
                      , "neu", "hallogallo", "motorik", "krautrock", "kraut", "negativland", "fur_immer", "isi", "seeland", "neu75", "hero"
                      , "techno", "mary", "monks", "gyuto", "thunder", "lightning", "rain", "wind", "whale", "metal", "anvil", "zappa", "marimba"
                      , "isorhythm", "iso", "neubauten", "coil", "walkingbass", "djent", "ipanema", "moroder", "cabaret_voltaire", "cv", "nag", "no_escape", "slugging"
                      , "pere_ubu", "pereubu", "ubu", "allen_ravenstine", "allen", "ravenstine", "george_had_a_hat", "georgehadahat", "george", "bailing_man", "song_of_the_bailing_man", "modern_dance", "final_solution"
                      , "texas", "chainsaw", "chainsaw_rev", "chainsaw_idle", "chainsaw_cut", "saw", "very_friendly", "throbbing_gristle", "tg", "chug", "industrial_chug"
                      , "flute", "whistle", "medieval", "brushes", "kickdrum", "seagulls", "duck", "splash", "fireworks", "crying"
                      , "chrome", "half_machine", "alien_soundtracks", "alien", "helios", "damon_edge", "chr"
                      , "siren", "fire_engine", "fire_alarm", "ambulance", "air_raid", "alarm", "sir", "fe", "fa", "ambl", "ara"
                      , "helicopter", "chopper", "copter", "heli", "hlc", "chp"
                      , "washing_machine", "washer", "dishwasher", "dish_washer", "appliances", "appliance", "wash", "dwash", "wm"
                      , "voice", "formant", "vocal", "vow"
                      ]

formatAddFaveResult :: [String] -> String
formatAddFaveResult [] = "⭐ Usage: :addfave <expression_or_prompt>"
formatAddFaveResult [x] = "⭐ Added '" ++ x ++ "' to favorites"
formatAddFaveResult xs = "⭐ Added " ++ show (length xs) ++ " items to favorites: " ++ intercalate ", " xs

formatDelFaveResult :: [String] -> String
formatDelFaveResult [] = "🗑️ Usage: :delfave <expression_or_prompt>"
formatDelFaveResult [x] = "🗑️ Removed '" ++ x ++ "' from favorites"
formatDelFaveResult xs = "🗑️ Removed " ++ show (length xs) ++ " items from favorites: " ++ intercalate ", " xs

setCommaModeCmd :: CommaMode -> Eval String
setCommaModeCmd cm = do
  setCommaMode cm
  purgeCaches
  case cm of
    CommaNoArray          -> return "Comma mode set to M=0 (Default: non-array commas enabled, array/range internal commas disabled)"
    CommaAllDisabled      -> return "Comma mode set to m (ALL commas disabled everywhere)"
    CommaArrayAutoSemi    -> return "Comma mode set to M=1 (Array/range internal commas enabled with Auto-Semicolon)"
    CommaArrayDoubleSpace -> return "Comma mode set to M=2 (Array/range internal commas enabled with Double-Space Comma)"
    CommaArrayForceSemi   -> return "Comma mode set to M=3 (Array/range internal commas enabled with Force Semicolon)"

setHODisplayModeCmd :: HODisplayMode -> Eval String
setHODisplayModeCmd mode = do
  setHODisplayMode mode
  purgeCaches
  case mode of
    HOText   -> return "Hyperoperation display mode set to '(HO: n)' text notation"
    HOCanon  -> return "Hyperoperation display mode set to Canon notation (<^> .. ~~~~~^~~~~~, levels 4-50)"
    HOArrows -> return "Hyperoperation display mode set to standard arrow+superscript (↑ⁿ⁻²)"

getMaxRangeTermsDisplayedCmd :: Eval String
getMaxRangeTermsDisplayedCmd = do
  n <- getMaxRangeTermsDisplayed
  return $ "Max range terms displayed (N): " ++ show n

setMaxRangeTermsDisplayedCmd :: String -> Eval String
setMaxRangeTermsDisplayedCmd raw =
  case readMaybe raw of
    Just n | n >= 1 -> do
      setMaxRangeTermsDisplayed n
      purgeCaches
      return $ "Max range terms displayed (N) set to " ++ show n
    _ -> return $ "Invalid value for N: '" ++ raw ++ "'. Expected a positive integer (>= 1)."

-- A
replayLastCmd :: Eval String
replayLastCmd = do
  lc <- getLastCommand
  case lc of
    Nothing -> return "No previous input to replay"
    Just c  -> do 
                 resp <- evalLutuExpr c
                 return resp

-- B : set default deBug file name
setDefaultDebugNameCmd :: String ->  Eval String
setDefaultDebugNameCmd fp | null fp   = return "The file name passed was blank.  Try again"
                           | otherwise = do
                                           setDebugFileName fp
                                           return $ "Setting the debug file name to: " ++ fp

-- b: get default deBug file name
getDefaultDebugNameCmd :: Eval String
getDefaultDebugNameCmd = do
                            fp <- getDebugFileName
                            return $ "The default debug file name is: " ++ show fp

-- C
showExprCacheCmd :: Eval String
showExprCacheCmd = do
  st <- get
  let cache = getExprCache st
  return $ "Expression Cache:\n\n\t" ++ intercalate "\n\n\t" (map (\(e,r) -> "Command: " ++ e ++ "\n\tResult: " ++ r) cache)

-- c
showResultCacheCmd :: Eval String
showResultCacheCmd = do
  st <- get
  let cache = getResultCache st
  return $ "Result Cache:\n\n\t" ++ intercalate "\n\n\t" (map (\(r,e) -> "Result: " ++ r ++ "\n\tCommand: " ++ e) cache)

-- D
enableDebugStdoutCmd :: Eval String
enableDebugStdoutCmd = do
  enableDebugStdout
  return "Debugging enabled (stdout) ..."

enableDebugFileCmd :: String -> Eval String
enableDebugFileCmd fp
  | null fp = do
      enableDebugToExprFile
      dr <- getDebugDir
      return $ "Sending debug info to expr-specific files in debug directory: " ++ show dr ++ " ..."
  | otherwise = do
      dr <- getDebugDir
      let path = dr </> fp
      enableDebugToFile fp
      return $ "Appending debug info to " ++ path ++ " ..."

-- d
disableDebugCmd :: Eval String
disableDebugCmd = do
  disableDebug
  return "Debugging disabled\n"

-- h
showHistoryCmd :: Eval String
showHistoryCmd = do
  st <- get
  let hist = getExprHistory st
  return $ "Expression History:\n\n\t" ++ intercalate "\n\t" (map (\(n,(e,r)) -> show n ++ ". " ++ e ++ " => " ++ r) (zip nats hist))
  where nats :: [Integer]
        nats = [1..]

-- K: Set (as in cache)
setDefaultCacheNameCmd :: String -> Eval String
setDefaultCacheNameCmd fp
  | null fp   = return "The file name passed was blank.  Try again" 
  | otherwise = do
                  setCacheFileName fp
                  return $ "Setting default cache file name to: " ++ fp ++ " ..."

-- k: Get (as in cache)
getDefaultCacheNameCmd :: Eval String
getDefaultCacheNameCmd = do
                           fp <- getCacheFileName
                           return $ "The default debug file name is: " ++ show fp ++ " ..."

-- P
purgeCachesCmd :: Eval String
purgeCachesCmd = do
  purgeCaches
  return "Purging caches...\n"

-- Q/q
quitCmd :: Eval String
quitCmd = do
            isWeb <- inWebMode
            if isWeb
            then return "Can't quit in web mode.  Refresh page if you wish to restart ..."
            else do
                   liftIO $ putStrLn "Quitting ...\n"
                   liftIO exitSuccess
-- R
readCacheCmdDflt :: Eval String
readCacheCmdDflt = do
                     cf <- getCacheFileName
                     readCacheCmd cf

readCacheCmd :: String -> Eval String
readCacheCmd fp  = do
                     dr <- getDebugDir
                     let path = dr </> fp
                     fs <- readCacheFromFile path
                     case fs of
                       Found     -> return $ "Reading result cache from: " ++ show path ++ " and creating expression cache based on it ..."
                       NotFound  -> return $ "Result cache at " ++ show path ++ " not found!"
                       Corrupted -> return $ "Result cache at " ++ show path ++ " could not be read in.  Corrupted or file format change? ..."

-- S
saveCacheCmdDflt :: Eval String 
saveCacheCmdDflt = do
                     cf <- getCacheFileName
                     saveCacheCmd cf

saveCacheCmd :: String -> Eval String
saveCacheCmd fp = do
                    dr <- getDebugDir
                    let path = dr </> fp
                    rs <- saveCacheToFile path
                    case rs of
                      Nothing  -> return $ "Saved result cache to: " ++ show path ++ " ..."
                      Just err -> return $ "Problem saving cache to: " ++ show path ++ ". Error: " ++ show err ++ " ..."

-- T
enableTokenDisplayCmd :: Eval String
enableTokenDisplayCmd = do
  enableTokenDisplay
  return "Token display enabled\n"

-- t
disableTokenDisplayCmd :: Eval String
disableTokenDisplayCmd = do
  disableTokenDisplay
  return "Token display disabled\n"

-- Y
setDebugDirCmd :: String -> Eval String
setDebugDirCmd dr
  | null dr   = return "Debug directory must be specified\n"
  | otherwise = do
      setDebugDir dr
      return $ "Debug directory set to " ++ dr ++ " ..."

-- y 
getDebugDirCmd :: Eval String
getDebugDirCmd = do 
                   dr <- getDebugDir
                   return $ "The debug directory is: " ++ show dr ++ " ..."

-- Everything else is interpreted as a lutu expression or an integer
evalCatchallCmd :: String -> Eval String
evalCatchallCmd expr =
  if length expr == 0 
  then return responseToEmptyInput 
  else 
     case parseEvalUB expr of
       NumberInRange n    -> do
                               setEvalUBPowerOf10 n
                               purgeCaches
                               return $ "Cache purged. Evaluation upper bound set to 10^" ++ show n ++ " ..."
       NumberNotInRange n -> return $ "Number passed in for power of 10 evaluation (" ++ show n ++ ") but it was outside the legal range" 
       NonNumber          -> evalLutuExprCmd expr

evalLutuExprCmd :: String -> Eval String
evalLutuExprCmd expr = do
  cached <- gets (getFromExprCache expr)
  case cached of
    Just r  -> return ("(cached) " ++ r)
    Nothing -> do
      saveLastExpr expr
      debugMsg <- debugInit
      resp <- evalLutuExpr expr
      msg  <- saveOffExprAndResult expr resp
      return $ debugMsg ++ msg

--------------------------------------------------------------------------------
-- Custom Isorhythm Parsing & Cycle Analysis (iso-<color>-<talea>[-<inst>][-<tempo>])
--------------------------------------------------------------------------------
isCustomIsoPrompt :: String -> Bool
isCustomIsoPrompt str =
  let s = map toLower (filter (not . isSpace) str)
      sNoColon = if not (null s) && head s == ':' then tail s else s
  in "iso-" `isPrefixOf` sNoColon || "isorhythm-" `isPrefixOf` sNoColon

data CustomIsoInfo = CustomIsoInfo
  { isoNotes      :: [String]
  , isoTalea      :: [Int]
  , isoInstrument :: String
  , isoTempo      :: Maybe Double
  , isoVolumes    :: Maybe [Double]
  , isoCycleNotes :: Int
  , isoCycle16ths :: Int
  } deriving (Show, Eq)

handleCustomIsorhythm :: String -> Eval String
handleCustomIsorhythm raw = do
  case parseCustomIsorhythm raw of
    Left err   -> throwLutuError err
    Right info -> return $ formatCustomIsorhythmInfo info

parseCustomIsorhythm :: String -> Either String CustomIsoInfo
parseCustomIsorhythm raw = do
  let s = filter (not . isSpace) raw
      sLower = map toLower s
      sNoColon = if not (null sLower) && head sLower == ':' then tail sLower else sLower
      sNoColonRaw = if not (null s) && head s == ':' then tail s else s
      (prefix, suffixRaw) = if "isorhythm-" `isPrefixOf` sNoColon
                              then ("isorhythm-", drop 10 sNoColonRaw)
                              else if "iso-" `isPrefixOf` sNoColon
                                     then ("iso-", drop 4 sNoColonRaw)
                                     else ("", sNoColonRaw)
  if null prefix
    then Left "Expected prompt starting with 'iso-' or 'isorhythm-'"
    else do
      let rawSegs = splitOn "-" suffixRaw
          dropTrailingEmpty [] = []
          dropTrailingEmpty [""] = []
          dropTrailingEmpty (x:xs) = x : dropTrailingEmpty xs
          segs = dropTrailingEmpty rawSegs
      case segs of
        [] -> Left "Isorhythm command cannot be empty. Format: iso-<color>-<talea>[-<instrument>][-<tempo>][-<volumes>]"
        [_] -> Left "Missing talea duration sequence. Format: iso-<color>-<talea>[-<instrument>][-<tempo>][-<volumes>]"
        (colorPart : taleaPart : extraParts) -> do
          when (null colorPart) $ Left "Color pitch sequence cannot be empty"
          when (null taleaPart) $ Left "Talea duration sequence cannot be empty"
          when (length extraParts > 3) $ Left "Too many hyphen-separated parameters in isorhythm command"
          notes <- parseColorNotes colorPart
          talea <- parseTaleaDurations taleaPart
          let nColor = length notes
              nTalea = length talea
          (inst, tempo, vols) <- parseExtraIsoParams nColor nTalea extraParts
          let baseCycle = (nColor * nTalea) `div` gcd nColor nTalea
              cycleNotes = case vols of
                Just vs | not (null vs) ->
                  let nV = length vs
                  in (baseCycle * nV) `div` gcd baseCycle nV
                _ -> baseCycle
              stepDur i =
                let t = talea !! (i `mod` nTalea)
                    c = notes !! (i `mod` nColor)
                in if t == 0
                     then 0
                     else case c of
                       ('R':restDigits) | not (null restDigits) ->
                         case reads restDigits of
                           [(r, "")] -> r
                           _         -> 1
                       "R" -> 1
                       _   -> t
              cycle16ths = sum [stepDur i | i <- [0 .. cycleNotes - 1]]
          return $ CustomIsoInfo notes talea inst tempo vols cycleNotes cycle16ths

parseColorNotes :: String -> Either String [String]
parseColorNotes [] = Left "Color pitch sequence cannot be empty"
parseColorNotes str = go str []
  where
    go [] acc = if null acc then Left "Color must contain at least one note" else Right (reverse acc)
    go (c:cs) acc
      | c `elem` "rR_" =
          let (digits, rest) = span isDigit cs
              restToken = if null digits then "R" else "R" ++ digits
          in go rest (restToken : acc)
      | toLower c `elem` ['a'..'g'] =
          let letter = toUpper c
              (accidental, cs') = case cs of
                ('#':rest) -> ("#", rest)
                ('b':rest) -> ("b", rest)
                _          -> ("", cs)
              (octDigits, cs'') = span isDigit cs'
              oct = if null octDigits then "4" else octDigits
          in if not (null octDigits) && length octDigits > 1
               then Left ("Invalid octave digit in color: " ++ octDigits)
               else case cs'' of
                 (sign:restCents) | toLower sign `elem` "mp" ->
                   let (centsDigits, restFinal) = span isDigit restCents
                   in if null centsDigits
                        then Left ("Missing cents digits after '" ++ [sign] ++ "' in microtonal note")
                        else go restFinal ((letter : accidental ++ oct ++ [toLower sign] ++ centsDigits) : acc)
                 _ -> go cs'' ((letter : accidental ++ oct) : acc)
      | otherwise = Left ("Invalid character in isorhythm color pitch sequence: '" ++ [c] ++ "'")

parseTaleaDurations :: String -> Either String [Int]
parseTaleaDurations [] = Left "Talea duration sequence cannot be empty"
parseTaleaDurations str
  | ':' `elem` str =
      let parts = splitOn ":" str
      in if any null parts
           then Left "Empty duration found between colons in talea"
           else do
             nums <- mapM parseNum parts
             if all (== 0) nums
               then Left "Talea must contain at least one duration greater than 0"
               else Right nums
  | otherwise =
      if not (all isDigit str)
        then Left ("Talea must contain only digits or colons, got: " ++ str)
        else do
          let nums = map digitToInt str
          if all (== 0) nums
            then Left "Talea must contain at least one duration greater than 0"
            else Right nums
  where
    parseNum s = case reads s of
      [(n, "")] | n >= 0 -> Right n
      _                 -> Left ("Invalid non-negative integer duration in talea: '" ++ s ++ "'")

parseExtraIsoParams :: Int -> Int -> [String] -> Either String (String, Maybe Double, Maybe [Double])
parseExtraIsoParams nNotes nTaleaSteps = foldM step ("organ", Nothing, Nothing)
  where
    step (curInst, curTempo, curVols) part
      | isVolumeParam curTempo part = case parseIsoVolumes part of
          Left err   -> Left err
          Right vols -> if isJust curVols
                          then Left "Volumes specified more than once in isorhythm prompt"
                          else Right (curInst, curTempo, Just vols)
      | all isDigit part = case reads part of
          [(t, "")] | t > 0 -> if isJust curTempo
                                 then Left "Quarter note tempo specified more than once"
                                 else Right (curInst, Just (fromIntegral (t :: Int)), curVols)
          _ -> Left ("Invalid tempo value in isorhythm prompt: " ++ part)
      | isDouble part = case reads part of
          [(t, "")] | t > 0 -> if isJust curTempo
                                 then Left "Quarter note tempo specified more than once"
                                 else Right (curInst, Just t, curVols)
          _ -> Left ("Invalid tempo value in isorhythm prompt: " ++ part)
      | all (\c -> isAlpha c || c == '_' || isDigit c) part =
          let norm = map toLower part
              supportedInsts =
                [ "organ", "portative", "portative_organ"
                , "lute", "harp"
                , "recorder", "wooden_recorder", "flute"
                , "vielle", "fiddle"
                , "crumhorn"
                , "shawm"
                , "sackbut", "trombone"
                , "hurdygurdy", "hurdy_gurdy", "hurdy", "organistrum"
                , "dulcimer", "psaltery"
                , "voice", "choir", "motet"
                , "albini", "steve_albini", "bigblack", "shellac", "kerosene"
                , "fripp", "frippertronics"
                , "mellotron", "strings"
                , "theremin"
                , "moog", "minimoog"
                , "ondes", "ondesmartenot"
                , "chug"
                , "marimba", "zappa"
                , "audio", "sample", "imported", "wav"
                ]
              isAudioInst s = "audio" `isPrefixOf` s || "sample" `isPrefixOf` s || "track" `isPrefixOf` s || s `elem` ["imported", "wav"]
          in if curInst /= "organ"
               then Left "Instrument specified more than once in isorhythm prompt"
               else if norm `notElem` supportedInsts && not (isAudioInst norm)
                 then Left ("Unsupported isorhythm instrument: '" ++ part ++ "'. Supported: organ, lute, recorder, vielle, crumhorn, shawm, sackbut, hurdygurdy, dulcimer, voice, albini, fripp, mellotron, theremin, moog, ondes, chug, marimba, audio, sample")
                 else Right (norm, curTempo, curVols)
      | otherwise = Left ("Unrecognized isorhythm parameter: '" ++ part ++ "'")

    isVolumeParam curTempo s =
      ':' `elem` s || (isJust curTempo && all isDigit s && (length s == nNotes || length s == nTaleaSteps))

    isDouble s = case reads s :: [(Double, String)] of
      [(_, "")] -> True
      _         -> False

parseIsoVolumes :: String -> Either String [Double]
parseIsoVolumes [] = Left "Volume sequence cannot be empty"
parseIsoVolumes str
  | ':' `elem` str =
      let parts = splitOn ":" str
      in if any null parts
           then Left "Empty volume found between colons"
           else do
             nums <- mapM parseVol parts
             Right (normalizeVolumes nums)
  | all isDigit str =
      let nums = map (fromIntegral . digitToInt) str
      in Right (normalizeVolumes nums)
  | otherwise = Left ("Invalid volume sequence: '" ++ str ++ "'")
  where
    parseVol s = case reads s of
      [(v, "")] | v >= 0 -> Right (v :: Double)
      _                  -> Left ("Invalid volume number: '" ++ s ++ "'")

    normalizeVolumes nums
      | null nums = []
      | all (<= 1.0) nums = nums
      | all (<= 10.0) nums && all isInteger nums = map (/ 10.0) nums
      | otherwise = map (/ 100.0) nums
      where
        isInteger n = n == fromInteger (round n)

formatCustomIsorhythmInfo :: CustomIsoInfo -> String
formatCustomIsorhythmInfo (CustomIsoInfo notes talea inst tempo vols cNotes c16ths) =
  "📜 Isorhythm: Color=[" ++ intercalate ", " notes ++ "] (" ++ show (length notes) ++ " notes), " ++
  "Talea=[" ++ intercalate ", " (map show talea) ++ "] (" ++ show (length talea) ++ " steps, " ++ show (sum talea) ++ " 16ths), " ++
  "Cycle=" ++ show cNotes ++ " notes (" ++ show c16ths ++ " 16ths), " ++
  "Instrument=" ++ capitalize inst ++
  (case tempo of
    Just t  ->
      let (r :: Int) = round t
      in ", Quarter Note Tempo=" ++ (if fromIntegral r == t then show r else show t) ++ " BPM"
    Nothing -> "") ++
  (case vols of
    Just vs -> ", Volumes=[" ++ intercalate ", " (map formatVol vs) ++ "]"
    Nothing -> "")
  where
    capitalize [] = []
    capitalize (x:xs) = toUpper x : xs
    formatVol v =
      let pct :: Int
          pct = round (v * 100)
      in show pct ++ "%"

--------------------------------------------------------------------------------
-- Morpheme Table & Dictionary Inspection (:matrix, :table, :morpheme)
--------------------------------------------------------------------------------
formatMorphemeMatrix :: String
formatMorphemeMatrix =
  let cList = filter (/= 'v') consonants
      v1 = ["a", "e", "i", "o", "u", "y"]
      v2 = ["A", "E", "I", "O", "U", "Y"]
      pad s n = s ++ replicate (max 0 (n - length s)) ' '
      row c = pad [c] 2 ++ " | " ++ unwords (map (\v -> pad (c : v) 3) v1) ++ " | " ++ unwords (map (\v -> pad (c : v) 3) v2) ++ " |  " ++ [c]
      header = "   | Bank 1: a e i o u y   | Bank 2: A E I O U Y   | Trunc\n"
            ++ "---+-----------------------+-----------------------+------\n"
      rows = unlines (map row cList)
  in "📜 Lutu Phonotactic Morpheme Matrix (19 Consonants × 12 Vowels):\n" ++ header ++ rows

formatMorphemeInfo :: String -> String
formatMorphemeInfo m = case getMorphemeMeta m of
  Just (cat, desc, arity) ->
    "Morpheme '" ++ m ++ "': Category=" ++ cat ++ " • Description=" ++ desc ++ " • Arity=" ++ show arity
  Nothing ->
    "Morpheme '" ++ m ++ "': Not found in standard morpheme dictionary"



