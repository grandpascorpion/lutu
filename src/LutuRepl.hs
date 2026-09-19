{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE FlexibleContexts #-}

module LutuRepl (runEval, runRepl, processInput, helpString) where

import LutuDefines (minEvalPower, maxEvalPower, CommaMode(..))
import LutuMorphemes (evalLutuExpr, stripWhitespace) 

import LutuState ( Eval, debugInit, disableDebug, enableDebugToFile, enableDebugToExprFile, enableDebugStdout, setDebugDir, getDebugDir, readCacheFromFile
                 , saveCacheToFile, setEvalUBPowerOf10, disableTokenDisplay, enableTokenDisplay, setEvalMinPowerOf10
                 , initialEvalState, runEval, inWebMode, getCacheFileName, setCacheFileName, getDebugFileName, setDebugFileName, FileStatus(..)
                 , getExprHistory, getExprCache, getFromExprCache, getLastCommand, getResultCache, purgeCaches, saveOffExprAndResult, saveLastExpr
                 , setCommaMode
                 )

import Control.Monad.State (liftIO, put, get, gets)
import Text.Read (readMaybe)
import Data.Char (isDigit, isSpace)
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
  if isPrefixOf ":addfave" trimmed
    then let arg = dropWhile isSpace (drop 8 trimmed)
         in if null arg
              then return "⭐ Usage: :addfave <expression_or_prompt>"
              else return $ "⭐ Added '" ++ arg ++ "' to favorites"
  else if isPrefixOf ":delfave" trimmed
    then let arg = dropWhile isSpace (drop 8 trimmed)
         in if null arg
              then return "🗑️ Usage: :delfave <expression_or_prompt>"
              else return $ "🗑️ Removed '" ++ arg ++ "' from favorites"
  else do 
    let subExprs = filter (not . null) $ splitOn "," $ stripWhitespace line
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
    expr         -> evalCatchallCmd expr

handleColonPrompt :: String -> Eval String
handleColonPrompt cmd = do
  case words cmd of
    (":addfave" : rest) -> if null rest
                             then return "⭐ Usage: :addfave <expression_or_prompt>"
                             else return $ "⭐ Added '" ++ unwords rest ++ "' to favorites"
    (":delfave" : rest) -> if null rest
                             then return "🗑️ Usage: :delfave <expression_or_prompt>"
                             else return $ "🗑️ Removed '" ++ unwords rest ++ "' from favorites"
    [":favorites"]     -> return "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
    [":favs"]          -> return "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
    [":faves"]         -> return "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
    [":shepard", "tone"] -> return "🌀 Psychoacoustic Shepard-Risset infinitely rising pitch glissando playing"
    _ -> case lookupPromptMsg cmd of
      Just msg -> return msg
      Nothing  ->
        -- Check for prompt with 1 to 3 digit seed (1-100)
        let (base, digits) = span (not . isDigit) cmd
        in if not (null digits) && ((length digits <= 2 && digits /= "0" && digits /= "00") || digits == "100")
             then case lookupPromptMsg base of
                    Just msg -> return $ msg ++ " (variation seed " ++ digits ++ ")"
                    Nothing  -> evalCatchallCmd cmd
             else evalCatchallCmd cmd

lookupPromptMsg :: String -> Maybe String
lookupPromptMsg p = case p of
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
  ":list"             -> Just "📋 Special Audio Prompts Directory opened in foreground window"
  ":prompts"          -> Just "📋 Special Audio Prompts Directory opened in foreground window"
  ":mellotron"        -> Just "🎻 Mellotron M400 vintage magnetic tape strings playing"
  ":heroes"           -> Just "🎸 Robert Fripp 'Heroes' infinite feedback singing guitar playing"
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
  ":addfave"          -> Just "⭐ Usage: :addfave <expression_or_prompt>"
  ":delfave"          -> Just "🗑️ Usage: :delfave <expression_or_prompt>"
  ":favorites"        -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  ":favs"             -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  ":faves"            -> Just "⭐ Favorites: (View and manage in the A/V Studio or Special Prompts Directory)"
  _                   -> Nothing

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


