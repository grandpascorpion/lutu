module LutuStateCache ( debugInit, debug, debugState, disableDebug
                         , enableDebugToFile, enableDebugToExprFile, enableDebugStdout
                         , setDebugDir, getDebugDir, getDebugFileName, setDebugFileName
                         , getExprHistory, getExprCache, getResultCache, getFromExprCache
                         , getLastCommand, purgeCaches, saveOffExprAndResult, saveLastExpr
                         , readCacheFromFile, saveCacheToFile, getCacheFileName, setCacheFileName
                         , disableTokenDisplay, enableTokenDisplay
                         ) where

import LutuDefines ( DebugSink(..), Value )
import LutuStateCore ( Eval, EvalState(..), FileStatus(..), get, gets, modify, liftIO, fmtPath, throwLutuError )

import Control.Monad (when, forM_)
import Data.List (isInfixOf, unfoldr)
import Data.Char (toUpper, isUpper)
import qualified Data.Map.Strict as M
import Numeric (showHex)
import Text.Read (readMaybe)
import System.Directory (doesFileExist, createDirectoryIfMissing, renameFile)
import System.FilePath ((</>), takeExtension, dropExtension)
import System.IO.Error (tryIOError)

---------------------------------------------------------
-- Debugging Functions
---------------------------------------------------------
debugInit :: Eval String
debugInit = do
  modify $ \stMaster -> stMaster { debugStatements = [] }
  stMaster <- get
  case debugSink stMaster of
    DebugExprFile -> do
      let expr     = lastExpr stMaster
          fileName = expr ++ "." ++ trim (createHash expr) ++ "debug.out"
          path     = debugDir stMaster </> fileName
      filePath <- liftIO $ fmtPath path
      liftIO $ rotateBackups filePath
      modify $ \stMaster' -> stMaster' { debugFileDflt = fileName }
      pure $ "Directing debugging to eponymous file: " ++ show filePath ++ " ...\n\n"
    _ -> pure ""
  where
    trim :: String -> String
    trim (b:cs) = if b == '0' then trim cs else (b:cs) ++ "."
    trim _      = ""
    createHash :: String -> String
    createHash expr = concatMap (\chunk -> showHex (binToInt chunk) "") (chunksOf 4 bitBools)
      where
        bitBools = map isUpper expr
        binToInt :: [Bool] -> Int
        binToInt chk = foldl (\acc x -> acc * 2 + (if x then 1 else 0)) 0 chk
        chunksOf :: Int -> [a] -> [[a]]
        chunksOf n = takeWhile (not . null) . unfoldr (Just . splitAt n)
    withVersion :: FilePath -> Int -> FilePath
    withVersion path n = let base = dropExtension path
                             ext  = takeExtension path
                         in base ++ "." ++ show n ++ ext
    rotateBackups canon = do
      forM_ [maxBackups - 1, maxBackups - 2 .. 1] $ \i -> do
        let src = withVersion canon i
            dst = withVersion canon (i + 1)
        exists <- doesFileExist src
        when exists $ renameFile src dst
        existsMain <- doesFileExist canon
        when existsMain $ renameFile canon (withVersion canon 1)
    maxBackups = 8

debug :: String -> Eval ()
debug msg = debugState msg

debugState :: String -> Eval ()
debugState msg = do
  st <- get
  when (debugEnabled st) $ do
    let stmt = msg
    modify $ \s -> s { debugStatements = debugStatements s ++ [stmt] }
    case debugSink st of
      DebugStdout -> liftIO $ putStrLn msg
      DebugFile -> do
        let dir  = debugDir st
            fp   = debugFileDflt st
            path = dir </> fp
        liftIO $ createDirectoryIfMissing True dir
        liftIO $ appendFile path (msg ++ "\n")
      DebugExprFile -> do
        let dir  = debugDir st
            fp   = debugFileDflt st
            path = dir </> fp
        liftIO $ createDirectoryIfMissing True dir
        liftIO $ appendFile path (msg ++ "\n")

disableDebug :: Eval ()
disableDebug = modify $ \s -> s { debugEnabled = False }

enableDebugStdout :: Eval ()
enableDebugStdout = modify $ \s -> s { debugEnabled = True, debugSink = DebugStdout }

enableDebugToFile :: FilePath -> Eval ()
enableDebugToFile fp = modify $ \s -> s { debugEnabled = True, debugSink = DebugFile, debugFileDflt = fp }

enableDebugToExprFile :: Eval ()
enableDebugToExprFile = modify $ \s -> s { debugEnabled = True, debugSink = DebugExprFile }

setDebugDir :: FilePath -> Eval ()
setDebugDir dir = modify $ \s -> s { debugDir = dir }

getDebugDir :: Eval FilePath
getDebugDir = gets debugDir

getDebugFileName :: Eval FilePath
getDebugFileName = gets debugFileDflt

setDebugFileName :: FilePath -> Eval ()
setDebugFileName fp = modify $ \s -> s { debugFileDflt = fp }

---------------------------------------------------------
-- Caching & History Functions
---------------------------------------------------------
getExprHistory :: EvalState -> [(String, String)]
getExprHistory st = reverse $ exprHistory st

getExprCache, getResultCache :: EvalState -> [(String, String)]
getExprCache st = M.toList $ exprCache st
getResultCache st = M.toList $ resultCache st

getFromExprCache :: String -> EvalState -> Maybe String
getFromExprCache expr st = M.lookup expr (exprCache st)

getLastCommand :: Eval (Maybe String)
getLastCommand = do
  st <- get
  case exprHistory st of
    []        -> pure Nothing
    (item:_)  -> pure $ Just $ fst item

saveLastExpr :: String -> Eval ()
saveLastExpr expr = modify $ \s -> s { lastExpr = expr }

saveOffExprAndResult :: String -> String -> Eval String
saveOffExprAndResult expr result = do
  stMaster <- get
  let rc = resultCache stMaster
      ec = exprCache stMaster
  case (M.lookup result rc, isError result) of
    (_, True)    -> defaultBehavior rc ec
    (Nothing, _) -> defaultBehavior rc ec
    (Just oldExpr, _) -> if isBetter expr oldExpr
                         then do
                           let msg             = "\nNote: For this result: " ++ result ++ ", the new expr: " ++ expr ++ " replaces the inferior old expr: " ++ oldExpr ++ " in the result cache."
                               replacementNote = result ++ " (but this result is better expressed as " ++ expr ++ ")"
                               newExprCache    = M.insert expr result $ M.insert oldExpr replacementNote ec
                               newResultCache  = M.insert result expr rc
                           modify $ \st -> st { exprHistory = (expr, result) : exprHistory st
                                              , exprCache   = newExprCache
                                              , resultCache = newResultCache
                                              }
                           pure msg
                         else do
                           let msg           = "Note: For this result: " ++ result ++ ", the new expr: " ++ expr ++ " is worse than the existing expr: " ++ oldExpr ++ ". Result cache not updated."
                               rejectionNote = result ++ " (but this result is better expressed as " ++ oldExpr ++ ")"
                               newExprCache  = M.insert expr rejectionNote ec
                           modify $ \st -> st { exprHistory = (expr, result) : exprHistory st
                                              , exprCache   = newExprCache
                                              }
                           pure msg
  where
    isBetter new old = length new < length old || (length new == length old && new <= old)
    isError r        = isInfixOf "ERROR" $ map toUpper r
    defaultBehavior rc ec = do
      when (null result) (throwLutuError $ "Blank result returned from expression: " ++ expr)
      modify $ \st -> st { exprHistory = (expr, result) : exprHistory st
                         , exprCache   = M.insert expr result ec
                         , resultCache = M.insert result expr rc
                         }
      pure result

purgeCaches :: Eval ()
purgeCaches = modify $ \s -> s
  { exprCache   = M.empty
  , resultCache = M.empty
  , exprHistory = []
  }

getCacheFileName :: Eval FilePath
getCacheFileName = gets cacheFileDflt

setCacheFileName :: FilePath -> Eval ()
setCacheFileName fp = modify $ \s -> s { cacheFileDflt = fp }

serializeCache :: M.Map String String -> String
serializeCache = show

deserializeCache :: String -> Maybe (M.Map String String)
deserializeCache s = readMaybe s

saveCacheToFile :: FilePath -> Eval (Maybe String)
saveCacheToFile path = do
  stMaster <- get
  let cacheData = serializeCache $ resultCache stMaster
  liftIO $ do
    res <- tryIOError (writeFile path cacheData)
    case res of
      Left err -> pure $ Just $ show err
      Right () -> pure Nothing

readCacheFromFile :: FilePath -> Eval FileStatus
readCacheFromFile fp = do
  exists <- liftIO $ doesFileExist fp
  if not exists
    then pure NotFound
    else do
      contents <- liftIO $ readFile fp
      case deserializeCache contents of
        Nothing -> pure Corrupted
        Just resultCacheIn -> do
          let exprCacheIn = invertMap resultCacheIn
          modify $ \st -> st { exprCache   = exprCacheIn
                             , resultCache = resultCacheIn
                             }
          pure Found

invertMap :: (Ord v) => M.Map k v -> M.Map v k
invertMap = M.fromList . map (\(k, v) -> (v, k)) . M.toList

---------------------------------------------------------
-- Display Options
---------------------------------------------------------
disableTokenDisplay :: Eval ()
disableTokenDisplay = modify $ \s -> s { tokenDispEnabled = False }

enableTokenDisplay :: Eval ()
enableTokenDisplay = modify $ \s -> s { tokenDispEnabled = True }
