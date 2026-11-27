{-# LANGUAGE LambdaCase #-}

module LutuStateCore ( Eval, EvalState(..), EvalFrame(..), ExprState(..), FileStatus(..)
                      , runEval, initialEvalState, initialEvalStateWeb
                      , initialEvalFrame, initialExprState, dfltVarName, badIndex
                      , get, gets, modify, liftIO
                      , getEnv, modifyEnv, getFrameStack, updateFrameStack
                      , getCurrentFrame, updateCurrentFrame, withCurrentFrame
                      , getTokenIndex, getTokens, getTokensAdj, getNextExpectedVar, updateNextExpectedVar
                      , getBindings, updateBindings, fmtPath
                      , getConsumedTokenIndices, addConsumedTokenIndex
                      , getPendingBaseRecurrence, setPendingBaseRecurrence
                      , getPendingHORecurrence, setPendingHORecurrence
                      , getEvalUBPowerOf10, setEvalUBPowerOf10, setEvalMinPowerOf10
                      , getIdentifier, loadDefaultIdentifierCore, loadIdentifierCore, setDefaultIdentifierCore, setInternalIdentifierCore
                      , getNonSimpleValue, getNthNonSimpleValueCore
                      , getDisplayConfig, setDisplayConfig, setCommaMode, setHODisplayMode, getMaxRangeTermsDisplayed, setMaxRangeTermsDisplayed
                      , getRawListMode, setRawListMode
                      , getCachedCompare, saveCachedCompare, isCompareInStack, pushCompareStack, popCompareStack
                      , throwLutuError, failEval, liftResult
                      ) where

import LutuDefines ( BindingEntry(..), CommaMode(..), DebugSink(..), DisplayConfig(..), HODisplayMode(..), NumericCombineMode(..), TokenShape(..), RawPowerTerm, Result, Value(..)
                   , defaultDisplayConfig
                   , defaultHOLevelVarName, numericBaseVarName, polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName
                   , defaultNumericBase, hoAdd, hoMult, hoExp, minEvalPower )

import Control.Monad.State (evalStateT, StateT, liftIO, get, gets, modify)
import qualified Control.Monad.Except as E
import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as M
import qualified Data.Set as S

import System.Directory (canonicalizePath)
import System.FilePath (normalise)

-----------------------------
-- Definitions and Defaults
-----------------------------
data EvalState = EvalState
  { debugDir           :: FilePath
  , debugEnabled       :: Bool
  , debugFileDflt      :: FilePath
  , debugStatements    :: [String]
  , debugSink          :: DebugSink
  , webMode            :: Bool
  , cacheFileDflt      :: FilePath
  , exprCache          :: M.Map String String
  , exprHistory        :: [(String, String)]
  , powerUBForEval     :: Int
  , powerUBForEvalSave :: Int
  , lastExpr           :: String
  , maxRangeTermsDisplayed :: Int
  , resultCache        :: M.Map String String
  , tokenDispEnabled   :: Bool
  , rawListMode        :: Bool
  , displayConfig      :: DisplayConfig
  , compareCache       :: M.Map (Value, Value) Ordering
  , compareStack       :: S.Set (Value, Value)
  , exprState          :: ExprState
  } deriving (Eq, Show)

initialEvalState :: EvalState
initialEvalState = EvalState
  { debugDir           = "./debug"
  , debugEnabled       = False
  , debugFileDflt      = "debug.out"
  , debugStatements    = []
  , debugSink          = DebugStdout
  , webMode            = False
  , cacheFileDflt      = "lutu.cache"
  , exprCache          = M.empty
  , exprHistory        = []
  , powerUBForEval     = minEvalPower
  , powerUBForEvalSave = minEvalPower
  , lastExpr           = ""
  , maxRangeTermsDisplayed = 10
  , resultCache        = M.empty
  , tokenDispEnabled   = False
  , rawListMode        = False
  , displayConfig      = defaultDisplayConfig
  , compareCache       = M.empty
  , compareStack       = S.empty
  , exprState          = initialExprState
  }

getDisplayConfig :: Eval DisplayConfig
getDisplayConfig = gets displayConfig

setDisplayConfig :: DisplayConfig -> Eval ()
setDisplayConfig cfg = modify $ \st -> st { displayConfig = cfg }

setCommaMode :: CommaMode -> Eval ()
setCommaMode cm = modify $ \st -> st { displayConfig = (displayConfig st) { commaMode = cm } }

setHODisplayMode :: HODisplayMode -> Eval ()
setHODisplayMode mode = modify $ \st -> st { displayConfig = (displayConfig st) { hoDisplayMode = mode } }

getRawListMode :: Eval Bool
getRawListMode = gets rawListMode

setRawListMode :: Bool -> Eval ()
setRawListMode flag = modify $ \st -> st { rawListMode = flag }

getMaxRangeTermsDisplayed :: Eval Int
getMaxRangeTermsDisplayed = gets maxRangeTermsDisplayed

setMaxRangeTermsDisplayed :: Int -> Eval ()
setMaxRangeTermsDisplayed n = modify $ \st ->
  st { maxRangeTermsDisplayed = n
     , displayConfig = (displayConfig st) { cfgMaxRangeTermsDisplayed = n }
     }

getCachedCompare :: Value -> Value -> Eval (Maybe Ordering)
getCachedCompare v1 v2 = do
  cache <- gets compareCache
  case M.lookup (v1, v2) cache of
    Just res -> pure (Just res)
    Nothing  -> case M.lookup (v2, v1) cache of
      Just EQ -> pure (Just EQ)
      Just LT -> pure (Just GT)
      Just GT -> pure (Just LT)
      Nothing -> pure Nothing

saveCachedCompare :: Value -> Value -> Ordering -> Eval ()
saveCachedCompare v1 v2 ord = modify $ \st -> st { compareCache = M.insert (v1, v2) ord (compareCache st) }

isCompareInStack :: Value -> Value -> Eval Bool
isCompareInStack v1 v2 = do
  stk <- gets compareStack
  pure (S.member (v1, v2) stk || S.member (v2, v1) stk)

pushCompareStack :: Value -> Value -> Eval ()
pushCompareStack v1 v2 = modify $ \st -> st { compareStack = S.insert (v1, v2) (compareStack st) }

popCompareStack :: Value -> Value -> Eval ()
popCompareStack v1 v2 = modify $ \st -> st { compareStack = S.delete (v1, v2) (S.delete (v2, v1) (compareStack st)) }

initialEvalStateWeb :: EvalState
initialEvalStateWeb = initialEvalState { webMode = True }

data ExprState = ExprState
  { bindings              :: M.Map Char [BindingEntry]
  , frameStack            :: [EvalFrame]
  , nextExpectedVar       :: [(Char, Int)]
  , tokens                :: [String]
  , tokensAdj             :: [String]
  , tokenShapes           :: [TokenShape]
  , tokenSpaces           :: [Bool]
  , tokenIndex            :: Int
  , consumedTokenIndices  :: [Int]
  , pendingBaseRecurrence :: Maybe (String, [Value], Int)
  , pendingHORecurrence   :: Maybe (String, [Value])
  } deriving (Eq, Show)

initialExprState :: ExprState
initialExprState = ExprState
  { bindings              = defaultBindingMap
  , frameStack            = [initialEvalFrame]
  , nextExpectedVar       = [(dfltVarName, 1)]
  , tokens                = []
  , tokensAdj             = []
  , tokenShapes           = []
  , tokenSpaces           = []
  , tokenIndex            = badIndex + 1
  , consumedTokenIndices  = []
  , pendingBaseRecurrence = Nothing
  , pendingHORecurrence   = Nothing
  }

data EvalFrame = EvalFrame
  { numericBase          :: Value
  , pendingExpr          :: Maybe Value
  , coeffPowerDgtPairs   :: [RawPowerTerm]
  , nonSimpleValues      :: [Value]
  , workingSeq           :: [Value]
  , workingSeqCount      :: Int
  , combineDigits        :: [Integer]
  , numericCombineMode   :: NumericCombineMode
  , explicitlyCombined   :: Bool
  , polyTermsHO          :: Value
  , polySlotHO           :: Value
  , polyCoeffHO          :: Value
  , addlPosArgs          :: Int
  , combineOnlyToPairs   :: Bool
  , startingTokenIndex   :: Int
  , hasPolyConstructor   :: Bool
  , mapLambdaBody        :: Maybe ([String], [Bool])
  , lambdaElementArgs    :: [Value]
  , lambdaSortElementBArgs :: Maybe [Value]
  } deriving (Eq, Show)

initialEvalFrame :: EvalFrame
initialEvalFrame = EvalFrame
  { numericBase          = defaultNumericBase
  , pendingExpr          = Nothing
  , coeffPowerDgtPairs   = []
  , nonSimpleValues      = []
  , workingSeq           = []
  , workingSeqCount      = 0
  , combineDigits        = []
  , numericCombineMode   = Combine
  , explicitlyCombined   = False
  , polyTermsHO          = VInt 2
  , polySlotHO           = VInt 3
  , polyCoeffHO          = VInt 2
  , addlPosArgs          = 0
  , combineOnlyToPairs   = False
  , startingTokenIndex   = 0
  , hasPolyConstructor   = False
  , mapLambdaBody        = Nothing
  , lambdaElementArgs    = []
  , lambdaSortElementBArgs = Nothing
  }

defaultBindingMap :: M.Map Char [BindingEntry]
defaultBindingMap = M.fromList
  [ (numericBaseVarName,    makeDefaultBinding defaultNumericBase)
  , (defaultHOLevelVarName, makeDefaultBinding hoExp)
  , (polyTermsHOVarName,    makeDefaultBinding hoAdd)
  , (polySlotHOVarName,     makeDefaultBinding hoExp)
  , (polyCoeffHOVarName,    makeDefaultBinding hoMult)
  ]
  where makeDefaultBinding v = [ BindingEntry v 0 0 ]

dfltVarName :: Char
dfltVarName = 'a'

badIndex :: Int
badIndex = -1

---------------------------------------------------------
-- Accessors & Helpers for ExprState
---------------------------------------------------------
getTokenIndex :: EvalState -> Int
getTokenIndex = tokenIndex . exprState

getTokens :: EvalState -> [String]
getTokens = tokens . exprState

getTokensAdj :: EvalState -> [String]
getTokensAdj = tokensAdj . exprState

getNextExpectedVar :: EvalState -> [(Char, Int)]
getNextExpectedVar = nextExpectedVar . exprState

updateNextExpectedVar :: EvalState -> [(Char, Int)] -> EvalState
updateNextExpectedVar st n =
  let e = exprState st
  in st { exprState = e { nextExpectedVar = n } }

getBindings :: ExprState -> M.Map Char [BindingEntry]
getBindings = bindings

updateBindings :: EvalState -> M.Map Char [BindingEntry] -> EvalState
updateBindings st b =
  let e = exprState st
  in st { exprState = e { bindings = b } }

getConsumedTokenIndices :: Eval [Int]
getConsumedTokenIndices = gets (consumedTokenIndices . exprState)

addConsumedTokenIndex :: Int -> Eval ()
addConsumedTokenIndex idx = modify $ \st ->
  let e = exprState st
  in st { exprState = e { consumedTokenIndices = idx : consumedTokenIndices e } }

getPendingBaseRecurrence :: Eval (Maybe (String, [Value], Int))
getPendingBaseRecurrence = gets (pendingBaseRecurrence . exprState)

setPendingBaseRecurrence :: Maybe (String, [Value], Int) -> Eval ()
setPendingBaseRecurrence rec = modify $ \st ->
  let e = exprState st
  in st { exprState = e { pendingBaseRecurrence = rec } }

getPendingHORecurrence :: Eval (Maybe (String, [Value]))
getPendingHORecurrence = gets (pendingHORecurrence . exprState)

setPendingHORecurrence :: Maybe (String, [Value]) -> Eval ()
setPendingHORecurrence rec = modify $ \st ->
  let e = exprState st
  in st { exprState = e { pendingHORecurrence = rec } }

fmtPath :: FilePath -> IO FilePath
fmtPath p = canonicalizePath $ normalise p

type Eval = E.ExceptT String (StateT EvalState IO)

runEval :: Eval a -> IO (Either String a)
runEval ev = evalStateT (E.runExceptT ev) initialEvalState

data FileStatus = Found | NotFound | Corrupted
  deriving (Eq, Show)

---------------------------------------------------------
-- Basic Getters & Modifiers
---------------------------------------------------------
getFrameStack :: EvalState -> [EvalFrame]
getFrameStack = frameStack . exprState

updateFrameStack :: EvalState -> [EvalFrame] -> EvalState
updateFrameStack st newStack =
  let currentExprState = exprState st
      newExprState     = currentExprState { frameStack = newStack }
  in st { exprState = newExprState }

getEnv :: (EvalFrame -> a) -> Eval a
getEnv f = do
  fr <- getCurrentFrame
  pure (f fr)

getCurrentFrame :: Eval EvalFrame
getCurrentFrame = do
  st <- get
  case getFrameStack st of
    (fr:_) -> pure fr
    []     -> E.throwError "Logic error: Empty frame stack in getCurrentFrame"

updateCurrentFrame :: (EvalFrame -> Eval (a, EvalFrame)) -> Eval a
updateCurrentFrame f = do
  st <- get
  case getFrameStack st of
    (fr:frs) -> do
      (res, fr') <- f fr
      modify $ \s -> updateFrameStack s (fr' : frs)
      pure res
    [] -> E.throwError "Logic error: Empty frame stack in updateCurrentFrame"

withCurrentFrame :: (EvalFrame -> Eval a) -> Eval a
withCurrentFrame f = do
  fr <- getCurrentFrame
  f fr

modifyEnv :: (EvalFrame -> EvalFrame) -> Eval ()
modifyEnv f = modify $ \st ->
  case getFrameStack st of
    (fr:frs) -> updateFrameStack st (f fr : frs)
    []       -> st

getEvalUBPowerOf10 :: Eval Int
getEvalUBPowerOf10 = gets powerUBForEval

setEvalUBPowerOf10 :: Int -> Eval ()
setEvalUBPowerOf10 ub = modify $ \s -> s { powerUBForEval = ub, powerUBForEvalSave = ub }

setEvalMinPowerOf10 :: Eval ()
setEvalMinPowerOf10 = modify $ \s -> s { powerUBForEval = minEvalPower, powerUBForEvalSave = minEvalPower }

---------------------------------------------------------
-- Error & Result Helpers
---------------------------------------------------------
throwLutuError :: String -> Eval a
throwLutuError = E.throwError

failEval :: String -> Eval a
failEval = E.throwError

liftResult :: Result a -> Eval a
liftResult = \case
  Right res -> pure res
  Left err  -> E.throwError err

---------------------------------------------------------
-- Variable & Identifier Loaders
---------------------------------------------------------
getIdentifier :: Char -> Int -> Eval Value
getIdentifier varName usg = loadIdentifierCore varName usg

loadDefaultIdentifierCore :: Eval Value
loadDefaultIdentifierCore = loadIdentifierCore dfltVarName 1

loadIdentifierCore :: Char -> Int -> Eval Value
loadIdentifierCore varName usg = do
  st <- get
  let bMap = bindings (exprState st)
  case M.lookup varName bMap of
    Just (top:rest) -> do
      let top'        = top { beUsed = beUsed top + usg }
          newBMap     = M.insert varName (top':rest) bMap
          currentExprState = exprState st
      modify $ \s -> s { exprState = currentExprState { bindings = newBMap } }
      pure $ beValue top
    _ -> E.throwError $ "Undefined variable identifier: '" ++ [varName] ++ "'"

setDefaultIdentifierCore :: Value -> Eval ()
setDefaultIdentifierCore val = setInternalIdentifierCore dfltVarName 0 val

setInternalIdentifierCore :: Char -> Int -> Value -> Eval ()
setInternalIdentifierCore varName idx val = modify $ \st ->
  let bMap = bindings (exprState st)
      entries = fromMaybe [] (M.lookup varName bMap)
      updatedEntries = updateEntry idx val entries
      newBMap = M.insert varName updatedEntries bMap
      currentExprState = exprState st
  in st { exprState = currentExprState { bindings = newBMap } }
  where
    updateEntry 0 v []     = [BindingEntry v 0 0]
    updateEntry 0 v (_:es) = BindingEntry v 0 0 : es
    updateEntry i v (e:es) = e : updateEntry (i - 1) v es
    updateEntry _ v []     = [BindingEntry v 0 0]

getNonSimpleValue :: Eval Value
getNonSimpleValue = getNthNonSimpleValueCore 1

getNthNonSimpleValueCore :: Int -> Eval Value
getNthNonSimpleValueCore n = do
  fr <- getCurrentFrame
  let ns = nonSimpleValues fr
      len = length ns
  if n > 0 && n <= len
    then pure (ns !! (len - n))
    else E.throwError $ "Non-simple value index " ++ show n ++ " out of bounds (history length: " ++ show len ++ ")"
