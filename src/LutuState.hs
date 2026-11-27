module LutuState ( module LutuStateCore
                 , module LutuStateCache
                 , applyHO, checkToStripHOFromPendingValues
                 , popFrameDirect
                 , concludeSubexpression, concludeSeparatorSubexpression, evalPendingExpr, evalMultiFrame
                 , consecTruncations, consecConsonants, hasSpaceBeforeToken
                 , didLastMorphemeEndInVowel, getActualLastMorpheme, getCurrMorpheme, inWebMode, setAdjCurrMorpheme, postMorphemeFunctionProcessing
                 , finalizeAllFrames, checkToFinalizeAllButLastFrame, flattenNestedFramesToBase, finalSimplifyAndVerify, verifyValidity, higherSimplify
                 , setNumericBaseToDefault, getCoreUsage
                 , incrementTokenIndex, setTokenShape, atFinalToken
                 , initiateSubExpr
                 , isEvenNumberOfDigits
                 , evalApplyHO, evalSpecificApplyHO, evalApplyHOImpl
                 , processPendingValue, processValue, processConnectiveDigit, processNewPower, processPowerExponent, processConnectivePower, processHyperOp, addRangeValue, addFixedLengthRangeValue
                 , evalMoreRepetition, evalSeparator, evalHyperSeparator, evalAlternatingHyperSeparator, evalByrdParamHyperSeparator, concludeHyperSeparatorSubexpression, concludeOrEvalParamHyperSeparator, evalAlternatingParamHyperSeparator, evalByrdParamSeparator, evalCircleSeparator, evalByrdParamCircleSeparator, concludeCircleSeparatorSubexpression, concludeOrEvalCircle, evalArrayParens, concludeAlternatingSubexpression, concludeAngleSeparatorSubexpression
                 , evalGeometricSeparator, evalByrdParamGeometricSeparator, concludeGeometricSeparatorSubexpression, concludeOrEvalGeometric, evalSegmentSeparator, concludeOrEvalHyperSep1, concludeOrEvalHyperSep2, evalChrisBirdParamOperator
                 , evalOrdinalOrFGH, evalOrdinalHO, isOrdinalTokenString
                 , takeFromSeqOrList, dropFromSeqOrList, unpackSeqRanges
                 , setDigitCombineMode, setNumericCombineMode, setExplicitlyCombined, resetWithNewTokens, resetWithNewTokensWithSpaces, saveOffValue
                 , loadDefaultIdentifier, loadIdentifier, setDefaultIdentifier, setInternalIdentifier, loadNonSimpleValue, loadNthNonSimpleValue
                 , loadSortBValue, loadNthSortBValue
                 , loadHOReferent, loadNthHOReferent
                 , compareValues, isPositiveValue, computeSigma, sigmaEval, simplifyEval, ubs
                 ) where

import LutuStateCore
import LutuStateCache
import LutuSimplify (compareValues, isPositiveValue, computeSigma, sigmaEval, simplifyEval, ubs, addHOLevel)

import LutuDefines ( ArrayNotationType(..), BindingEntry(..), GeometricShape(..), NumericCombineMode(..), Result, Value(..), TokenShape(..), getTokenShape, getValueType, makeEllipsis, shapeSymbol, shapeLevelChar
                   , RangeKind(..), RangeDef(..)
                   , rangeDefaultStart, rangeTerminalEnd, rangeTermCount, rangeToValues, rangeTakeFirst, rangeTakeLast, rangeDropFirst, rangeDropLast
                   , divSeqToValues, primeSeqToValues, valueTakeFirst, valueTakeLast, valueDropFirst, valueDropLast
                   , Ordinal(..), showOrdinal, isOrdinal
                   , defaultHOLevelVarName, i0, i1, i2, i3, i4, i5, hoAdd, hoMult, hoExp, hoTet, hoPent, hoSub, hoDiv, isVowel, isTruncatedDigitMorpheme, isValueMorpheme, isZero, getIntegerValue
                   , numericBaseVarName, polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName, isAltCons, isCVC, varBorderCheck, defaultNumericBase, hyperOpPlaceHolder
                   , minEvalPower, varNextMap, varMinimumMap, isHyperExpr, isXExpr, isInteger, isEllipsis, isFactorial, isIncompleteRange, isDimSep, isBirdSep, ellipsis, getHyperBase, getHyperList, getHyperOp, showHO, legionLevelVowels)

import LutuRevEng (convertValueToLutuExprWithin)
import LutuSimplify (simplify, buildNumberFromDigits, greatestPowerLE, valueMod, valueLowerBoundCap)
import Control.Monad (when, void, foldM) 
import Control.Monad.State (MonadState)
import qualified Control.Monad.Except as E
import Data.List (intercalate)
import Data.Maybe (fromJust, fromMaybe)
import Data.Char (toUpper, isUpper, toLower)
import qualified Data.Map.Strict as M



updateTokenIndex :: EvalState -> Int -> EvalState
updateTokenIndex st newIndex = let currentExprState = exprState st
                                   newExprState     = currentExprState { tokenIndex = newIndex }
                               in st { exprState = newExprState }

updateTokensInner :: ExprState -> [String] -> [Bool] -> ExprState
updateTokensInner st newTokens spaces = st { tokens      = newTokens
                                           , tokenSpaces = spaces
                                           , tokensAdj   = [] } -- then build up the adj tokens one by one

updateAdjTokensInner :: ExprState -> String -> ExprState -- this is for appending
updateAdjTokensInner st adjToken = let tA = tokensAdj st
                                       newTokensAdj = tA ++ [adjToken] 
                                   in st { tokensAdj = newTokensAdj }

-- to do carve this out into a separate structure
resetWithNewTokens :: MonadState EvalState m => [String] -> m ()
resetWithNewTokens toks = resetWithNewTokensWithSpaces toks (replicate (length toks) False)

resetWithNewTokensWithSpaces :: MonadState EvalState m => [String] -> [Bool] -> m ()
resetWithNewTokensWithSpaces toks spaces = do
  let newExprState = updateTokensInner initialExprState toks spaces -- reset the state
  modify (\stMaster -> stMaster { exprState = newExprState })

setTokenShape :: String -> Eval () -- MonadState EvalState m => String -> m ()
setTokenShape t = do
  case getTokenShape t of
    Nothing -> throwLutuError $ "Token with invalid shape: " ++ t ++ ".  Must be of form C, CV, CVC, CVV, CVVV, CVVVV or CVCV."
    Just ts -> do
                 stMaster <- get
                 let eS  = exprState stMaster  
                     eS' = setTokenShapeInner eS ts
                 modify (\stMaster' -> stMaster' { exprState = eS' }) 

setTokenShapeInner :: ExprState -> TokenShape -> ExprState
setTokenShapeInner eS s = 
    let tS = tokenShapes eS
    in eS { tokenShapes = tS ++ [s] }

-----------------------------------------

---------------------------------------------------------
currentFrame :: EvalState -> EvalFrame
currentFrame st =
  case getFrameStack st of
    (fr:_) -> fr
    []     -> error "\nLogic Error: Empty frame stack!"

withNewFrame :: Eval a -> Eval a
withNewFrame action = do
                        debugState "With New Frame"
                        pushFrame
                        action `onEvalExit` popFrame

onEvalExit :: Eval a -> Eval () -> Eval a
onEvalExit action cleanup = do
  debugState "On Eval Exit"
  r <- action `E.catchError` \e -> do
                                   cleanup
                                   throwLutuError e
  pure r

pushFrame :: Eval ()
pushFrame = do
  stMaster <- get
  debugState "Before Push Frame"
  let parent   = currentFrame stMaster
      fS       = getFrameStack stMaster
      tI       = getTokenIndex stMaster
      newFrame = initialEvalFrame { numericCombineMode = if numericCombineMode parent == DoNotCombine then DoNotCombine else Combine 
                                                         -- numericCombineMode parent -- carried forward or reduced to DoNotCombine/Combine based on parent. Don't carry forward processPowerExponent
                                  , combineOnlyToPairs  = combineOnlyToPairs parent
                                  , nonSimpleValues     = nonSimpleValues parent
                                  , lambdaElementArgs   = lambdaElementArgs parent
                                  , lambdaSortElementBArgs = lambdaSortElementBArgs parent
                                  ,  startingTokenIndex  = tI
                                  }
  debugState "After Push Frame"
  modify (\stMaster' -> updateFrameStack stMaster' (newFrame : fS)) 

popFrame :: Eval ()
popFrame = do
  stMaster <- get
  debugState "Before Pop Frame"
  cM <- getCurrMorpheme
  let fs  = getFrameStack stMaster
      lfs = length fs
  case () of
    _ | lfs > 1 || (lfs == 1 && cM == "hO") -> do
                                                 debugState "Pop Frame" 
                                                 aFT <- atFinalToken
                                                 result <- processPendingValueAndApplyHO aFT
                                                 let nfs = if lfs == 1
                                                           then [initialEvalFrame]
                                                           else (tail fs)
                                                 modify (\stMaster' -> updateFrameStack stMaster' nfs)
                                                 case result of  
                                                   Right r -> saveOffValue r
                                                   Left e  -> throwLutuError e
      | lfs == 1                            -> throwLutuError "popFrame called with no enclosing frame" 
      | otherwise                           -> error "Logic error: Impossible: empty frame stack found"
  debugState "After Pop Frame"

popFrameDirect :: Eval ()
popFrameDirect = do
  stMaster <- get
  let fs = getFrameStack stMaster
  if length fs > 1
    then modify (\st -> updateFrameStack st (tail fs))
    else pure ()

checkToFinalizeAllButLastFrame :: Eval ()
checkToFinalizeAllButLastFrame
  = do
      stMaster <- get
      let lfs = length (getFrameStack stMaster)
      cmtd         <- currMorphTruncDigit
      noPending    <- nonePending
      isLast       <- atFinalToken

      debugState $ "checkToFinalizeAllButLastFrame with lfs = " ++ show lfs ++ ", isLast = " ++ show isLast ++ ", noPending? " ++ show noPending 
                    ++ ", isTruncDigit? " ++ show cmtd

      if lfs > 1 && isLast && noPending && cmtd
        then do
               debugState $ "checkToFinalizeAllButLastFrame (full collapse) with lfs = " ++ show lfs
               flattenNestedFramesToBase
        else pure ()

flattenNestedFramesToBase :: Eval ()
flattenNestedFramesToBase = do
  stMaster <- get
  let fs = getFrameStack stMaster
  if length fs <= 1
    then pure ()
    else do
      processPendingValue True
      stMaster' <- get
      let fs' = getFrameStack stMaster'
          allTerms = concatMap workingSeq (reverse fs')
          baseFrame = last fs'
          newBase = baseFrame { workingSeq = allTerms
                              , workingSeqCount = length allTerms
                              , combineDigits = []
                              , coeffPowerDgtPairs = []
                              , numericCombineMode = Combine
                              }
      modify (\s -> updateFrameStack s [newBase])

atFinalToken :: Eval Bool
atFinalToken = do
  stMaster <- get
  let ts = getTokens stMaster
      tI = getTokenIndex stMaster
  pure (tI == (length ts) - 1)

nonePending :: Eval Bool
nonePending = do
  st <- getEnv id
  let cd = combineDigits st
      cp = coeffPowerDgtPairs st
  pure $ length cd + length cp == 0
 
finalizeAllFrames :: Eval (Result Value)
finalizeAllFrames = do
  stMaster <- get
  debugState "Before Finalize All Frames"
  case getFrameStack stMaster of
    [_] -> do
      processPendingValueAndApplyHO True
    _ -> do
      popFrame
      finalizeAllFrames

initiateSubExpr :: [Value] -> Eval ()
initiateSubExpr _ = do
                      debugState "Before initiating new subexpression"
                      withNewFrame (pure ())
                      debugState "Before initiating new subexpression" 

concludeSubexpression :: [Value] -> Eval ()
concludeSubexpression _ = popFrame

evalMultiFrame :: Eval ()
evalMultiFrame = do
                   stMaster <- get 
                   let depth  = length $ getFrameStack stMaster
                   when (depth < 2) (throwLutuError "evalMultiFrame was called when there were not multiple frames")
                   result <- finalizeAllFrames
                   handleResult result

evalPendingExpr :: Eval ()
evalPendingExpr = do
                    result <- processPendingValueAndApplyHO False
                    handleResult result

handleResult :: Result Value -> Eval ()
handleResult result = do
                        case result of
                          Right r -> do
                                       modifyEnv $ \fr -> fr { workingSeq      = [] -- ZZZ does anything else need to be reset?
                                                             , workingSeqCount = 0 }
                                       saveOffValue r
                          Left e  -> throwLutuError e

--------------------------------------------------------------------------------
-- to / jo : Morphemes
--------------------------------------------------------------------------------
addRangeValue :: Bool -> [Value] -> Eval ()
addRangeValue apFlag args = 
  do 
    let rKind = if apFlag then ArithmeticRange else GeometricRange
    rngVal <- case args of
                [e]       -> pure $ VRng (RangeDef Nothing  e (if apFlag then i1 else i2) Nothing rKind Nothing)
                [b, e]    -> pure $ VRng (RangeDef (Just b) e (if apFlag then i1 else i2) Nothing rKind Nothing)
                [b, e, i] -> pure $ VRng (RangeDef (Just b) e i                           Nothing rKind Nothing)
                _         -> throwLutuError $ "Eval range expects 1-3 parameters but there were " ++ show (length args)

    let nF = isNarrowRange rngVal

    case rngVal of
      VRng rd | rngStep rd == i1, length args == 3 ->
                  throwLutuError $ getValueType rngVal ++ ": For range: " ++ show (rngStart rd) ++ " to " ++ show (rngEnd rd) ++ ", the step was set to default 1. Omit it"
              | isZero (rngStep rd) -> absurdRngMsg rd
              | rngStep rd == i1, not apFlag -> absurdRngMsg rd
              | equalCheck (rngStart rd) (rngEnd rd) -> absurdRngMsg rd
              | isInt (rngStart rd), isInteger (rngEnd rd), isHyperExpr (rngStep rd) -> absurdRngMsg rd
              | nF -> absurdRngMsg rd
              | not apFlag, isInt (rngStart rd), isInteger (rngEnd rd), isInteger (rngStep rd),
                let bV = getIntegerValue (fromJust (rngStart rd))
                    eV = getIntegerValue (rngEnd rd)
                    iV = getIntegerValue (rngStep rd),
                bV > eV, not (isValidProd bV eV iV) ->
                  throwLutuError $ "Descending geometric progression must be integral until final term and that term must be " ++
                                    ">= end and < increment * end.  begin = " ++ show (rngStart rd) ++ ", end = " ++ show (rngEnd rd) ++ ", incr = " ++ show (rngStep rd)
              where absurdRngMsg rd' = throwLutuError $ "Absurd " ++ getValueType rngVal ++ " requested from " ++ show (rngStart rd') ++ " to " ++ show (rngEnd rd') ++ ". The increment is: " ++ show (rngStep rd')
      _                                                       -> pure ()

    saveOffValue rngVal

  where isValidProd bI eI iI = impl bI 
                               where impl w = if w >= eI && w < iI * eI then True
                                              else if w < eI || mod w iI > 0
                                                   then False
                                                   else impl $ div w iI
--------------------------------------------------------------------------------
-- te / je : Morphemes
--------------------------------------------------------------------------------
addFixedLengthRangeValue :: Bool -> Bool -> [Value] -> Eval () 
addFixedLengthRangeValue apFlag incrFlag args =
  do
    upb    <- getEvalUBPowerOf10 
    let rKind = if apFlag then ArithmeticRange else GeometricRange
    rngVal <- case args of
                [start, numTerms, increment] -> do
                                                  when (isInteger numTerms && getIntegerValue numTerms < 2) $ 
                                                    throwLutuError $ "The number of terms in a fixed range must be >= 2.  numTerms = " ++ show numTerms
                                                  when (incInt && apFlag && incVal < 1) $ 
                                                    throwLutuError $ "In a fixed arithmetic range, the increment must be at least 1.  increment = " ++ show increment
                                                  when (incInt && (not apFlag) && incVal < 2) $ 
                                                    throwLutuError $ "In a fixed geometric range, the increment must be at least 2.  increment = " ++ show increment
                                                  simplifiedTerms <- mapM liftResult terms
                                                  pure $ VRng (RangeDef (Just start) (last simplifiedTerms) increment (Just numTerms) rKind (Just (ellipsis, simplifiedTerms, False)))
                                                where incInt  = isInteger increment
                                                      incVal  = getIntegerValue increment
                                                      terms   = getTerms upb start increment numTerms
                _                            -> throwLutuError $ "Eval fixed length range expects exactly 3 parameters but there were " ++ show (length args)

    saveOffValue rngVal
  where     
    getTerms u s i n = Right s :
                       case () of 
                         _ | n == i2                            -> [endTerm]
                           | n == i3                            -> [secondTerm, endTerm]
                           | n == i4                            -> [secondTerm, thirdTerm, endTerm]
                           | n == i5                            -> [secondTerm, thirdTerm, fourthTerm, endTerm]
                           | isInteger n, getIntegerValue n < 2 -> error $ "Logic error: Invalid number of terms when adding fixed range: " ++ show n
                           | otherwise                          -> [secondTerm, thirdTerm, ellipTerm, endTerm] 
                       where endTerm      = getNthTerm n
                             secondTerm   = getNthTerm i2
                             thirdTerm    = getNthTerm i3
                             fourthTerm   = getNthTerm i4
                             ellipTerm    = makeEllipsis fourthTerm

                             getNthTerm :: Value -> Result Value
                             getNthTerm o = do 
                                              oM1  <- simplify u $ VHO [o, i1] hoSub 
                                              mag  <- simplify u $ VHO [i, oM1] hIn
                                              term <- simplify u (VHO [s, mag] h')
                                              -- ZZZ when (not $ isInteger o) (Left $ "ZZZ: " ++ show oM1 ++ ", mag = " ++ show mag ++ ", term = " ++ show term)
                                              pure term
                             (h', hIn)    = case (apFlag, incrFlag) of
                                              (True, True)  -> (hoAdd,  hoMult)
                                              (True, False) -> (hoSub,  hoMult)
                                              (False, True) -> (hoMult,  hoExp)
                                              _             -> (hoDiv,   hoExp)

--------------------------------------------------------------------------------
-- mo / mO : Morpheme (More - Repetition Range)
--------------------------------------------------------------------------------
evalMoreRepetition :: [Value] -> Eval ()
evalMoreRepetition [val, numTerms] = do
  ws <- workingSeq <$> getEnv id
  case splitAtLastVList ws of
    Just (prefixWithVList, midVals) | not (null midVals), all isInteger (midVals ++ [val]), isInteger numTerms -> do
      let n = getIntegerValue numTerms
      when (n < 1) $
        throwLutuError "The number of repetitions for pattern 'mo' must be >= 1."
      let pat = midVals ++ [val]
          repList = VList (concat (replicate (fromIntegral n) pat))
      modifyEnv $ \fr -> fr { workingSeq = prefixWithVList ++ [repList]
                            , workingSeqCount = length prefixWithVList + 1 }
    _ -> do
      when (isInteger numTerms && getIntegerValue numTerms < 4) $
        throwLutuError "The number of terms in a repetition range ('mo') must be >= 4."
      let n = if isInteger numTerms then getIntegerValue numTerms else 4
          terms = if n == 4 then [val, val, val, val]
                  else if n == 5 then [val, val, val, val, val]
                  else [val, val, val, ellipsis, val]
          rngVal = VRng (RangeDef (Just val) val i0 (Just numTerms) ArithmeticRange (Just (hyperOpPlaceHolder, terms, False)))
      saveOffValue rngVal
  where
    splitAtLastVList xs =
      let (afterRev, fromVListRev) = break (\v -> case v of VList _ -> True; _ -> False) (reverse xs)
      in case fromVListRev of
           [] -> Nothing
           _  -> Just (reverse fromVListRev, reverse afterRev)
evalMoreRepetition args = throwLutuError $ "mo expects exactly 2 arguments (value, count) but received " ++ show (length args)

--------------------------------------------------------------------------------
-- Bowers / Bird Array Dimensional Separators: ha, hu, he, hi, ho, hy
--------------------------------------------------------------------------------
evalSeparator :: [Value] -> [Value] -> Eval ()
evalSeparator lvls _ = do
  debugState $ "evalSeparator: " ++ show lvls
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [VSep lvls], workingSeqCount = workingSeqCount fr + 1 }

evalHyperSeparator :: Char -> Integer -> [Value] -> Eval ()
evalHyperSeparator c count _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 2) $
    throwLutuError "A hyperseparator requires at least 2 preceding array entries."
  when (lfs > 1 && length ws < 1) $
    throwLutuError "A hyperseparator in a nested separator requires at least 1 preceding array entry."
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [VHyperSep c count []], workingSeqCount = workingSeqCount fr + 1 }

evalCircleSeparator :: Integer -> [Value] -> Eval ()
evalCircleSeparator count _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 2) $
    throwLutuError "A circle separator requires at least 2 preceding array entries."
  when (lfs > 1 && length ws < 1) $
    throwLutuError "A circle separator in a nested separator requires at least 1 preceding array entry."
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [VCircleSep count []], workingSeqCount = workingSeqCount fr + 1 }

evalByrdParamCircleSeparator :: [Value] -> Eval ()
evalByrdParamCircleSeparator _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 3) $
    throwLutuError "Parametric circle separator requires at least 1 subscript value and 2 preceding array entries."
  when (lfs > 1 && length ws < 2) $
    throwLutuError "Parametric circle separator in a nested separator requires at least 1 subscript value and 1 preceding array entry."
  let (prevWs, param) = (init ws, last ws)
  n <- case param of
         VInt k | k >= 1 -> pure k
         _               -> throwLutuError "The circle separator subscript parameter must be a positive integer."
  when (n <= 10) $
    let opt = "cyi" ++ (if n == 1 then "" else [fst (legionLevelVowels !! fromIntegral (n - 1))])
    in throwLutuError $ "Suboptimal: use '" ++ opt ++ "' instead of parametric subscript for count <= 10."
  modifyEnv $ \fr -> fr { workingSeq = prevWs ++ [VCircleSep n []], workingSeqCount = length prevWs + 1 }

evalGeometricSeparator :: GeometricShape -> Integer -> [Value] -> Eval ()
evalGeometricSeparator shape count _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 2) $
    throwLutuError $ "A " ++ shapeSymbol shape ++ " separator requires at least 2 preceding array entries."
  when (lfs > 1 && length ws < 1) $
    throwLutuError $ "A " ++ shapeSymbol shape ++ " separator in a nested separator requires at least 1 preceding array entry."
  let val = if shape == CircleShape then VCircleSep count [] else VGeometricSep shape count []
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }

evalChrisBirdParamOperator :: Integer -> [Value] -> Eval ()
evalChrisBirdParamOperator count _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 3) $
    throwLutuError "Generalized Chris Bird operator 'cyY' requires at least 1 level parameter and 2 preceding array entries."
  when (lfs > 1 && length ws < 2) $
    throwLutuError "Generalized Chris Bird operator 'cyY' in a nested separator requires at least 1 level parameter and 1 preceding array entry."
  let (prevWs, param) = (init ws, last ws)
  lvl <- case param of
           VInt k | k >= 1 -> pure k
           _               -> throwLutuError "Generalized Chris Bird operator 'cyY' level parameter must be a positive integer."
  when (lvl <= 10) $
    let optMorph = case lvl of
          1 -> "cy"
          2 -> "cyu"
          3 -> "cya"
          _ -> case lookup lvl [ (v, k) | (k, v) <- legionLevelVowels ] of
                 Just ch -> "cy" ++ [ch]
                 Nothing -> "cy"
    in throwLutuError $ "Suboptimal: use '" ++ optMorph ++ "' instead of 'cyY' for level <= 10."
  let val = VBANOp lvl count []
  modifyEnv $ \fr -> fr { workingSeq = prevWs ++ [val], workingSeqCount = length prevWs + 1 }

evalByrdParamGeometricSeparator :: GeometricShape -> [Value] -> Eval ()
evalByrdParamGeometricSeparator shape _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 3) $
    throwLutuError $ "Parametric " ++ shapeSymbol shape ++ " separator requires at least 1 subscript value and 2 preceding array entries."
  when (lfs > 1 && length ws < 2) $
    throwLutuError $ "Parametric " ++ shapeSymbol shape ++ " separator in a nested separator requires at least 1 subscript value and 1 preceding array entry."
  let (prevWs, param) = (init ws, last ws)
  n <- case param of
         VInt k | k >= 1 -> pure k
         _               -> throwLutuError $ "The " ++ shapeSymbol shape ++ " separator subscript parameter must be a positive integer."
  when (n <= 10) $
    let shapeCh = shapeLevelChar shape
        countCh = fst (legionLevelVowels !! fromIntegral (n - 1))
        opt = "cy" ++ [shapeCh] ++ (if countCh == shapeCh then "y" else if countCh == 'e' then "" else [countCh])
    in throwLutuError $ "Suboptimal: use '" ++ opt ++ "' instead of parametric subscript for count <= 10."
  let val = if shape == CircleShape then VCircleSep n [] else VGeometricSep shape n []
  modifyEnv $ \fr -> fr { workingSeq = prevWs ++ [val], workingSeqCount = length prevWs + 1 }

evalAlternatingHyperSeparator :: Integer -> [Value] -> Eval ()
evalAlternatingHyperSeparator count args = do
  lM <- getActualLastMorpheme
  case lM of
    Just m | not (null m) && toLower (head m) == 'g' -> evalHyperSeparator '\\' count args
    Just m | not (null m) && toLower (head m) == 'c' -> evalCircleSeparator count args
    _                                               -> evalHyperSeparator '/' count args

evalByrdParamHyperSeparator :: Char -> [Value] -> Eval ()
evalByrdParamHyperSeparator c _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  when (lfs == 1 && length ws < 3) $
    throwLutuError "Parametric hyperseparator requires at least 1 subscript value and 2 preceding array entries."
  when (lfs > 1 && length ws < 2) $
    throwLutuError "Parametric hyperseparator in a nested separator requires at least 1 subscript value and 1 preceding array entry."
  let (prevWs, param) = (init ws, last ws)
  n <- case param of
         VInt k | k >= 1 -> pure k
         _               -> throwLutuError "The hyperseparator subscript parameter must be a positive integer."
  when (n <= 10) $
    let opt = if c == '\\' then (if n == 1 then "cy" else "cye" ++ [fst (legionLevelVowels !! fromIntegral (n - 1))])
              else (if n == 1 then "cyu" else if n == 2 then "cyuy" else "cyu" ++ [fst (legionLevelVowels !! fromIntegral (n - 1))])
    in throwLutuError $ "Suboptimal: use '" ++ opt ++ "' instead of parametric subscript for count <= 10."
  modifyEnv $ \fr -> fr { workingSeq = prevWs ++ [VHyperSep c n []], workingSeqCount = length prevWs + 1 }

concludeHyperSeparatorSubexpression :: Char -> [Value] -> Eval ()
concludeHyperSeparatorSubexpression c _ = do
  let symName = if c == '\\' then "1-hyperseparator '\\'" else "2-hyperseparator '/'"
      morphName = if c == '\\' then "cyeY" else "cyuY"
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  when (lfs < 2) $
    throwLutuError $ "The " ++ symName ++ " subexpression closer '" ++ morphName ++ "' requires an open subexpression."
  resPre <- checkToStripHOFromPendingValues False
  subTerms <- case resPre of
                Just ho -> do
                  processPendingValue True
                  resHO <- applyHO ho
                  case resHO of
                    Right r -> pure [r]
                    Left e  -> throwLutuError e
                Nothing -> do
                  processPendingValue True
                  currFr <- getCurrentFrame
                  let wsCurr = workingSeq currFr
                      sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsCurr, isDimSep v]
                  if not (null sepIndices) && all (>= 1) sepIndices && length wsCurr >= 2
                    then do
                      let hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
                          hasConsecBirdSeps _            = False
                      when (hasConsecBirdSeps wsCurr) $
                        throwLutuError "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
                      case reverse wsCurr of
                        (VInt 2 : sep : _) | isDimSep sep ->
                          throwLutuError "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
                        _ -> pure ()
                      let wsFinal = if isDimSep (last wsCurr) then wsCurr ++ [i2] else wsCurr
                      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
                        throwLutuError "In BEAF / Bird Array Notation, all terms must be > 0."
                      when (last wsFinal == i1) $
                        throwLutuError "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
                      pure [VArNo wsFinal BAN]
                    else pure wsCurr
  when (null subTerms) $
    throwLutuError $ "Empty subexpression for " ++ symName ++ " morpheme '" ++ morphName ++ "'."
  subTermsSimp <- mapM simplifyEval subTerms
  mapM_ (\v -> do
    if v == VSegmentSep then pure ()
    else do
      pos <- isPositiveValue v
      when (not pos) $
        throwLutuError $ "All terms in a " ++ symName ++ " subexpression ('" ++ morphName ++ "') must be > 0.") subTermsSimp
  case subTermsSimp of
    [VInt n] | n <= 10 ->
      let opt = if c == '\\' then (if n == 1 then "cy" else "cye" ++ [fst (legionLevelVowels !! fromIntegral (n - 1))])
                else (if n == 1 then "cyu" else if n == 2 then "cyuy" else "cyu" ++ [fst (legionLevelVowels !! fromIntegral (n - 1))])
      in throwLutuError $ "Suboptimal: use '" ++ opt ++ "' instead of opening a subexpression for count <= 10."
    [VInt _] ->
      throwLutuError $ "Suboptimal: use '" ++ morphName ++ "' without opening a subexpression for a single integer subscript > 10."
    _ -> pure ()
  let nfs = tail fs
  modify (\s -> updateFrameStack s nfs)
  processPendingValue False
  parentWs <- workingSeq <$> getEnv id
  let isTopLevel = lfs == 2
  when (isTopLevel && length parentWs < 2) $
    throwLutuError $ "A " ++ symName ++ " ('" ++ morphName ++ "') requires at least 2 preceding array entries."
  when (not isTopLevel && length parentWs < 1) $
    throwLutuError $ "A nested " ++ symName ++ " requires at least 1 preceding array entry."
  let sepVal = VHyperSep c 1 subTermsSimp
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [sepVal], workingSeqCount = workingSeqCount fr + 1 }

concludeOrEvalParamHyperSeparator :: Char -> [Value] -> Eval ()
concludeOrEvalParamHyperSeparator c args = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  if lfs >= 2
    then concludeHyperSeparatorSubexpression c args
    else evalByrdParamHyperSeparator c args

concludeOrEvalHyperSep1 :: [Value] -> Eval ()
concludeOrEvalHyperSep1 args = do
  stMaster <- get
  let fs = getFrameStack stMaster
  if length fs >= 2
    then concludeHyperSeparatorSubexpression '\\' args
    else evalHyperSeparator '\\' 1 args

concludeOrEvalHyperSep2 :: [Value] -> Eval ()
concludeOrEvalHyperSep2 args = do
  stMaster <- get
  let fs = getFrameStack stMaster
  if length fs >= 2
    then concludeHyperSeparatorSubexpression '/' args
    else evalHyperSeparator '/' 1 args

evalAlternatingParamHyperSeparator :: [Value] -> Eval ()
evalAlternatingParamHyperSeparator args = do
  lM <- getActualLastMorpheme
  case lM of
    Just m | not (null m) && toLower (head m) == 'c' -> evalByrdParamCircleSeparator args
    _                                               -> evalByrdParamHyperSeparator '/' args

evalByrdParamSeparator :: Int -> [Value] -> Eval ()
evalByrdParamSeparator cnt _ = do
  processPendingValue False
  ws <- workingSeq <$> getEnv id
  let suffix = case lookup (fromIntegral cnt) [ (val, ch) | (ch, val) <- legionLevelVowels ] of
                 Just ch | cnt >= 2 -> [ch]
                 _                  -> ""
  when (length ws < 2 + cnt) $
    throwLutuError $ "hyY" ++ suffix ++ " requires at least " ++ show (2 + cnt) ++ " arguments (with the last " ++ show cnt ++ " arguments becoming the separator parameters)."
  let (prevWs, params) = splitAt (length ws - cnt) ws
  paramsSimp <- mapM simplifyEval params
  mapM_ (\p -> do
    pos <- isPositiveValue p
    when (not pos) $
      throwLutuError $ "The separator parameters for 'hyY" ++ suffix ++ "' must all be > 0.") paramsSimp
  when (cnt > 1 && last paramsSimp == i1) $
    throwLutuError "Suboptimal: trailing 1 in Bird separator is redundant; use fewer parameters instead."
  m <- getCurrMorpheme
  let pfx = if take 2 m == "cy" then "cy" else "hy"
  case paramsSimp of
    [paramSimp] | isInteger paramSimp && getIntegerValue paramSimp <= 10 ->
      let n = getIntegerValue paramSimp
          opt = if n == 1 then pfx
                else case lookup n [ (val, ch) | (ch, val) <- legionLevelVowels ] of
                       Just ch -> pfx ++ [ch]
                       Nothing -> pfx
      in throwLutuError $ "Suboptimal: use '" ++ opt ++ "' instead of '" ++ pfx ++ "Y' for separator level <= 10."
    [VInt l1, VInt l2] | l1 >= 1 && l1 <= 10 && l2 >= 2 && l2 <= 10 ->
      case (lookup l1 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l2 [ (val, ch) | (ch, val) <- legionLevelVowels ]) of
        (Just v1, Just v2) ->
          let v2' = if v1 == v2 then 'y' else v2
          in throwLutuError $ "Suboptimal: use '" ++ pfx ++ [v1, v2'] ++ "' instead of '" ++ pfx ++ "Yu' for separator entries <= 10."
        _ -> pure ()
    [VInt l1, VInt l2, VInt l3] | l1 >= 1 && l1 <= 10 && l2 >= 1 && l2 <= 10 && l3 >= 2 && l3 <= 10 ->
      case (lookup l1 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l2 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l3 [ (val, ch) | (ch, val) <- legionLevelVowels ]) of
        (Just v1, Just v2, Just v3) ->
          let s = if v1 == v2 && v2 == v3 then [v1, 'y', v3]
                  else if v1 == v2        then [v1, 'y', v3]
                  else if v2 == v3        then [v1, v2, 'y']
                  else                         [v1, v2, v3]
          in throwLutuError $ "Suboptimal: use '" ++ pfx ++ s ++ "' instead of '" ++ pfx ++ "Ya' for separator entries <= 10."
        _ -> pure ()
    _ -> pure ()
  modifyEnv $ \fr -> fr { workingSeq = prevWs ++ [VSep paramsSimp], workingSeqCount = length prevWs + 1 }

concludeSeparatorSubexpression :: [Value] -> Eval ()
concludeSeparatorSubexpression _ = do
  m <- getCurrMorpheme
  let closerName = if take 2 m == "vY" then "vY" else "hY"
      pfx = "hy"
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  when (lfs < 2) $
    throwLutuError $ "The separator subexpression closer '" ++ closerName ++ "' requires an open subexpression (e.g. opened by 'bo' or a capitalized morpheme)."
  resPre <- checkToStripHOFromPendingValues False
  subTerms <- case resPre of
                Just ho -> do
                  processPendingValue True
                  resHO <- applyHO ho
                  case resHO of
                    Right r -> pure [r]
                    Left e  -> throwLutuError e
                Nothing -> do
                  processPendingValue True
                  currFr <- getCurrentFrame
                  let wsCurr = workingSeq currFr
                      sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsCurr, isDimSep v]
                  if not (null sepIndices) && all (>= 1) sepIndices && length wsCurr >= 2
                    then do
                      let hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
                          hasConsecBirdSeps _            = False
                      when (hasConsecBirdSeps wsCurr) $
                        throwLutuError "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
                      case reverse wsCurr of
                        (VInt 2 : sep : _) | isDimSep sep ->
                          throwLutuError "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
                        _ -> pure ()
                      let wsFinal = if isDimSep (last wsCurr) then wsCurr ++ [i2] else wsCurr
                      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
                        throwLutuError "In BEAF / Bird Array Notation, all terms must be > 0."
                      when (last wsFinal == i1) $
                        throwLutuError "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
                      pure [VArNo wsFinal BAN]
                    else pure wsCurr
  when (null subTerms) $
    throwLutuError $ "Empty subexpression for separator morpheme '" ++ closerName ++ "'."
  subTermsSimp <- mapM simplifyEval subTerms
  mapM_ (\v -> do
    pos <- isPositiveValue v
    when (not pos) $
      throwLutuError $ "All terms in a Bird separator ('" ++ closerName ++ "') must be > 0.") subTermsSimp
  when (length subTermsSimp > 1 && last subTermsSimp == i1 && not (any isDimSep subTermsSimp)) $
    throwLutuError $ "Suboptimal: trailing 1 in Bird separator is redundant; omit the trailing 1 in '" ++ closerName ++ "' subexpression."
  case subTermsSimp of
    [VInt 1] ->
      throwLutuError $ "Suboptimal: use '" ++ pfx ++ "' instead of '(1)' in '" ++ closerName ++ "' subexpression."
    [VInt n] | n >= 2 && n <= 10 ->
      case lookup n [ (val, ch) | (ch, val) <- legionLevelVowels ] of
        Just ch -> throwLutuError $ "Suboptimal: use '" ++ pfx ++ [ch] ++ "' instead of '" ++ closerName ++ "' subexpression for separator level <= 10."
        Nothing -> pure ()
    [VInt l1, VInt l2] | l1 >= 1 && l1 <= 10 && l2 >= 2 && l2 <= 10 ->
      case (lookup l1 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l2 [ (val, ch) | (ch, val) <- legionLevelVowels ]) of
        (Just v1, Just v2) ->
          let v2' = if v1 == v2 then 'y' else v2
          in throwLutuError $ "Suboptimal: use '" ++ pfx ++ [v1, v2'] ++ "' instead of '" ++ closerName ++ "' subexpression for 2-entry separator with entries <= 10."
        _ -> pure ()
    [VInt l1, VInt l2, VInt l3] | l1 >= 1 && l1 <= 10 && l2 >= 1 && l2 <= 10 && l3 >= 2 && l3 <= 10 ->
      case (lookup l1 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l2 [ (val, ch) | (ch, val) <- legionLevelVowels ], lookup l3 [ (val, ch) | (ch, val) <- legionLevelVowels ]) of
        (Just v1, Just v2, Just v3) ->
          let s = if v1 == v2 && v2 == v3 then [v1, 'y', v3]
                  else if v1 == v2        then [v1, 'y', v3]
                  else if v2 == v3        then [v1, v2, 'y']
                  else                         [v1, v2, v3]
          in throwLutuError $ "Suboptimal: use '" ++ pfx ++ s ++ "' instead of '" ++ closerName ++ "' subexpression for 3-entry separator with entries <= 10."
        _ -> pure ()
    _ -> pure ()
  let nfs = tail fs
  modify (\s -> updateFrameStack s nfs)
  processPendingValue False
  parentWs <- workingSeq <$> getEnv id
  let isTopLevel = lfs == 2
  when (isTopLevel && length parentWs < 2) $
    throwLutuError $ "A dimensional separator ('" ++ closerName ++ "') requires at least 2 preceding array entries."
  when (not isTopLevel && length parentWs < 1) $
    throwLutuError "A nested separator in BAN requires at least 1 preceding array entry."
  let sepVal = VSep subTermsSimp
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [sepVal], workingSeqCount = workingSeqCount fr + 1 }

concludeAngleSeparatorSubexpression :: [Value] -> Eval ()
concludeAngleSeparatorSubexpression _ = do
  let closerName = "cyaY"
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  when (lfs < 2) $
    throwLutuError $ "The angle-bracketed separator subexpression closer '" ++ closerName ++ "' requires an open subexpression."
  resPre <- checkToStripHOFromPendingValues False
  subTerms <- case resPre of
                Just ho -> do
                  processPendingValue True
                  resHO <- applyHO ho
                  case resHO of
                    Right r -> pure [r]
                    Left e  -> throwLutuError e
                Nothing -> do
                  processPendingValue True
                  currFr <- getCurrentFrame
                  pure (workingSeq currFr)
  when (null subTerms) $
    throwLutuError $ "Empty subexpression for angle-bracketed separator morpheme '" ++ closerName ++ "'."
  subTermsSimp <- mapM simplifyEval subTerms
  mapM_ (\v -> do
    pos <- isPositiveValue v
    when (not pos) $
      throwLutuError ("All terms in an angle-bracketed separator ('" ++ closerName ++ "') must be > 0.")) subTermsSimp
  let nfs = tail fs
  modify (\s -> updateFrameStack s nfs)
  processPendingValue False
  parentWs <- workingSeq <$> getEnv id
  let isTopLevel = lfs == 2
  when (isTopLevel && length parentWs < 2) $
    throwLutuError ("An angle-bracketed separator ('" ++ closerName ++ "') requires at least 2 preceding array entries.")
  when (not isTopLevel && length parentWs < 1) $
    throwLutuError "A nested angle-bracketed separator requires at least 1 preceding array entry."
  let sepVal = VAngleSep subTermsSimp
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [sepVal], workingSeqCount = workingSeqCount fr + 1 }

concludeCircleSeparatorSubexpression :: [Value] -> Eval ()
concludeCircleSeparatorSubexpression _ = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  when (lfs < 2) $
    throwLutuError "The circle separator subexpression closer 'cyi' requires an open subexpression."
  resPre <- checkToStripHOFromPendingValues False
  subTerms <- case resPre of
                Just ho -> do
                  processPendingValue True
                  resHO <- applyHO ho
                  case resHO of
                    Right r -> pure [r]
                    Left e  -> throwLutuError e
                Nothing -> do
                  processPendingValue True
                  currFr <- getCurrentFrame
                  let wsCurr = workingSeq currFr
                      sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsCurr, isDimSep v]
                  if not (null sepIndices) && all (>= 1) sepIndices && length wsCurr >= 2
                    then do
                      let hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
                          hasConsecBirdSeps _            = False
                      when (hasConsecBirdSeps wsCurr) $
                        throwLutuError "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
                      case reverse wsCurr of
                        (VInt 2 : sep : _) | isDimSep sep ->
                          throwLutuError "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
                        _ -> pure ()
                      let wsFinal = if isDimSep (last wsCurr) then wsCurr ++ [i2] else wsCurr
                      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
                        throwLutuError "In BEAF / Bird Array Notation, all terms must be > 0."
                      when (last wsFinal == i1) $
                        throwLutuError "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
                      pure [VArNo wsFinal BAN]
                    else pure wsCurr
  when (null subTerms) $
    throwLutuError "Empty subexpression for circle separator morpheme 'cyi'."
  subTermsSimp <- mapM simplifyEval subTerms
  mapM_ (\v -> do
    pos <- isPositiveValue v
    when (not pos) $
      throwLutuError "All terms in a circle separator ('cyi') must be > 0.") subTermsSimp
  let nfs = tail fs
  modify (\s -> updateFrameStack s nfs)
  processPendingValue False
  parentWs <- workingSeq <$> getEnv id
  let isTopLevel = lfs == 2
  when (isTopLevel && length parentWs < 2) $
    throwLutuError "A circle separator ('cyi') requires at least 2 preceding array entries."
  when (not isTopLevel && length parentWs < 1) $
    throwLutuError "A nested circle separator requires at least 1 preceding array entry."
  let sepVal = if subTermsSimp == [VInt 1] then VCircleSep 1 [] else VCircleSep 1 subTermsSimp
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [sepVal], workingSeqCount = workingSeqCount fr + 1 }

concludeOrEvalCircle :: [Value] -> Eval ()
concludeOrEvalCircle args = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  if lfs >= 2
    then concludeCircleSeparatorSubexpression args
    else evalCircleSeparator 1 args

concludeGeometricSeparatorSubexpression :: GeometricShape -> [Value] -> Eval ()
concludeGeometricSeparatorSubexpression shape _ = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  when (lfs < 2) $
    throwLutuError $ "The " ++ shapeSymbol shape ++ " separator subexpression closer requires an open subexpression."
  resPre <- checkToStripHOFromPendingValues False
  subTerms <- case resPre of
                Just ho -> do
                  processPendingValue True
                  resHO <- applyHO ho
                  case resHO of
                    Right r -> pure [r]
                    Left e  -> throwLutuError e
                Nothing -> do
                  processPendingValue True
                  currFr <- getCurrentFrame
                  let wsCurr = workingSeq currFr
                      sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsCurr, isDimSep v]
                  if not (null sepIndices) && all (>= 1) sepIndices && length wsCurr >= 2
                    then do
                      let hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
                          hasConsecBirdSeps _            = False
                      when (hasConsecBirdSeps wsCurr) $
                        throwLutuError "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
                      case reverse wsCurr of
                        (VInt 2 : sep : _) | isDimSep sep ->
                          throwLutuError "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
                        _ -> pure ()
                      let wsFinal = if isDimSep (last wsCurr) then wsCurr ++ [i2] else wsCurr
                      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
                        throwLutuError "In BEAF / Bird Array Notation, all terms must be > 0."
                      when (last wsFinal == i1) $
                        throwLutuError "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
                      pure [VArNo wsFinal BAN]
                    else pure wsCurr
  when (null subTerms) $
    throwLutuError $ "Empty subexpression for " ++ shapeSymbol shape ++ " separator morpheme."
  subTermsSimp <- mapM simplifyEval subTerms
  mapM_ (\v -> do
    if v == VSegmentSep then pure ()
    else do
      pos <- isPositiveValue v
      when (not pos) $
        throwLutuError $ "All terms in a " ++ shapeSymbol shape ++ " separator must be > 0.") subTermsSimp
  let nfs = tail fs
  modify (\s -> updateFrameStack s nfs)
  processPendingValue False
  parentWs <- workingSeq <$> getEnv id
  let isTopLevel = lfs == 2
  when (isTopLevel && length parentWs < 2) $
    throwLutuError $ "A " ++ shapeSymbol shape ++ " separator requires at least 2 preceding array entries."
  when (not isTopLevel && length parentWs < 1) $
    throwLutuError $ "A nested " ++ shapeSymbol shape ++ " separator requires at least 1 preceding array entry."
  let sepVal = if shape == CircleShape
               then (if subTermsSimp == [VInt 1] then VCircleSep 1 [] else VCircleSep 1 subTermsSimp)
               else (if subTermsSimp == [VInt 1] then VGeometricSep shape 1 [] else VGeometricSep shape 1 subTermsSimp)
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [sepVal], workingSeqCount = workingSeqCount fr + 1 }

concludeOrEvalGeometric :: GeometricShape -> [Value] -> Eval ()
concludeOrEvalGeometric shape args = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
  if lfs >= 2
    then concludeGeometricSeparatorSubexpression shape args
    else evalGeometricSeparator shape 1 args

evalSegmentSeparator :: [Value] -> Eval ()
evalSegmentSeparator _ = do
  processPendingValue False
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [VSegmentSep], workingSeqCount = workingSeqCount fr + 1 }

concludeAlternatingSubexpression :: [Value] -> Eval ()
concludeAlternatingSubexpression args = do
  lM <- getActualLastMorpheme
  case lM of
    Just m | not (null m) && (m == "cyi" || m == "cYi") -> concludeCircleSeparatorSubexpression args
    _                                                   -> concludeSeparatorSubexpression args

evalArrayParens :: [Value] -> Eval ()
evalArrayParens _ = do
  debugState "evalArrayParens"
  pure ()

-----------------------------
isInt :: Maybe Value -> Bool
isInt (Just i) = isInteger i
isInt _        = False

equalCheck :: Maybe Value -> Value -> Bool
equalCheck (Just b)  e  = b == e
equalCheck _         _  = False

-- this logic can be expanded ZZZ
isNarrowRange :: Value -> Bool
isNarrowRange (VRng rd) = case (rngStart rd, rngEnd rd, rngStep rd) of
  (Just (VInt bI), VInt eI, VInt iI) ->
    if rngKind rd == ArithmeticRange
    then abs (eI - bI) < iI
    else let (low, high) = if bI < eI then (bI, eI) else (eI, bI)
         in if low > 0 then (div high low) < iI else False
  _ -> False
isNarrowRange _ = False 

-- This must be modified to reach back into nonSimpleValues and change them as well
-- Also, what about saving unfinished range variables?  Should that be disallowed?
-- have it save off to state along with nonSimpleValues.  Simplifies the code
setMissingHyperOpForRanges :: Value -> Eval [Value]
setMissingHyperOpForRanges h = do
                                 upb <- getEvalUBPowerOf10
                                 fr <- getCurrentFrame                            
                                 let ws = workingSeq fr
                                     ns = nonSimpleValues fr

                                 (ws', ns') <- (\(a,b) -> (reverse a, reverse b)) <$> fARs (reverse ws) (reverse ns) upb
                                 let (wsFinal, nsFinal) = combineRanges ws ws' ns'
                                 modifyEnv $ \fr' -> fr' { workingSeq      = wsFinal 
                                                         , nonSimpleValues = nsFinal}  
                                 pure wsFinal                    
  where
    combineRanges preWs xs nsv =
      let wasUnboundRng (VRng rd) = case rngHyperOp rd of
                                      Nothing -> True
                                      Just (oh, _, _) -> oh == hyperOpPlaceHolder
          wasUnboundRng _         = False
          isNonFactRng (VRng rd)  = not (isFactorial (VRng rd))
          isNonFactRng _          = False
          isEligible p x          = wasUnboundRng p && isNonFactRng x
          isScalar (VInt _)       = True
          isScalar _              = False
          eligibleFlags           = zipWith isEligible preWs xs
          hasEligibleRng          = or eligibleFlags
      in if hasEligibleRng && length xs >= 2 && length preWs == length xs
            && all (\(u, v) -> u || isScalar v) (zip eligibleFlags xs)
         then
           let allTerms = concatMap getRangeTerms xs
               combinedVal = if any isEllipsis allTerms || (length allTerms >= 7 && h >= hoExp)
                             then VChain allTerms [h]
                             else VHO allTerms h
           in ([combinedVal], nsv ++ [combinedVal])
         else (xs, nsv)

    getRangeTerms (VRng rd) =
      let effectiveStart = fromMaybe (rangeDefaultStart rd) (rngStart rd)
      in case (effectiveStart, rngEnd rd, rngStep rd, rngKind rd) of
        (VInt bI, VInt eI, VInt 1, ArithmeticRange)
          | eI - bI >= 4 -> [VInt bI, VInt (bI + 1), ellipsis, VInt eI]
          | bI <= eI     -> [VInt v | v <- [bI .. eI]]
          | bI - eI >= 4 -> [VInt bI, VInt (bI - 1), ellipsis, VInt eI]
          | otherwise    -> [VInt v | v <- [bI, bI - 1 .. eI]]
        _ -> case rngHyperOp rd of
          Just (_, tl, _) | not (null tl) -> tl
          _ -> case rangeToValues 5000 rd of
            Just terms -> terms
            Nothing    -> [rngEnd rd]
    getRangeTerms (VList xs) = xs
    getRangeTerms v = [v]

    fARs :: [Value] -> [Value] -> Int -> Eval ([Value], [Value])
    fARs []     ns _ = pure ([], ns) 
    fARs (v:vs) ns u = do
                        (v', continueFlag) <- fR u v
                        validate v'
                        let ns' = if v' /= v then (replaceFirst v v' ns) else ns
                        if continueFlag 
                        then do
                               (vs', ns'') <- fARs vs ns' u
                               pure (v' : vs', ns'')
                        else pure (v' : vs, ns')
    
    fR :: Int -> Value -> Eval (Value, Bool)
    fR u (VHO vals level)          = do
                                       vals' <- mapM (fmap fst . fR u) vals
                                       (level', _) <- fR u level
                                       pure (VHO vals' level', True)
    fR _ (VRng rd) | rngStep rd == i0 || isZero (rngStep rd), Just b <- rngStart rd, Just n <- rngTermCount rd =
      pure (VHO [b, n] (addHOLevel h 1), True)
    fR u (VRng rd) = do
      mb' <- traverse (fmap fst . fR u) (rngStart rd)
      (e', _) <- fR u (rngEnd rd)
      (i', _) <- fR u (rngStep rd)

      mh' <- traverse (\(h', tl, uf) -> do
                          (h'', _) <- fR u h'
                          pure (h'', tl, uf))
                      (rngHyperOp rd)
      let isAp = rngKind rd == ArithmeticRange
      v <- case mh' of
             Nothing -> case mb' of
                          Just _  -> setRangeRep mb' e' i' isAp (Just h) u 
                          Nothing -> setRangeRep (Just $ dfltBgn i' isAp) e' i' isAp (Just h) u
             Just (h', r, q) | h' == hyperOpPlaceHolder -> pure $ VRng (rd { rngStart = mb', rngEnd = e', rngStep = i', rngHyperOp = Just (h, r, q) })
                             | otherwise                -> pure $ VRng (rd { rngStart = mb', rngEnd = e', rngStep = i', rngHyperOp = mh' })
      pure (v, True)
    fR _ v                   = pure (v, True)

    dfltBgn s f = case (h, f) of
                    (VInt 1, True)  -> i1
                    (VInt 1, False) -> s  -- for addition just start with the step (no need to start with zero
                    (VInt 2, _    ) -> i1 -- factorial and otherwise setup
                    _               -> i2

    validate (VRng rd)
      | Just b <- rngStart rd, isInteger b, isInteger (rngEnd rd), isHyperExpr (rngStep rd) =
          throwLutuError $ "Range req'd: " ++ show b ++ " to " ++ show (rngEnd rd) ++ " with absurd increment: " ++ show (rngStep rd)
      | isNarrowRange (VRng rd) =
          throwLutuError $ "Range too narrow to be optimal: from " ++ show (rngStart rd) ++ " to " ++ show (rngEnd rd) ++ " with increment: " ++ show (rngStep rd)
    validate _  = pure ()

    replaceFirst :: Eq a => a -> a -> [a] -> [a]
    replaceFirst old new = go
                           where
                                go []                 = []
                                go (x:xs) | x == old  = new : xs
                                          | otherwise = x : go xs

setRangeRep :: (Maybe Value) -> Value -> Value -> Bool -> (Maybe Value) -> Int -> Eval Value
setRangeRep b' e i f h' u =
  do
    debugState $ "Setting Range Rep with b = " ++ show b' ++ ", e = " ++ show e ++ ", i = " ++ show i ++ ", f = " ++ show f ++ ", h = " ++ show h' ++ ", u = " ++ show u
    case (b', h') of
      (Just b, Just h) | h == hoMult, b == i1, i == i1, f == True 
                         -> pure $ VRng (RangeDef b' e i Nothing ArithmeticRange (Just (h, [], True))) -- no need for values with factorial rep

                       | h == hoMult, e == i1, i == i1, f == True -- flip the beginning and end
                         -> pure $ VRng (RangeDef (Just e) b i Nothing ArithmeticRange (Just (h, [], True))) -- no need ...

                       | f,     isB, isE, isI, i /= i1 
                         -> implGen (VInt $ eI + (if bI < eI then -m else m)) False -- correct end of range value

                       | not f, isB, isE, isI, i /= i1
                         -> implGen (VInt $ if bI < eI then (prod' bI) else (quot' bI)) False -- compute correct "end"B for end of range

                       | beSimpleExp, hi, hbb == hbi, hob == hoi, sf hli
                         -> implGen (VHO [hbb, VInt $ if vxB > vxE then (vxE + diffBEIup) else (vxE - diffBEIdown)] hoExp) False

                       | beSimpleExp, isI, isHBB, vxI' > 0 
                         -> implGen (VHO [hbb, VInt $ if vxB > vxE then (vxE + diffBEIup') else (vxE - diffBEIdown')] hoExp) False

                       | not f, isI, hb, he, isHBB, isHBE, mod iI bbI == 0,     mod bbI beI == 0 
                         -> implGen e False

                       | not f, isI, hb, isE, isHBB, mod iI bbI == 0, mod bbI eI == 0 
                         -> implGen e False           

                       | not f, isI, isB, he, isHBE, mod iI bI == 0, mod bI  beI == 0  
                         -> implGen e False

                       | not f, isB, isI, he
                         -> do 
                              debugState $ "Setting Range Rep with gple = " ++ show gple
                              implGen (VHO [b, VHO [i, gple] hoExp] hoMult) False

                       | f, isE, isI, iI > 0, Just r <- valueMod b iI
                       , valueLowerBoundCap (eI + 1) b > Just eI
                         -> let diff = (r - eI) `mod` iI
                            in implGen (VInt (eI + diff)) False

                       | otherwise
                         -> implGen e (i /= i1) -- can't determine with certainty correct end of range at this time

                       where gIV v                  = getIntegerValue v
                             (isB, isE, isI)        = (isInteger b,    isInteger e,    isInteger i)
                             (hb, he, hi)           = (isHyperExpr b,  isHyperExpr e,  isHyperExpr i)
                             (hob, hoe, hoi)        = (getHyperOp b,   getHyperOp e,   getHyperOp i)
                             (hbb, hbe, hbi)        = (getHyperBase b, getHyperBase e, getHyperBase i)
                             (hlb, hle, hli)        = (getHyperList b, getHyperList e, getHyperList i)
                             (expB, expE, expI)     = (last hlb, last hle, last hli)
                             (vxB, vxE, vxI, vxI')  = (gIV expB, gIV expE, gIV expI, getPow gII)
                             beSimpleExp            = not f && hb && he && hbb == hbe && hob == hoe && hob == hoExp && sf hlb && sf hle
                             (gIB, gII)             = (gIV b, gIV i)
                             getPow pc              = getPow' pc 0
                             getPow' pc cp          = if mod pc hbbI /= 0
                                                      then if pc == 1 then cp else 0
                                                      else getPow' (div pc hbbI) (cp + 1)
                             sf hl                  = length hl == 2 && isInteger (last hl)
                             (mvxBI, mvxEI)         = (mod vxB vxI, mod vxE vxI) 
                             diffBEIup              = mod (mvxBI - mvxEI) vxI 
                             diffBEIdown            = mod (vxI - diffBEIup) vxI

                             (isHBB, hbbI, isHBE)   = (isInteger hbb, gIV hbb, isInteger hbe)
                             (mvxBI', mvxEI')       = (mod vxB vxI', mod vxE vxI')
                             diffBEIup'             = mod (mvxBI' - mvxEI') vxI'
                             diffBEIdown'           = mod (vxI' - diffBEIup') vxI'
                             (bI, eI, iI, bbI, beI) = (gIV b, gIV e, gIV i, gIV hbb, gIV hbe)
                             gple                   = VInt $ greatestPowerLE gIB gII (gIV hbe) (gIV expE)
                             implGen e' uf          = if b > e' && (h == hoAdd || h == hoMult)
                                                      then iG e' b  (<) uf
                                                      else iG b  e' (if b > e' then (>) else (<)) uf
                             -- ZZZ fix this logic so it doesn't go beyond the end in either direction and maybe reduce to HO? 
                             -- b ^ (b + i) ^ (b + 2i) ^ ... ^ (e - i) ^ e.  This can be an HO.  Need to handle subtraction -1 * x
                             iG start end c uf      = do
                                                        endSimplified <- liftResult $ simplify u end
                                                        debugState $ "ZZZ: Setting Range Rep in iG. endSimp = " ++ show endSimplified ++ " vs. end = " ++ show end
                                                        let terms = [simplify u start, 
                                                                     simplify u $ VHO [start, i] op, 
                                                                     term3 start i op oppOp, -- this code should be simplified ZZZ
                                                                     Right ellipsis]
                                                        simplifiedTerms <- mapM liftResult terms
                                                        -- Take terms while they're not equal to the simplified end
                                                        let finalTerms = takeWhile (\t -> isEllipsis t || c t endSimplified) simplifiedTerms 
                                                            fT'        = case finalTerms of
                                                                           [] -> [start, endSimplified]
                                                                           _  -> finalTerms ++ [if ((isEllipsis (last finalTerms)) || (c (last finalTerms) endSimplified)) && 
                                                                                                   (length finalTerms == length simplifiedTerms)
                                                                                                then endSimplified else (simplifiedTerms !! (length finalTerms))]
                                                            eS'        = last fT'
                                                            rKind      = if f then ArithmeticRange else GeometricRange
                                                        pure $ VRng (RangeDef (Just $ head fT') eS' i Nothing rKind (Just (h, fT', uf)))
                                                      where (op, oppOp) = case (start < end, f) of
                                                                            (True,  True)  -> (hoAdd,  hoAdd) -- ZZZ: Verify
                                                                            (True,  False) -> (hoMult, hoMult)
                                                                            (False, True)  -> (hoSub,  hoAdd)
                                                                            (False, False) -> (hoDiv,  hoMult)
                             m                  = mod (abs (eI - bI)) iI
                             prod' w            = if w * iI > eI then w else prod' (w * iI) -- just keep multiplying until we exceed the ending
                             quot' w            = if w >= eI && w < iI * eI then w
                                                                            else if w < eI || mod w iI > 0 
                                                                                 then error "Logical error fixing end term for geometric progression"
                                                                                 else quot' $ div w iI
                             term3 s t o o'     = case simplify u (VHO [t, t] o') of
                                                    err@(Left _) -> err
                                                    Right v      -> simplify u (VHO [s, v] o)

      _                  -> error "Logic error: Range should have had beginning and hyperOp set by the time of the setRangeRep function call"

--------------------------------------------------------------------------------
-- Helpers               
--------------------------------------------------------------------------------
saveOffValue :: Value -> Eval ()
saveOffValue computedValue = do
                               debugState $ "Saving off value: " ++ show computedValue
                               -- throws an error at moment ->  debugState $ "PushToState with " ++ show computedValue
                               modifyEnv $ \fr -> fr {
                                                       workingSeq      = workingSeq fr ++ [ computedValue ]
                                                     , workingSeqCount = workingSeqCount fr + 1
                                                     , nonSimpleValues = nonSimpleValues fr ++ [computedValue] -- ZZZ may have to tweak this
                                                     }
                               debugState $ "Saving off value: After"

--------------------------------------------------------------------------------
-- Hyperoperation
--------------------------------------------------------------------------------
processPendingValueAndApplyHO :: Bool -> Eval (Result Value)
processPendingValueAndApplyHO checkToStripFlag = do
  debugState "processPendingValueAndApplyHO"
  resPre <- checkToStripHOFromPendingValues checkToStripFlag
  res    <- case resPre of
              Nothing -> do 
                           processPendingValue True
                           fr <- getCurrentFrame
                           let ws = workingSeq fr
                           isRaw <- getRawListMode
                           case (isRaw && checkToStripFlag, ws) of
                             (True, [VRng rd]) -> pure $ Right $ case rangeToValues 5000 rd of
                               Just xs -> VList xs
                               Nothing -> VRng rd
                             (True, [VList xs]) -> pure $ Right (VList xs)
                             (True, [VDivSeq fs off cnt]) -> pure $ Right $
                               if cnt <= 5000 then VList (divSeqToValues fs off cnt) else VDivSeq fs off cnt
                             (True, [VPrimeSeq off cnt]) -> pure $ Right $
                               if cnt <= 5000 then VList (primeSeqToValues off cnt) else VPrimeSeq off cnt
                             _ -> do
                               ho <- if hasPolyConstructor fr && length ws >= 2 && not (null ws) && isXExpr (head ws)
                                     then do
                                       modifyEnv $ \f -> f { hasPolyConstructor = False }
                                       pure (VLegn True (VInt 1) (VInt 1))
                                     else if length ws >= 2 && isFactorial (last ws)
                                     then pure hoMult
                                     else getIdentifier defaultHOLevelVarName 1 -- ZZZ: based on length?
                               debugState $ "Apply Default HO: " ++ show ho
                               applyHO ho
              Just ho -> do
                           processPendingValue True
                           debugState $ "Apply HO: " ++ show ho
                           applyHO ho    
 
  pure res 

-------------------------------------------------------
-- Note: Now there is possible both a new LutuExpr (string) and optimize the value returned.  Handle these as two different dimensions
--       for the time being
-------------------------------------------------------
containsMalformedList :: Bool -> Value -> Bool
containsMalformedList allowComplexInList val = case val of
  VHO xs h     -> (any isVList xs && any (not . isVList) xs) || isVList h || any (containsMalformedList False) xs || containsMalformedList False h
  VWeakHO xs h -> (any isVList xs && any (not . isVList) xs) || isVList h || any (containsMalformedList False) xs || containsMalformedList False h
  VList xs     -> (not allowComplexInList && any isComplexHyper xs) || any (containsMalformedList allowComplexInList) xs
  VChain bs hs -> any isVList bs || any isVList hs || any (containsMalformedList False) bs || any (containsMalformedList False) hs
  _            -> False
  where isVList (VList {}) = True
        isVList _          = False
        isComplexHyper (VHO {})     = True
        isComplexHyper (VWeakHO {}) = True
        isComplexHyper (VChain {})  = True
        isComplexHyper _            = False

verifyValidity :: (Int -> String -> Eval (Result Value)) -> Result Value -> Eval (Result Value)
verifyValidity roundTripEval res = case res of
                       Left _  -> pure res                                    
                       Right v -> do
                         stMaster <- get
                         let toks = getTokens stMaster
                             isRaw = rawListMode stMaster
                             allowComplexInTopList = isRaw || any (`elem` ["me", "dO", "kU", "nU", "xU", "ge", "gE", "de", "dE", "ne", "lo", "ke", "rA", "bO", "sY"]) toks
                         if containsMalformedList allowComplexInTopList v
                           then pure $ Left "Malformed or unsupported expression: raw bracketed list in result."
                           else do
                             let isLegnLevelVal (VHO _ (VLegn _ (VInt 1) (VInt 1))) = False
                                 isLegnLevelVal (VHO _ (VLegn {}))                 = True
                                 isLegnLevelVal (VLegn _ (VInt 1) (VInt 1))         = False
                                 isLegnLevelVal (VLegn {})                         = True
                                 isLegnLevelVal (VChain {})                        = True
                                 isLegnLevelVal _                                  = False
                                 realUB                                            = powerUBForEvalSave stMaster
                                 isIterationTok t                                  = case t of
                                                                                       (c:'i':rest) -> toLower c `elem` ("btlspv" :: String) && (null rest || all (`elem` ("aeiouyAEIOUY" :: String)) rest)
                                                                                       _            -> False
                                 isProceduralOp tok                                = tok `elem` [ "le", "de", "dE", "ge", "gE", "ne", "be", "bE", "fE", "pe", "fe", "so", "ri", "zi", "z", "za", "zu", "ze", "zo"
                                                                                                   , "me", "qi", "q", "qa", "qe", "qA", "qE", "qI", "qu", "qU", "qY", "wa", "w", "wA", "we", "wE", "wi", "wI", "wu", "wo", "wO"
                                                                                                   , "fo", "ku", "xe", "rE", "ga", "xo", "xu", "xa", "xA", "xE", "di", "mE"
                                                                                                   , "cu", "cE", "bO", "wU", "rY", "zI", "ka", "sY", "rA", "pE", "ke" ]
                                                                                     || isIterationTok tok
                                 hasProceduralOp                                   = any isProceduralOp toks
                             -- Comment out optimizations for legion level morphemes and procedural list/query operations
                             if isRaw || isLegnLevelVal v || hasProceduralOp
                               then pure $ higherSimplify v False realUB
                               else do
                                        let expr     = concat toks
                                            (mS, mV) = convertValueToLutuExprWithin (length expr) v
                                            v'       = case mV of
                                                         Nothing -> v
                                                         Just nV -> nV
                                        debugState $ "Verify Validity 1: v = " ++ (show v) ++ " and v' = " ++ (show v')
                                        case mS of
                                          Nothing -> do 
                                                       debugState $ "Verify Validity 2: v' = " ++ (show v')
                                                       pure $ higherSimplify v' False realUB
                                          Just r  -> do    
                                                       debugState $ "Verify Validity 3: v' = " ++ (show v')
                                                       let fF    = v /= v' -- force reevaluation if convert function returned an optimized value based on the exprssion
                                                       case () of
                                                         _ | length r > length expr -> pure $ higherSimplify v' fF realUB
                                                           | length r < length expr -> handleError v' expr r True fF realUB
                                                           | r == expr              -> pure $ higherSimplify v' fF realUB
                                                           | otherwise              -> handleError v' expr r False fF realUB

  where handleError v' expr r fewerFlag fF realUB = do
                                                      let v'' = higherSimplifyImpl v' fF realUB
                                                      rtRes <- roundTripEval realUB r
                                                      case rtRes of
                                                        Left err ->
                                                          throwLutuError $ "Bug in LutuRevEng: The result is: " ++ show v'' ++ ", and the suggested expression '" ++ r ++ "' failed to evaluate (" ++ err ++ ")."
                                                        Right rtV | rtV /= v'' && simplify realUB v'' /= Right rtV ->
                                                          throwLutuError $ "Bug in LutuRevEng: The result is: " ++ show v'' ++ ", BUT the suggested expression '" ++ r ++ "' evaluates to a different value: " ++ show rtV ++ "."
                                                        _ -> pure ()
                                                      _ <- saveOffExprAndResult r (show v'')
                                                      throwLutuError $ "The result is: " ++ show v'' ++ ", BUT the expression '" ++ r ++ "' is better than the input: '" ++ 
                                                                     expr ++ "'" ++ (if fewerFlag then ", as it's fewer characters." else ".")

higherSimplify :: Value -> Bool -> Int -> Result Value 
higherSimplify v fF realUB = Right $ higherSimplifyImpl v fF realUB

higherSimplifyImpl :: Value -> Bool -> Int -> Value
higherSimplifyImpl v fF realUB = if reEvalFlag
                                 then case simplify realUB v of
                                        Right v'' -> v''
                                        Left e    -> error $ "Logic error: There should not be an error at this point in the code: " ++ show e
                                 else v
                                 where reEvalFlag = (fF && realUB == minEvalPower) || realUB > minEvalPower

-------------------------------------------------------
-------------------------------------------------------

currMorphTruncDigit :: Eval Bool
currMorphTruncDigit = do
                        m <- getCurrMorpheme
                        pure $ isTruncatedDigitMorpheme m

lastMorphTruncDigit :: Eval Bool
lastMorphTruncDigit = do
                        lm <- getLastMorpheme
                        pure ( case lm of
                                 Nothing -> False
                                 Just m  -> isTruncatedDigitMorpheme m -- Note: At this point it must be a vowel as far as I know.  Should only be called from checkToStrip ...
                             )

-- ZZZ: Need to factor in the shape.  If it's truncated, that's no good
earlierMorphAValue :: Int -> Eval Bool -- #176 ZZZ (Maybe (Bool, TokenShape))
earlierMorphAValue p = do
                         eM <- getEarlierAdjMorpheme p
                         pure (case eM of
                                 Nothing -> False 
                                 Just m  -> isValueMorpheme m -- # 176Just (isValueMorpheme m, getTokenShape m)
                              )

lastMorphAValue :: Eval Bool -- ZZZ #176 (Maybe (Bool, TokenShape)) 
lastMorphAValue = earlierMorphAValue 1

currMorphNonTruncValue :: Eval (Bool)
currMorphNonTruncValue = do
                           m <- getCurrMorpheme
                           pure (if isValueMorpheme m
                                 then 
                                   case getTokenShape m of
                                     Just C -> False
                                     _      -> True
                                 else
                                   False
                                )  
                 
-- Should only be called when the current morpheme is a truncated digit
checkToStripHOFromPendingValues :: Bool -> Eval (Maybe Value)
checkToStripHOFromPendingValues valFlag = do
  fr          <- getCurrentFrame
  -- ZZZ #176 (lMoVal, _) <- lastMorphAValue
  lMoVal      <- lastMorphAValue
  cMeV        <- didCurrMorphemeEndInVowel
  currTrMV    <- currMorphTruncDigit
  lastTrMV    <- lastMorphTruncDigit
  currNTMV    <- currMorphNonTruncValue
  ncm         <- getNumericCombineMode
  let cD   = combineDigits fr
      cDl  = length cD
      {- We no longer strip final digits for hyperOps when building power based numbers 
         cP   = coeffPowerDgtPairs fr
         cPl  = length cP 
         edl  = snd $ last cP
      -}
      ws   = workingSeq fr
      wsL  = length ws
      wsC  = workingSeqCount fr
      seqm = wsC == 0 && length ws >= 2
      eC   = explicitlyCombined fr
      mtch = wsC > 0 || seqm
      dnc  = ncm == DoNotCombine

  case () of
    _ | any isDimSep ws                                                                     -> do
          debugState "CheckToStrip: in Bowers array context, not stripping HO"
          pure Nothing
      | (valFlag && not currTrMV) || (not valFlag && not lastTrMV) || eC                    -> do
          debugState $ "CheckToStrip a Digit. Nothing to do 1:  because vF = " ++ show valFlag ++ 
                       ", cmv = " ++ show currTrMV ++ " and lmv = " ++ show lastTrMV ++ ", or expl comb: " ++ show eC
          pure Nothing -- not truncated or its explicitly combined (like mankova or bavAn)
      | cDl == 1, not (null ws) && isIncompleteRange (last ws)                              -> do
          let ho = last cD
          modifyEnv $ \fr' -> fr' { combineDigits = init cD }
          debugState $ "CheckToStrip a Digit when processing an incomplete range"
          pure $ Just $ VInt ho
      | cDl == 1, [VList xs] <- ws, length xs >= 2                                          -> do
          let ho = last cD
          modifyEnv $ \fr' -> fr' { workingSeq = xs
                                  , workingSeqCount = length xs
                                  , combineDigits = init cD }
          debugState "CheckToStrip a Digit after unpacking single VList"
          pure $ Just $ VInt ho
      | cDl == 1, wsL == 1                                                                  -> throwLutuError $ "Truncated digit used indicating a HO but there was only 1 value queued"
      | not mtch                                                                            -> do
          debugState "CheckToStrip: Nothing to do 2"
          pure Nothing
{-    Don't do this anymore if you involve a power (like lu) to ensure it's consistent handling.
      | cPl > 0, not (null edl), even (length edl)                                          -> do
          let ho = last edl
          modifyEnv $ \fr' -> fr' { coeffPowerDgtPairs = init cP ++ [(fst (last cP), init edl)] }
          debugState "CheckToStrip an Exponent"
          pure $ Just $ VInt ho -}
      | cDl > 0, not valFlag, cMeV, lastTrMV, not currNTMV                                  -> do -- Must consider case: banManavnobanva (when building a num, must check if it's a digit)
          let ho = last cD
          modifyEnv $ \fr' -> fr' { combineDigits = init cD }
          debugState $ "CheckToStrip a Digit (valFlag = " ++ show valFlag ++ ", lmv = " ++ show lastTrMV
          pure $ Just $ VInt ho
      | valFlag, 
        ((cDl > 0 && ((not (even cDl) && dnc) || (not dnc && even cDl == lMoVal))) || seqm) -> do
          let ho = last cD
          modifyEnv $ \fr' -> fr' { combineDigits = init cD }
          debugState "CheckToStrip a Digit"
          pure $ Just $ VInt ho
      | otherwise                                                                           -> do
          debugState $ "CheckToStrip: Nothing to do 3: valFlag = " ++ show valFlag ++ ", cDl = " ++ show cDl ++ ", seqm = " ++ show seqm ++ ", currTrMV = " ++ show currTrMV
          pure Nothing

applyHO :: Value -> Eval (Result Value)
applyHO hyperOpLevel = do
  upb <- getEvalUBPowerOf10
  ws' <- setMissingHyperOpForRanges hyperOpLevel

  debugState $ "applyHO with " ++ show hyperOpLevel ++ " " ++ ", ws' length = " ++ show (length ws') ++ " and upb = " ++ show upb
  let isDimSepVal (VLegn False _ _)     = True
      isDimSepVal (VSep _)              = True
      isDimSepVal (VHyperSep _ _ _)     = True
      isDimSepVal (VAngleSep _)         = True
      isDimSepVal (VCircleSep _ _)      = True
      isDimSepVal (VGeometricSep _ _ _) = True
      isDimSepVal (VBANOp _ _ _)        = True
      isDimSepVal _                     = False
      isBirdSepVal (VHyperSep _ _ _)     = True
      isBirdSepVal (VAngleSep _)         = True
      isBirdSepVal (VCircleSep _ _)      = True
      isBirdSepVal (VGeometricSep _ _ _) = True
      isBirdSepVal (VBANOp _ _ _)        = True
      isBirdSepVal (VSep lvls)           = not (any isDimSepVal lvls)
      isBirdSepVal _                     = False
      isLegnVal (VLegn {})          = True
      isLegnVal (VSep {})           = True
      isLegnVal (VHyperSep {})      = True
      isLegnVal (VAngleSep {})      = True
      isLegnVal (VCircleSep {})     = True
      isLegnVal (VGeometricSep {})  = True
      isLegnVal _                   = False
      hasConsecBirdSeps (v1:v2:rest) = (isBirdSepVal v1 && isBirdSepVal v2) || hasConsecBirdSeps (v2:rest)
      hasConsecBirdSeps _            = False
  if any isDimSepVal ws'
    then do
      case reverse ws' of
        (VInt 2 : sep : _) | isDimSepVal sep ->
          throwLutuError "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
        _ -> pure ()
      let wsFinal = if isDimSepVal (last ws') then ws' ++ [i2] else ws'
          sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsFinal, isLegnVal v]
      when (any (< 2) sepIndices) $
        throwLutuError "In Bowers / Bird Array Notation, a dimensional separator must occur at position 3 or more."
      when (hasConsecBirdSeps wsFinal) $
        throwLutuError "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
        throwLutuError "In BEAF / Bird Array Notation, all terms must be > 0."
      when (last wsFinal == i1) $
        throwLutuError "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
      let arrType = if any isBirdSepVal wsFinal then BAN else BEAF
      pure $ simplify upb (VArNo wsFinal arrType)
    else do
      let isLegnOp (VLegn True _ _) = True
          isLegnOp _                = False
      when (isLegnOp hyperOpLevel && any isXExpr ws') $ do
        when (not (isXExpr (head ws'))) $
          throwLutuError "The 'X' expression must be the first entry in the legion expression."
        when (any isXExpr (tail ws')) $
          throwLutuError "Only the first entry in a legion expression may contain 'X'."
        when (head ws' == VX) $
          throwLutuError "Suboptimal: Using 'X' ('xy') alone in a legion expression is redundant. Use the argument directly instead (e.g. 'pavaly' instead of 'xypaly')."
      let applyListHO items =
            case items of
              []  -> pure $ Right (VList [])
              [x] -> pure $ simplify upb x
              _ | length items >= 7 && hyperOpLevel >= hoExp ->
                  pure $ simplify upb (VChain items [hyperOpLevel])
                | otherwise ->
                  pure $ simplify upb (VHO items hyperOpLevel)
          isNestedList (VList _) = True
          isNestedList _         = False
      case length ws' of
        0 -> pure $ Left "There was nothing to apply.  Blank expression.  Perhaps you stored off an unretrieved variable?"
        1 -> case head ws' of
               VList xs | not (any isNestedList xs) -> applyListHO xs
               VDivSeq fs off cnt | cnt <= 5000     -> applyListHO (divSeqToValues fs off cnt)
               VPrimeSeq off cnt  | cnt <= 5000     -> applyListHO (primeSeqToValues off cnt)
               vSingle                              -> pure $ simplify upb vSingle
        2 | not (isOrdinal (head ws')), isOrdinal (last ws') ->
            pure $ Right $ VFGH (last ws') (head ws')
        _ | any isOrdinal ws' -> do
            let (prefix, ordLikes) = span (not . isOrdinal) ws'
            if null ordLikes
              then pure $ simplify upb (VHO ws' hyperOpLevel)
              else if length ordLikes == 1 && length prefix == 1
              then pure $ Right $ VFGH (head ordLikes) (head prefix)
              else do
                let ordVals = map toOrd ordLikes
                case foldM (combineOrdTwo hyperOpLevel) (head ordVals) (tail ordVals) of
                  Right combOrd ->
                    if null prefix
                    then pure $ Right $ VOrdinal combOrd
                    else if length prefix == 1
                    then pure $ Right $ VFGH (VOrdinal combOrd) (head prefix)
                    else pure $ Right $ VHO (prefix ++ [VOrdinal combOrd]) hyperOpLevel
                  Left err -> pure $ Left err
        _ -> do
          if length ws' >= 7 && hyperOpLevel >= hoExp
            then pure $ simplify upb (VChain ws' [hyperOpLevel])
            else pure $ simplify upb (VHO ws' hyperOpLevel)

applyHOPlus :: Value -> Eval ()
applyHOPlus hyperOpLevel = do
  upb <- getEvalUBPowerOf10
  fr <- getCurrentFrame
  debugState $ "applyHO with " ++ show hyperOpLevel ++ " "
  ws' <- setMissingHyperOpForRanges hyperOpLevel
  let wc = workingSeqCount fr
      ct = length ws' - wc

  case wc of 
    0 -> error "In applyHOPlus, logic error.  There was nothing to apply.  Blank expression.  Perhaps you stored off an unretrieved variable?"
    1 -> procList ct ws' (simplify upb $ last ws')
    _ -> procList ct ws' (simplify upb (VHO (drop ct ws') hyperOpLevel))
  where procList ct wsP simVal = case simVal of
                                   Right sV -> do
                                                 let newWorkingSeq = (take ct wsP) ++ [sV]
                                                 modifyEnv $ \fr -> fr { workingSeq      = newWorkingSeq -- ZZZ does anything else need to be reset?
                                                                       , workingSeqCount = 1
                                                                       , nonSimpleValues = nonSimpleValues fr ++ [sV] }
                                   Left  _  -> pure ()

-----------------------------
evalApplyHO :: Bool -> [Value] -> Eval ()
evalApplyHO concludeSubExprFlag [ho] = do
                                         evalApplyHOImpl ho
                                         when concludeSubExprFlag $ concludeSubexpression []
evalApplyHO _                   s    = throwLutuError $ "Exactly one parameter was expected for evalApplyHO. The length was: " ++ show (length s)

evalSpecificApplyHO :: Value -> [Value] -> Eval ()
evalSpecificApplyHO ho [] = evalApplyHOImpl ho 
evalSpecificApplyHO ho vs = throwLutuError $ "No parameters should have been pulled for operation '" ++ showHO ho ++
                                             "' but there were args supplied: " ++ (intercalate (", ") (map show vs)) ++ ". The length was: " ++ show (length vs)

evalApplyHOImpl :: Value -> Eval ()
evalApplyHOImpl ho = do
  st <- get
  let toks = getTokens st
      tI   = getTokenIndex st
      spcs = tokenSpaces (exprState st) ++ repeat True
  if tI + 1 < length toks && toks !! (tI + 1) == "wO"
    then do
      when (not (spcs !! (tI + 1))) $
        throwLutuError "Morpheme 'wO' (Weak HO) requires a pause (space) before 'wO'."
      addConsumedTokenIndex (tI + 1)
      upb <- getEvalUBPowerOf10
      hoSimp <- simplifyEval ho
      when (isInteger hoSimp && getIntegerValue hoSimp <= 4) $
        throwLutuError $ "Weak HO ('wO') is only defined for HO > 4, got HO = " ++ show (getIntegerValue hoSimp) ++ "."
      when (not (isInteger hoSimp)) $
        throwLutuError $ "Weak HO ('wO') requires an integer hyperoperation level > 4."
      ws' <- setMissingHyperOpForRanges hoSimp
      when (null ws') $
        throwLutuError "There was nothing to apply Weak HO ('wO') to."
      case simplify upb (VWeakHO ws' hoSimp) of
        Right r -> modifyEnv $ \fr -> fr { workingSeq      = [r]
                                         , workingSeqCount = 1
                                         , nonSimpleValues = nonSimpleValues fr ++ [r] }
        Left e  -> throwLutuError e
    else do
      res <- applyHO ho
      debugState $ "evalApplyHOImpl with " ++ show ho ++ " "
      case res of
        Right r ->  modifyEnv $ \fr -> fr { workingSeq         = [r]
                                          , workingSeqCount    = 1
                                          , nonSimpleValues    = nonSimpleValues fr ++ [r] }
        Left e  -> throwLutuError e

----------------------------                       
-- used for specific case in LutuValueMorphemes
processHyperOp :: Integer -> Eval ()
processHyperOp d = do
                     processPendingValue True
                     applyHOPlus (VInt d)

combineOrdTwo :: Value -> Ordinal -> Ordinal -> Either String Ordinal
combineOrdTwo hoLevel a b
  | hoLevel == hoAdd =
      if compare a b == LT
      then Left $ "Suboptimal ordinal addition: '" ++ showOrdinal a ++ " + " ++ showOrdinal b ++ "' is absorbed and resolves to '" ++ showOrdinal b ++ "'. Terms in Cantor Normal Form must be in descending order."
      else Right (OrdAdd a b)
  | hoLevel == hoMult = Right (OrdMul a b)
  | hoLevel == hoTet  = Right (OrdHO hoTet [a, b])
  | hoLevel == hoPent = Right (OrdHO hoPent [a, b])
  | isInteger hoLevel =
      let lvl = getIntegerValue hoLevel
      in if lvl == 4 then Right (OrdHO hoTet [a, b])
         else if lvl == 5 then Right (OrdHO hoPent [a, b])
         else Right (OrdHO (VInt lvl) [a, b])
  | otherwise = Right (OrdHO hoLevel [a, b])

vowelToVal :: Char -> Integer
vowelToVal c = case c of
  'e' -> 1
  'u' -> 2
  'a' -> 3
  'i' -> 4
  'o' -> 5
  'E' -> 6
  'U' -> 7
  'A' -> 8
  'I' -> 9
  'O' -> 10
  'y' -> 0
  'Y' -> 0
  _   -> 0

toOrd :: Value -> Ordinal
toOrd (VOrdinal o) = o
toOrd (VInt n)     = OrdInt n
toOrd (VRng rd)    = case rangeTerminalEnd rd of
                       VInt n -> OrdInt n
                       _      -> OrdInt 0
toOrd (VList (x:_)) = toOrd x
toOrd _            = OrdInt 0

splitTrailingSeq :: [Value] -> ([Value], [Value])
splitTrailingSeq xs =
  let rev = reverse xs
      (afterRev, beforeRev) = break isVList rev
  in (reverse beforeRev, reverse afterRev)
  where
    isVList (VList _) = True
    isVList _         = False

takeFromSeqOrList :: Integer -> Bool -> Bool -> Eval ()
takeFromSeqOrList k fromEnd asList = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case reverse ws of
    [] -> throwLutuError "takeFromSeqOrList: workingSeq is empty."
    (VList xs : prefRev) -> do
      let len = fromIntegral (length xs)
          n = max 0 (len - k)
          terms = if fromEnd then drop (fromIntegral n) xs else take (fromIntegral k) xs
          newItems = if asList then [VList terms] else terms
          resWs = reverse prefRev ++ newItems
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    (d@(VDivSeq _ _ _) : prefRev) -> do
      let terms = if fromEnd then valueTakeLast k d else valueTakeFirst k d
          newItems = if asList then [VList terms] else terms
          resWs = reverse prefRev ++ newItems
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    (p@(VPrimeSeq _ _) : prefRev) -> do
      let terms = if fromEnd then valueTakeLast k p else valueTakeFirst k p
          newItems = if asList then [VList terms] else terms
          resWs = reverse prefRev ++ newItems
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    _ -> do
      let (prefix, seqVals) = splitTrailingSeq ws
          items = if fromEnd then reverse seqVals else seqVals
          terms = takeFromItems k items
          newItems = if asList then [VList terms] else terms
          resWs = prefix ++ newItems
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
  where
    takeFromItems remK _ | remK <= 0 = []
    takeFromItems _ [] = []
    takeFromItems remK (v:vs) = case v of
      VDivSeq fs off cnt ->
        if cnt <= remK
          then let chunk = if fromEnd then valueTakeLast cnt v else valueTakeFirst cnt v
               in if fromEnd then takeFromItems (remK - cnt) vs ++ chunk
                             else chunk ++ takeFromItems (remK - cnt) vs
          else if fromEnd then divSeqToValues fs (off + cnt - remK) remK
                          else divSeqToValues fs off remK
      VPrimeSeq off cnt ->
        if cnt <= remK
          then let chunk = if fromEnd then valueTakeLast cnt v else valueTakeFirst cnt v
               in if fromEnd then takeFromItems (remK - cnt) vs ++ chunk
                             else chunk ++ takeFromItems (remK - cnt) vs
          else if fromEnd then primeSeqToValues (off + cnt - remK) remK
                          else primeSeqToValues off remK
      VRng rd -> case rangeTermCount rd of
        Just cnt | cnt <= remK ->
          let chunk = if fromEnd then rangeTakeLast cnt rd else rangeTakeFirst cnt rd
          in if fromEnd then takeFromItems (remK - cnt) vs ++ chunk
                        else chunk ++ takeFromItems (remK - cnt) vs
        _ ->
          if fromEnd then rangeTakeLast remK rd else rangeTakeFirst remK rd
      VChain bs _ ->
        let cnt = fromIntegral (length bs)
        in if cnt <= remK
             then if fromEnd then takeFromItems (remK - cnt) vs ++ bs
                             else bs ++ takeFromItems (remK - cnt) vs
             else if fromEnd then drop (length bs - fromIntegral remK) bs
                             else take (fromIntegral remK) bs
      _ ->
        if fromEnd then takeFromItems (remK - 1) vs ++ [v]
                   else v : takeFromItems (remK - 1) vs

dropFromSeqOrList :: Integer -> Bool -> Eval ()
dropFromSeqOrList k fromEnd = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case reverse ws of
    [] -> throwLutuError "dropFromSeqOrList: workingSeq is empty."
    (VList xs : prefRev) -> do
      let len = fromIntegral (length xs)
          n = max 0 (len - k)
          terms = if fromEnd then take (fromIntegral n) xs else drop (fromIntegral k) xs
          resWs = reverse prefRev ++ [VList terms]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    (d@(VDivSeq _ _ _) : prefRev) -> do
      let dropped = if fromEnd then valueDropLast k d else valueDropFirst k d
          resWs = reverse prefRev ++ [dropped]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    (p@(VPrimeSeq _ _) : prefRev) -> do
      let dropped = if fromEnd then valueDropLast k p else valueDropFirst k p
          resWs = reverse prefRev ++ [dropped]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
    _ -> do
      let (prefix, seqVals) = splitTrailingSeq ws
          items = if fromEnd then reverse seqVals else seqVals
          dropped = dropFromItems k items
          resSeq = if fromEnd then reverse dropped else dropped
          resWs = prefix ++ resSeq
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs }
  where
    dropFromItems remK xs | remK <= 0 = xs
    dropFromItems _ [] = []
    dropFromItems remK (v:vs) = case v of
      d@(VDivSeq _ _ cnt) ->
        if remK >= cnt then dropFromItems (remK - cnt) vs
        else (if fromEnd then valueDropLast remK d else valueDropFirst remK d) : vs
      p@(VPrimeSeq _ cnt) ->
        if remK >= cnt then dropFromItems (remK - cnt) vs
        else (if fromEnd then valueDropLast remK p else valueDropFirst remK p) : vs
      VRng rd -> case rangeTermCount rd of
        Just cnt | remK >= cnt -> dropFromItems (remK - cnt) vs
        _ -> VRng (if fromEnd then rangeDropLast remK rd else rangeDropFirst remK rd) : vs
      VChain bs hs ->
        let cnt = fromIntegral (length bs)
        in if remK >= cnt
             then dropFromItems (remK - cnt) vs
             else let rI = fromIntegral remK
                      newV = if fromEnd
                               then VChain (take (length bs - rI) bs) (take (max 0 (length hs - rI)) hs)
                               else VChain (drop rI bs) (drop rI hs)
                  in newV : vs
      _ -> dropFromItems (remK - 1) vs

unpackSeqRanges :: [Value] -> [Value]
unpackSeqRanges [] = []
unpackSeqRanges (v:vs) = case v of
  VDivSeq fs off cnt | cnt <= 100000 -> divSeqToValues fs off cnt ++ unpackSeqRanges vs
  VPrimeSeq off cnt  | cnt <= 100000 -> primeSeqToValues off cnt ++ unpackSeqRanges vs
  VRng rd     -> case rangeToValues 5000 rd of
                   Just terms -> terms ++ unpackSeqRanges vs
                   Nothing    -> v : unpackSeqRanges vs
  VList terms -> terms ++ unpackSeqRanges vs
  VChain bs _ -> bs ++ unpackSeqRanges vs
  _           -> v : unpackSeqRanges vs

isOrdinalTokenString :: String -> Bool
isOrdinalTokenString s =
  let sLow = map toLower s
  in (length s >= 2 && take 2 sLow `elem` ["gy", "py", "zy", "ty", "sy"] && (s !! 1 == 'y')) ||
     (length s >= 2 && take 2 sLow == "vy" && (s !! 1 == 'y'))

parseOrdinalPoly :: Ordinal -> [Char] -> Bool -> Ordinal
parseOrdinalPoly base vowels hasSubsequentOrdinal
  | null vowels = base
  | otherwise =
      let coeffs = map vowelToVal vowels
      in case coeffs of
        [c0] ->
          if hasSubsequentOrdinal
          then OrdPoly base [(1, c0)]
          else OrdPoly base [(1, 1), (0, c0)]
        [c1, c0] ->
          if hasSubsequentOrdinal
          then let pairs = if c0 == 0 then [(2, c1)] else [(2, c1), (1, c0)]
               in OrdPoly base pairs
          else let pairs = if c0 == 0 then [(1, c1)] else [(1, c1), (0, c0)]
               in OrdPoly base pairs
        _ ->
          let degOffset = if hasSubsequentOrdinal then 1 else 0
              degs = reverse [degOffset .. degOffset + fromIntegral (length coeffs) - 1]
              pairs = filter (\(_, c) -> c > 0) (zip degs coeffs)
          in OrdPoly base pairs

getRemainingTokens :: Eval [String]
getRemainingTokens = do
  st <- get
  let es = exprState st
      idx = tokenIndex es
      toks = tokens es
  pure (drop (idx + 1) toks)

evalOrdinalOrFGH :: String -> Eval ()
evalOrdinalOrFGH s = do
  processPendingValue True
  case () of
    _ | take 2 s == "fy" -> do
        ws <- workingSeq <$> getEnv id
        if s == "fy"
          then if length ws >= 2
               then do
                 let baseVal = ws !! (length ws - 2)
                     idxVal  = last ws
                 modifyEnv $ \fr -> fr { workingSeq = take (length ws - 2) ws ++ [VFGH idxVal baseVal]
                                       , workingSeqCount = length ws - 1 }
               else throwLutuError "FGH morpheme 'fy' requires an index and a base."
          else do
            let v = s !! 2
                idx = vowelToVal v
            if not (null ws)
              then do
                let baseVal = last ws
                modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VFGH (VInt idx) baseVal]
                                      , workingSeqCount = length ws }
              else throwLutuError "FGH morpheme 'fy<v>' requires a base value."

      | take 2 s == "fY" -> do
          let vowels = drop 2 s
          fs <- getFrameStack <$> get
          remToks <- getRemainingTokens
          let hasSub = any isOrdinalTokenString remToks
          if length fs >= 2
            then do
              rawSubTerms <- workingSeq <$> getEnv id
              let subTerms = unpackSeqRanges rawSubTerms
              when (null subTerms) $ throwLutuError "Empty subexpression for Veblen phi 'fY'."
              let phiArgs = map toOrd subTerms
                  baseOrd = OrdPhi phiArgs
                  polyOrd = parseOrdinalPoly baseOrd vowels hasSub
                  nfs = tail fs
              modify (\stMaster' -> updateFrameStack stMaster' nfs)
              saveOffValue (VOrdinal polyOrd)
            else do
              rawWs <- workingSeq <$> getEnv id
              let isRngOrList (VRng _)  = True
                  isRngOrList (VList _) = True
                  isRngOrList _         = False
                  (mBase, rawArgs) = case rawWs of
                    (b : rest@(_:_)) | not (isRngOrList b) && any isRngOrList rest -> (Just b, rest)
                    _ | length rawWs >= 3 && not (any isRngOrList rawWs) -> (Just (head rawWs), tail rawWs)
                    _ -> (Nothing, rawWs)
                  ws = unpackSeqRanges rawArgs
              case mBase of
                Just baseVal -> do
                  when (null ws) $ throwLutuError "Veblen phi function 'fY' requires parameters."
                  let phiArgs = map toOrd ws
                      baseOrd = OrdPhi phiArgs
                      polyOrd = parseOrdinalPoly baseOrd vowels hasSub
                  modifyEnv $ \fr -> fr { workingSeq = [baseVal, VOrdinal polyOrd]
                                        , workingSeqCount = 2
                                        , nonSimpleValues = nonSimpleValues fr ++ [VOrdinal polyOrd] }
                Nothing -> do
                  when (length ws < 2) $ throwLutuError "Veblen phi function 'fY' requires at least 2 parameters."
                  let phiArgs = map toOrd ws
                      baseOrd = OrdPhi phiArgs
                      polyOrd = parseOrdinalPoly baseOrd vowels hasSub
                  modifyEnv $ \fr -> fr { workingSeq = [VOrdinal polyOrd]
                                        , workingSeqCount = 1
                                        , nonSimpleValues = nonSimpleValues fr ++ [VOrdinal polyOrd] }

      | otherwise -> do
      let c = toLower (head s)
          vowels = drop 2 s
      remToks <- getRemainingTokens
      let hasSub = any isOrdinalTokenString remToks
      fr <- getEnv id
      baseOrd <- case c of
        'g' -> pure OrdOmega
        'p' -> pure OrdEpsilon0
        'z' -> pure OrdZeta0
        't' -> pure OrdEta0
        's' -> pure OrdGamma0
        'v' -> do
          let prevOrds = [o | VOrdinal o <- reverse (nonSimpleValues fr)]
          case prevOrds of
            (o:_) -> pure (getBaseOrd o)
            _     -> pure OrdOmega
        _   -> throwLutuError $ "Unknown ordinal consonant: '" ++ [c] ++ "'."
      let polyOrd = parseOrdinalPoly baseOrd vowels hasSub
      saveOffValue (VOrdinal polyOrd)
  where
    getBaseOrd (OrdPoly b _) = b
    getBaseOrd o             = o

evalOrdinalHO :: Value -> Eval ()
evalOrdinalHO hoLevel = do
  processPendingValue True
  fr <- getEnv id
  let ws = workingSeq fr
      (prefix, ordLikes) = span (not . isOrdinal) ws
  if null ordLikes
    then pure ()
    else if length ordLikes == 1 && length prefix == 1 && isOrdinal (head ordLikes)
    then pure ()
    else do
      let ordVals = map toOrd ordLikes
      case foldM (combineOrdTwo hoLevel) (head ordVals) (tail ordVals) of
        Right combOrd ->
          modifyEnv $ \fr' -> fr' { workingSeq = prefix ++ [VOrdinal combOrd]
                                  , workingSeqCount = length prefix + 1
                                  , nonSimpleValues = nonSimpleValues fr' ++ [VOrdinal combOrd] }
        Left err -> throwLutuError err

isEvenNumberOfDigits :: Eval Bool 
isEvenNumberOfDigits = do
  st <- getEnv id
  let cd = combineDigits st
  debugState "Is Even Number ..."
  pure ( if (mod (length cd) 2 == 1) then False else True )

endsInVowel :: String -> Bool
endsInVowel m = isVowel $ last m

consecTruncations :: Eval Bool
consecTruncations = do
  lMeV <- didLastMorphemeEndInVowel
  cMeV <- didCurrMorphemeEndInVowel
  pure $ not lMeV && not cMeV

hasSpaceBeforeToken :: Eval Bool
hasSpaceBeforeToken = do
  idx <- gets (tokenIndex . exprState)
  spaces <- gets (tokenSpaces . exprState)
  pure (idx >= 0 && idx < length spaces && (spaces !! idx))

consecConsonants :: Eval Bool
consecConsonants = do
  hasSpaceBefore <- hasSpaceBeforeToken
  if hasSpaceBefore
    then pure False
    else do
      cM <- getActualCurrMorpheme
      lM <- getActualLastMorpheme
      pure (case lM of 
              Nothing -> False
              Just m  -> case (m, cM) of
                           ([], _) -> False
                           (_, []) -> False
                           _ -> if varBorderCheck m cM
                                then toLower (last m) == toLower (head cM)
                                else toLower (head m) == toLower (head cM)
           )

incrementTokenIndex :: Eval ()
incrementTokenIndex = do
                        stMaster <- get
                        let tokIdx = getTokenIndex stMaster
                            tokens = getTokens stMaster
                        if tokIdx + 1 < length tokens
                        then modify (\stMaster' -> updateTokenIndex stMaster' (tokIdx + 1))
                        else pure ()

setAdjCurrMorpheme :: Eval ()
setAdjCurrMorpheme = do
                       stMaster <- get 
                       aCM <- getAdjCurrMorpheme
                       let eS  = exprState stMaster
                           eS' = updateAdjTokensInner eS aCM
                       modify (\stMaster' -> stMaster' { exprState = eS' })

getAdjCurrMorpheme :: Eval String
getAdjCurrMorpheme = do
                       cM <- getActualCurrMorpheme
                       if isAltCons (head cM)
                         then do                         
                               lM <- getActualLastMorpheme
                               pure (case lM of         
                                       Nothing  -> cM             
                                       Just m | isCVC m && varBorderCheck m cM ->
                                                  (newFirstChar (last m) (head cM)) : (tail cM)
                                              | otherwise ->
                                                  (newFirstChar (head m) (head cM)) : (tail cM)
                                    )                     
                         else pure cM  

newFirstChar :: Char -> Char -> Char
newFirstChar prevC currC = if (isUpper currC) then upC else (toLower upC) -- preserves the upper/lower case in actually current morpheme
                           where upC = toUpper prevC

getActualCurrMorpheme :: Eval String
getActualCurrMorpheme = do
                          stMaster <- get
                          let m = (getTokens stMaster) !! (getTokenIndex stMaster)
                          pure m

getActualLastMorpheme :: Eval (Maybe String)
getActualLastMorpheme = do
                          stMaster <- get
                          let tI = getTokenIndex stMaster -1
                          pure $ if tI == badIndex then Nothing else Just $ (getTokens stMaster) !! tI

getCurrMorpheme :: Eval String
getCurrMorpheme = do
                    stMaster <- get
                    let tI = getTokenIndex stMaster
                        tA = getTokensAdj stMaster
                    -- pure $ tA !! tI
                    if tI >= (length tA) 
                    then throwLutuError $ "In getCurrMorpheme, index requested: " ++ show tI ++ " was beyond the end of the adjusted tokens"
                    else pure $ tA !! tI

getLastMorpheme :: Eval (Maybe String)
getLastMorpheme = getEarlierAdjMorpheme 1

getEarlierAdjMorpheme :: Int -> Eval (Maybe String)
getEarlierAdjMorpheme p = do -- add check for value
                            stMaster <- get
                            let tI = getTokenIndex stMaster - p 
                            pure $ if tI < 0 then Nothing else Just $ (getTokensAdj stMaster) !! tI 

didLastMorphemeEndInVowel :: Eval Bool
didLastMorphemeEndInVowel =  maybe False endsInVowel <$> getActualLastMorpheme

didCurrMorphemeEndInVowel :: Eval Bool
didCurrMorphemeEndInVowel = endsInVowel <$> getActualCurrMorpheme

setNumericCombineMode :: NumericCombineMode -> Eval ()
setNumericCombineMode ncm = modifyEnv (\fr -> fr { numericCombineMode = ncm })

getNumericCombineMode :: Eval NumericCombineMode
getNumericCombineMode = do
                          st <- getEnv id
                          pure $ numericCombineMode st

setExplicitlyCombined :: Bool -> Eval ()
setExplicitlyCombined f = modifyEnv (\fr -> fr { explicitlyCombined = f })
----------------------------------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------------
getCoreUsage :: EvalFrame -> Int
getCoreUsage st = adjLen (combineDigits st) + sum (map pairCost (coeffPowerDgtPairs st))
                  where 
                    adjLen xs = max (length xs - 1) 0
                    pairCost (c,p) = adjLen c + length p

computePendingValue :: Bool -> Eval ()
computePendingValue mandatoryFlag = do
  upb <- getEvalUBPowerOf10
  st <- getEnv id
  debugState "Compute Pending Value"
  if null (coeffPowerDgtPairs st) && null (combineDigits st) -- && not (null $ workingSeq st) -- nothing to append
  then pure ()
  else do
         let usage = getCoreUsage st
         nb <- getIdentifier numericBaseVarName usage
         pt <- getIdentifier polyTermsHOVarName usage -- addition by default (x + 3)
         ps <- getIdentifier polySlotHOVarName usage  -- exponentiation by default (For instance x^3)
         pc <- getIdentifier polyCoeffHOVarName usage -- multiplication by default (For instance 2 * x^2)
        
         when (isZero pt || isZero ps || isZero pc || (isInteger nb && getIntegerValue nb < 2)) 
           (throwLutuError $ "The hyperoperations for a (digit-building) polynomial must all be > 0 and the numeric base must be > 1.\n\t" ++
                           "(termsHO = " ++ show pt ++ ", slotHO = " ++ show ps ++ ", coeffHO = " ++ show pc ++ ", numericBase = " ++ show nb ++ ")")
         case buildNumberFromDigits upb (coeffPowerDgtPairs st) (combineDigits st) nb (pt, ps, pc) of
           Right v -> saveOffValue v
           Left e  -> if mandatoryFlag == True then throwLutuError e else pure ()

--  This is the gatekeeper function if there are multiple pending numbers
processPendingValue :: Bool -> Eval ()
processPendingValue mandatoryFlag = do
  debugState $ "Process Pending State Pre-Compute. Mandatory Flag = " ++ show mandatoryFlag
  computePendingValue mandatoryFlag
  debugState "Processing Pending State Post-Compute, Pre-Resets"
  modifyEnv $ \fr -> fr { explicitlyCombined = False
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        , numericCombineMode = if numericCombineMode fr == DoNotCombine then DoNotCombine else Combine
                        }
  debugState "Process Pending State At The End"

----------------------------------------------------------------------------------------------------------
-- Process any pending value, then update pending state with a new integer
----------------------------------------------------------------------------------------------------------
processValue :: Integer -> Bool -> Eval ()
processValue n startFlag = do
  -- finalize pending value only if startFlag is True

  when startFlag (processPendingValue False) -- finalize pending value only if startFlag is True
   -- now update the pending state with the new integer

  st <- getEnv id
  let cd     = combineDigits st
      lcd    = length cd
      aPC    = addlPosArgs st
      newAPC = if lcd == 2 || (lcd > 3 && mod lcd 2 == 1) then (aPC + 1) else aPC
      ws     = workingSeq st
   
  cM  <- getCurrMorpheme
  lM  <- getLastMorpheme
  let lMJ = fromMaybe "" lM -- realistically the blank string doesn't matter as we only need this when a digit has been truncated.  So, it would never be blank

  case () of
    _ | startFlag, isTruncatedDigitMorpheme cM, n == 0, length ws >= 2, not (isValueMorpheme lMJ)
                  -> evalSpecificApplyHO hoDiv ws
      | startFlag, isTruncatedDigitMorpheme cM, not (null ws), isIncompleteRange (last ws) 
                  -> do
                       _ <- setMissingHyperOpForRanges (VInt n) -- processed as hyperOp and it is absorbed into any incomplete ranges
                       pure ()
      | otherwise -> modifyEnv $ \fr -> fr { combineDigits = cd ++ [n]
                                           , addlPosArgs = newAPC }

-- ZZZ: Move or zap all of this stuff
-- change this so that it saves possible breaks in the code.  Could it be 2^n combinations?
-- Determine where the issues occurred. Check back to the beginning of the frame if you have an error in that frame.
-- But does inserting that break in the previous 

-- GOOD: means valid and optimal
-- In my frame which begins at index fI run once and I note that there is a mt2d (more than 2 digit) situation at index = i
-- If I execute an arity check, that goes back to index g, can I remove index i.
-- lanmantanpanca is 86 (HO: 3646) 56
-- lankomantanpanca is INVALID (only two arguments)
-- lankomankotanpanca is VALID and now returns the correct optimization: lanmantanpanca
-- lanvomankotanpanca is VALID and now returns the correct optimization: lanmantanpanca 
-- lankomankotankopanca is VALID and  should resolve to lanmantanpanca but incorrectly resolves to: lankomantankopanca (but does have the correct expression)
-- I need a -ko count.
-- lanwomantanpanca is GOOD : 86 (HO: 46) 56 (HO: 46) but has BAD opt
-- lanmanwotanpanca is GOOD : 8656 (HO: 46) 34 but has BAD opt: lanmantankopanca (does have the correct expresssion though)
-- pavTampafnachOmac is GOOD but unoptimized  44 ↑↑↑ (35 ↑↑↑↑ 40
-- Allowing consecutive truncations for digit building
-- pasd
-- past
-- pasp
-- pasm
-- pasn
-- pasj
-- pasl
-- pasb
-- pasv

-- pads
-- padv
-- padt No
-- padp
-- padm
-- padn
-- padj
-- padl
-- padb
-- padf

-- pats
-- patd (very hard)
-- patv
-- patp
-- patm
-- patn
-- patj
-- patl
-- patb 

-- laps
-- lapd
-- lapt
-- lapv
-- lapm
-- lapn, lapb

----------------------------------------------------------------------------------------------------------
-- We are in digit combining mode.  Either we're signalling we don't want a hyper operation (labAv) or it's not a valid parse
----------------------------------------------------------------------------------------------------------
processConnectiveDigit :: Integer -> Eval () -- ZZZ How do I process lapatnAm as 8 ^ 4365 instead of 8 ^ 43 ^ 65.  This would be more consistent
processConnectiveDigit d =  do
  st <- getEnv id
  let ncs  = numericCombineMode st
      poc  = combineOnlyToPairs st
      wcgz = workingSeqCount st > 0
      lws  = length $ workingSeq st
      flg  = null (combineDigits st) && wcgz 
      ln   = length $ combineDigits st
      pFlg = not (null (coeffPowerDgtPairs st)) && (mod (length $ snd $ last $ coeffPowerDgtPairs st) 2 == 1)
  case () of
    _ | poc, dcm ncs         -- lawobantAm for instance (not ideal example)
                             -> processValue d True
      | not poc, ln == 1, ncs == Combine 
                             -> processValue d True 
      | ncs == DigitCombining, wcgz || (ln > 0 && lws > 0), mod ln 2 == 0
                             -> processValue d False
      | (validCombineMode ncs == flg) || (ncs == PowerCombining && not flg && pFlg)
                             -> processValue d True
      | validCombineMode ncs -> throwLutuError ( "In processConnectiveDigit for digit = " ++ show d ++ ", in combineMode " ++ show ncs       
                                                 ++ ", it's required that there is already a value in the sequence and that combine digits is empty. Combine Digits: "
                                                 ++ (intercalate ", " $ map show (combineDigits st)) ++ ". WCT = " ++ show (workingSeqCount st) )
      | otherwise            -> throwLutuError ( "In processConnectiveDigit for digit = " ++ show d ++ ", in combineMode " ++ show ncs
                                                 ++ ", it's required that no digits are pending and that there is already a value in the sequence. Combine Digits: "
                                                 ++ (intercalate ", " $ map show (combineDigits st)) ++ ". WCT = " ++ show (workingSeqCount st) )
  where validCombineMode m = m == Combine || m == PowerCombining
        dcm              m = m == Combine || m == DigitCombining

-----------------------------------------------------
-- Promote digit value to be a coefficient for a power
-----------------------------------------------------
processNewPower :: Integer -> Bool -> Eval ()
processNewPower e startFlag = do
  when startFlag (processPendingValue False)
  modifyEnv $ \fr -> fr { coeffPowerDgtPairs = [ ([1], [e]) ] } -- use a sentinel value? ZZZ like -1

-----------------------------------------------------
-- Append a digit for to the exponent
-----------------------------------------------------
processPowerExponent :: Integer -> Bool -> Eval ()
processPowerExponent e truncateFlag = do
  st <- getEnv id
  let ncs        = numericCombineMode st
      newPair    = getAugmentedExponentPair (last $ coeffPowerDgtPairs st) e
      parseError = throwLutuError $ "In processPowerExponent with simple value = '" ++ show e ++ "' and numericCombineMode = " ++ show ncs
                              ++ ", consecutive morphemes processed with truncateFlag = " ++ show truncateFlag ++ ". If not truncated, use a PowerPrefix morpheme instead"
  dewov <- didLastMorphemeEndInVowel -- ZZZ: This logic is obsolete.
  deiv  <- didLastMorphemeEndInVowel
  if dewov && deiv == truncateFlag 
  then parseError
  else do 
         let cpdp = coeffPowerDgtPairs st
         debugState "Process Power Exponent"
         when (null cpdp) (throwLutuError "In processPowerExponent, coeffPowerDgtPairs expected to have non-zero length")
         modifyEnv $ \fr -> fr { coeffPowerDgtPairs = (init $ coeffPowerDgtPairs fr) ++ [newPair] } -- effectively replace it

  where getAugmentedExponentPair (coeffDigits, exponentDigits) expoDigit = (coeffDigits, exponentDigits ++ [expoDigit])

-----------------------------------------------------
-- Promote digit value to be a coefficient for a power
-----------------------------------------------------
processConnectivePower :: Integer -> Bool -> Eval ()
processConnectivePower e noCoeffFlag = do
  st <- getEnv id
  let cd = combineDigits st
  when (not noCoeffFlag && length cd == 1 && head cd == 1) (throwLutuError $ "In processConnectivePower, the coefficient was specified to be exactly one which should be omitted")
  let digitsToBePromoted = if (noCoeffFlag) then [1] else cd
  modifyEnv $ \fr -> fr { combineDigits = []
                        , coeffPowerDgtPairs = (coeffPowerDgtPairs fr) ++ [ (digitsToBePromoted, [e]) ] }

----------------------------------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------------
getNextVar :: Char -> Char
getNextVar c = case M.lookup c varNextMap of
              Just d -> d
              Nothing -> error $ "Logic error: Could not find subsequent var name to: " ++ show c

isUserVar :: Char -> Bool
isUserVar c = c /= toUpper c

currentNextVar :: EvalState -> (Char, Int)
currentNextVar stMaster = do
  let fd = length $ getFrameStack stMaster
      nv = getNextExpectedVar stMaster

  case nv of
    []      -> ('a', fd)   -- safe default
    (x : _) -> x

updateNextVar :: (Char, Int) -> Eval ()
updateNextVar nv = do
  stMaster <- get
  case getNextExpectedVar stMaster of
    []      -> modify (\stMaster' -> updateNextExpectedVar stMaster' [nv] )
    (_:xs)  -> modify (\stMaster' -> updateNextExpectedVar stMaster' (nv : xs) )

setIdentifier :: Char -> Value -> Eval ()
setIdentifier c v = do
  stMaster <- get

  let cnv      = currentNextVar stMaster
      depth    = length $ getFrameStack stMaster
      mp       = getBindings (exprState stMaster)
      stack    = M.findWithDefault [] c mp
      nV       = fst cnv
      top      = head stack
      newEntry = BindingEntry v 0 depth

  when (isUserVar c && c /= nV && M.notMember c mp) (throwLutuError $ "Variables must be created in order. Expected: " ++ show nV)

  when (not (null stack) && beDepth top == depth && beUsed top < 2) (throwLutuError "Variable overwritten before being used twice.")

  when (not (null stack) && beDepth top > depth) (error $  "Logic error: Depth of new variable " ++ show c ++ ": " ++ show depth ++ ",  should never be < last setting: " ++ show (beDepth top))

  let newMap = case stack of
                 (t:ts) | beDepth t == depth -> M.insert c (newEntry:ts) mp
                 _                           -> M.insert c (newEntry:stack) mp

  if isUserVar c && null stack
  then updateNextVar (getNextVar c, depth)
  else pure ()

  modify (\stMaster' -> updateBindings stMaster' newMap) 

-- Load into the state (and set as used)
loadNonSimpleValue :: Int -> [Value] -> Eval ()
loadNonSimpleValue index [] = do
                                st <- getEnv id
                                let lea  = lambdaElementArgs st
                                    nsvs = nonSimpleValues st
                                    rIdx = length nsvs - index
                                    ncm  = numericCombineMode st
                                    unwrapV v = case v of
                                                  VChain bs _ -> VList bs
                                                  other       -> other
                                    pushVal val' =
                                      modifyEnv (\fr -> fr { numericCombineMode = if ncm == DoNotCombine then ncm else Combine
                                                           , workingSeq = workingSeq fr ++ [val']
                                                           , workingSeqCount = workingSeqCount fr + 1 })
                                if index >= 1 && index <= length lea
                                then pushVal (unwrapV (lea !! (index - 1)))
                                else if rIdx >= 0 && rIdx < length nsvs
                                then pushVal (unwrapV (nsvs !! rIdx))
                                else throwLutuError $ "The non-simple value going " ++ show index ++ " back was too far back in its history. Length = " ++ show (length nsvs)
loadNonSimpleValue _     p  = error $ "Logic Error: Arity issues when calling loadNonSimpleValue. Zero entries expected but " ++ show (length p) ++ " passed."

loadNthNonSimpleValue :: [Value] -> Eval ()
loadNthNonSimpleValue (v:vs) = case v of
                                 VInt i -> if i > 1000000 || i < 1
                                           then throwLutuError $ "Bad index of: " ++ show i ++ " passed to loadNthNonSimpleValue.  Must be between 1 and 1000000"
                                           else loadNonSimpleValue (fromInteger i') vs
                                           where i' = i + 1
                                 x      -> throwLutuError $ "Non-int (" ++ show x ++ ") passed as an index for loadNthNonSimpleValue."
loadNthNonSimpleValue p      = error $ "Logic Error: Arity issues when calling loadNthNonSimpleValue. One entry expected but " ++ show (length p) ++ " passed."

loadSortBValue :: Int -> [Value] -> Eval ()
loadSortBValue index [] = do
  st <- getEnv id
  let ncm = numericCombineMode st
      unwrapV v = case v of
                    VChain bs _ -> VList bs
                    other       -> other
  case lambdaSortElementBArgs st of
    Nothing ->
      throwLutuError "Sorting referent ('ray'/'ruy'/'riy'/'roy') is only valid inside a sorting context ('kU'/'nU')."
    Just bs ->
      if index >= 1 && index <= length bs
        then
          let val' = unwrapV (bs !! (index - 1))
          in modifyEnv (\fr -> fr { numericCombineMode = if ncm == DoNotCombine then ncm else Combine
                                  , workingSeq = workingSeq fr ++ [val']
                                  , workingSeqCount = workingSeqCount fr + 1 })
        else
          throwLutuError $ "Sorting referent index " ++ show index ++ " is out of range for element of length " ++ show (length bs) ++ "."
loadSortBValue _ p = error $ "Logic Error: Arity issues when calling loadSortBValue. Zero entries expected but " ++ show (length p) ++ " passed."

loadNthSortBValue :: [Value] -> Eval ()
loadNthSortBValue (v:vs) = case v of
                             VInt i -> if i > 1000000 || i < 1
                                       then throwLutuError $ "Bad index of: " ++ show i ++ " passed to loadNthSortBValue. Must be between 1 and 1000000"
                                       else loadSortBValue (fromInteger (i + 1)) vs
                             x      -> throwLutuError $ "Non-int (" ++ show x ++ ") passed as an index for loadNthSortBValue."
loadNthSortBValue p      = error $ "Logic Error: Arity issues when calling loadNthSortBValue. One entry expected but " ++ show (length p) ++ " passed."

loadHOReferent :: Int -> [Value] -> Eval ()
loadHOReferent index [] = do
  processPendingValue True
  stMaster <- get
  let frames = getFrameStack stMaster
      ws = case [w | fr <- frames, let w = workingSeq fr, not (null w)] of
             (w:_) -> w
             []    -> []
      ncm = case frames of
              (fr:_) -> numericCombineMode fr
              []     -> Combine
      rIdx = length ws - index
  if rIdx >= 0 && rIdx < length ws
  then modifyEnv (\fr -> fr { numericCombineMode = if ncm == DoNotCombine then ncm else Combine
                            , workingSeq = workingSeq fr ++ [ws !! rIdx]
                            , workingSeqCount = workingSeqCount fr + 1 })
  else throwLutuError $ "Hyperoperator referent (za/zu/ze) going " ++ show index ++ " back was not found in sequence."
loadHOReferent _ p = error $ "Logic Error: Arity issues when calling loadHOReferent. Zero entries expected but " ++ show (length p) ++ " passed."

loadNthHOReferent :: [Value] -> Eval ()
loadNthHOReferent (v:vs) = case v of
  VInt i -> if i > 1000000 || i < 1
            then throwLutuError $ "Bad index of: " ++ show i ++ " passed to loadNthHOReferent. Must be between 1 and 1000000"
            else loadHOReferent (fromInteger (i + 1)) vs
  x      -> throwLutuError $ "Non-int (" ++ show x ++ ") passed as an index for loadNthHOReferent."
loadNthHOReferent p = error $ "Logic Error: Arity issues when calling loadNthHOReferent. One entry expected but " ++ show (length p) ++ " passed."

loadDefaultIdentifier :: [Value] -> Eval ()
loadDefaultIdentifier vs = loadIdentifier dfltVarName vs
 
loadIdentifier :: Char -> [Value] -> Eval ()
loadIdentifier c vs@(_:_) = error $ "Logic error in loadIdentifier (varName = " ++ show c ++ "). It should be passed no values but was passed " ++ show (length vs)
loadIdentifier c []       = do
  stMaster <- get 
  let oldBindings = getBindings (exprState stMaster)
  case M.lookup c oldBindings of
    Just (top:rest) -> do
                         let top'         = top { beUsed = beUsed top + 1 }
                             newBindings  = M.insert c (top':rest) oldBindings
                         modify (\stMaster' -> updateBindings stMaster' newBindings)
                         modifyEnv (\fr -> fr { workingSeq = workingSeq fr ++ [beValue top]
                                              , workingSeqCount = workingSeqCount fr + 1 
                                              , nonSimpleValues = nonSimpleValues fr ++ [beValue top] })
    _               -> throwLutuError $ "Load: " ++ 
                                    (if c == dfltVarName 
                                     then "Default Identifier" 
                                     else "Identifier: " ++ show c
                                    ) ++ " was not set before accessed."
 
------------------------------------------
setDefaultIdentifier :: [Value] -> Eval ()
setDefaultIdentifier xs = setInternalIdentifier "Default Var" dfltVarName xs

setNumericBaseToDefault :: [Value] -> Eval ()
setNumericBaseToDefault vs = setInternalIdentifier "Default Base" numericBaseVarName (defaultNumericBase:vs)

setInternalIdentifier :: String -> Char -> [Value] -> Eval ()
setInternalIdentifier label varName [x] = do
                                            case M.lookup varName varMinimumMap of
                                              Just v | x < v -> throwLutuError $ "Attempt to set variable: " ++ show varName ++ " (" ++ label ++ ") to " ++ show x ++ 
                                                                                 " which is less than its minimum allowed value: " ++ show v
                                              _              -> pure ()

                                            when (varName == defaultHOLevelVarName) $ do 
                                              currentHyperOp <- getIdentifier defaultHOLevelVarName 1
                                              debugState $ "Checking to fix any ranges with current HO level: " ++ show currentHyperOp ++ " before changing it."
                                              void $ setMissingHyperOpForRanges currentHyperOp

                                            debugState $ "Setting Internal Identifier: " ++ label ++ " (var name = " ++ show varName
                                            setIdentifier varName x
setInternalIdentifier label varName xs  = throwLutuError $ "Logic error when setting " ++ label ++ " variable " ++ show varName ++ ". Exactly one parameter expected, got: " ++ show xs 
                                         
setDigitCombineMode :: Bool -> [Value] -> Eval ()
setDigitCombineMode _    (x:xs) = error $ "Logic error in setDigitCombineMode.  One param plus a null list were expected but the list was: " ++ show (x:xs)
setDigitCombineMode flag _      = do
                                    st <- getEnv id
                                    let newCombineMode = if flag == True then Combine else DoNotCombine
                                    let oldCombineMode = if numericCombineMode st == DoNotCombine then DoNotCombine else Combine 
                                    case (newCombineMode, oldCombineMode) of
                                      (Combine,      Combine)      -> throwLutuError "Change requested to switch on combine digits mode but it was already in that mode"
                                      (DoNotCombine, DoNotCombine) -> throwLutuError "Change requested to switch off combine digits mode but it was already in that mode"
                                      (nM,           _)            -> do
                                                                        processPendingValue True
                                                                        modifyEnv (\fr -> fr { numericCombineMode = nM })

postMorphemeFunctionProcessing :: Eval ()
postMorphemeFunctionProcessing = do
                                   isLast <- atFinalToken
                                   if isLast
                                   then pure ()
                                   else do
                                          st <- getEnv id
                                          let ncm = if numericCombineMode st == DoNotCombine then DoNotCombine else Combine -- reset the mode
                                          modifyEnv (\fr -> fr { numericCombineMode = ncm})

-- specific for master state ----------------
-- this step is run at the end
-- this step is run at the end
finalSimplifyAndVerify :: (Int -> String -> Eval (Result Value)) -> Result Value -> Eval (Result Value)
finalSimplifyAndVerify roundTripEval rv = case rv of
                                            Left _  -> pure rv
                                            Right _ -> verifyValidity roundTripEval rv

inWebMode :: Eval Bool 
inWebMode = do
  stMaster <- get
  let flg = webMode stMaster
  pure flg
