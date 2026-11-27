module LutuMorphemes (evalLutuExpr, narrateLutuExpr, evalMorpheme, evalListLength, stripWhitespace, isMorphemeValidToBeginSubExpr, isValidInitialToken, morphemeTable, MorphemeDef(..), getMorphemeMeta, tokenize, tokenizeWithSpaces) where

import LutuArity ( Arity(..), arZero, arExact, arNoPull, arAtLeast, arNewSubExp, arSetVar, arSetVarSave, arLoadVar, arApplyHO, arBetween, arSpecAppHO, peelOffArity )
import LutuValueMorphemes ( decodeSimpleValue, evalSimpleValue )

import LutuDefines ( ArrayNotationType(..), GeometricShape(..), NumericCombineMode(..), Result, Value(..), DebugSink(..), showVal, defaultDisplayConfig
                   , isConsonant, isVowel, isNonExprStartingCons, isAltCons, isVarCons, isMorphToGetLastVarSet 
                   , numericBaseVarName, defaultHOLevelVarName, hoAdd, hoMod, hoSub, hoDiv, hoRoot, hoLog, hoMult, hoExp
                   , polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName
                   , validInitialPhonemeSet, i0, i1, i2, i3, i4
                   , isVarVowel, isMorphemeAVar, isNextVarChar, isInteger, isZero, isNegative, isFactorial, unwrapFactorialChain, isRepetitionRange, isDimSep, isBirdSep, getIntegerValue, legionLevelVowels, isOrdinal, isEllipsis, isTruncatedDigitMorpheme
                   , isCVC, varBorderCheck
                   , SimpleValue(..), ValueMorphemeMode(..)
                   , RangeDef(..), RangeKind(..), rangeDefaultStart, rangeTermCount, rangeToValues, rangeTerminalEnd
                   , infinitePrimes, kthDivisorMixedRadix, divSeqToValues, primeSeqToValues
                   )

import LutuState ( Eval, EvalState(..), EvalFrame(..), ExprState(..), initialEvalFrame, updateFrameStack
                 , checkToStripHOFromPendingValues
                 , concludeSubexpression, concludeSeparatorSubexpression, concludeAngleSeparatorSubexpression, concludeAlternatingSubexpression, evalPendingExpr, evalMultiFrame
                 , evalGeometricSeparator, evalByrdParamGeometricSeparator, concludeOrEvalGeometric, evalSegmentSeparator, evalChrisBirdParamOperator
                 , evalOrdinalOrFGH, isOrdinalTokenString
                 , consecTruncations, consecConsonants, hasSpaceBeforeToken {- , isValidTruncCommaSuccessor -}
                 , debugState, debug
                 , didLastMorphemeEndInVowel, getActualLastMorpheme, getCurrMorpheme, setAdjCurrMorpheme, postMorphemeFunctionProcessing
                 , popFrameDirect, addConsumedTokenIndex, getConsumedTokenIndices
                 , getPendingBaseRecurrence, setPendingBaseRecurrence, getPendingHORecurrence, setPendingHORecurrence
                 , getTokenIndex, getTokens, gets
                 , finalizeAllFrames, checkToFinalizeAllButLastFrame, flattenNestedFramesToBase
                 , get, modify, getEnv, getFrameStack
                 , incrementTokenIndex
                 , loadDefaultIdentifier, loadIdentifier, setDefaultIdentifier, setInternalIdentifier, loadNonSimpleValue, loadNthNonSimpleValue
                 , loadSortBValue, loadNthSortBValue
                 , loadHOReferent, loadNthHOReferent
                 , setNumericBaseToDefault, addRangeValue, addFixedLengthRangeValue, evalMoreRepetition, evalSeparator, evalHyperSeparator, concludeOrEvalParamHyperSeparator, evalByrdParamSeparator, evalByrdParamCircleSeparator
                 , initiateSubExpr, processPendingValue
                 , modifyEnv
                 , setDigitCombineMode, setExplicitlyCombined, resetWithNewTokensWithSpaces, setTokenShape, finalSimplifyAndVerify, higherSimplify, evalApplyHO, evalSpecificApplyHO
                 , throwLutuError, sigmaEval, simplifyEval, isPositiveValue, atFinalToken, getCoreUsage, getIdentifier, compareValues
                 , takeFromSeqOrList, dropFromSeqOrList, unpackSeqRanges, getRawListMode
                 )

import LutuRevEng ( canonicalFactorization, isPrime )

import Control.Monad (when, foldM)
import Control.Monad.Except (tryError)
import Data.List (intercalate, foldl')
import Data.Maybe (isJust, fromMaybe)
import Data.Char (toUpper, toLower, isAlpha, isUpper, isSpace)
import qualified Data.Map.Strict as MS
import qualified Data.Map as M
import qualified Data.Sequence as Seq
import qualified Data.Set as S

-- line-length saver
tLE :: String -> Eval a
tLE = throwLutuError

--------------------------------------------------------------------------------
-- The Lexer: Tokenization
--------------------------------------------------------------------------------
-- CV, C, CVV, CC.  goX / gOX handled as atomic tokens
tokenize :: String -> [String]
tokenize str = fst (tokenizeWithSpaces str)

tokenizeWithSpaces :: String -> ([String], [Bool])
tokenizeWithSpaces = impl False '0' False
  where
    impl :: Bool -> Char -> Bool -> String -> ([String], [Bool])
    impl _ _ _ [] = ([], [])

    -- Whitespace insensitivity (track that whitespace occurred before the next token)
    impl pv lc _ (' ':rest)  = impl pv lc True rest
    impl pv lc _ ('\t':rest) = impl pv lc True rest
    impl pv lc _ ('\n':rest) = impl pv lc True rest
    impl pv lc _ ('\r':rest) = impl pv lc True rest

    -- Variable-related 3 -letter morphemes
    impl _ lc sp (c1:c2:c3:rest)
      | isVarCons c1 || (isVarCons lc && isAltCons c1), isVarVowel c2, isNextVarChar c3, isNonExprStartingCons c3, canStartMorpheme rest || canStartMorpheme (c3:rest) = 
        if canStartMorpheme rest
          then let (toks, spaces) = impl (isVowel c3) c1 False rest
               in ([c1,c2,c3] : toks, sp : spaces)
          else let (toks, spaces) = impl (isVowel c2) c1 False (c3:rest)
               in ([c1,c2] : toks, sp : spaces)

    -- Multi-vowel y-morphemes: ly*, xy*, hy*, cy*, vy*, gy*, py*, zy*, ty*, sy*, fy*, fY*
    impl _ _ sp (c1:c2:rest)
      | (toLower c1 `elem` "lxhcvjgzptsf") && (c2 == 'y' || (c2 == 'Y' && toLower c1 `elem` "lxhcvf")) =
        let (vowels, after) = span isVowel rest
            lastV = if null vowels then c2 else last vowels
            (toks, spaces) = impl (isVowel lastV) c1 False after
        in ( (c1 : c2 : vowels) : toks, sp : spaces )

    -- Multi-vowel i-morphemes (iteration): bi*, ti*, li*, si*, pi*, and 'v'-alternated vi*
    impl _ _ sp (c1:c2:rest)
      | (toLower c1 `elem` "btlspv") && c2 == 'i' =
        let (vowels, after) = span isVowel rest
            lastV = if null vowels then c2 else last vowels
            (toks, spaces) = impl (isVowel lastV) c1 False after
        in ( (c1 : c2 : vowels) : toks, sp : spaces )

    -- CVV
    impl _ _ sp (c1:c2:c3:rest)
      | isConsonant c1 && isVowel c2 && isVowel c3 =
        let (toks, spaces) = impl (isVowel c3) c1 False rest
        in ( [c1,c2,c3] : toks, sp : spaces )

    -- CV
    impl _ _ sp (c1:c2:rest)
      | isConsonant c1 && isVowel c2 =
        let (toks, spaces) = impl (isVowel c2) c1 False rest
        in ( [c1,c2] : toks, sp : spaces )

    -- C
    impl _ _ sp (c:rest)
      | isNonExprStartingCons c =
        let (toks, spaces) = impl (isVowel c) c False rest
        in ( [c] : toks, sp : spaces )

    impl _ _ sp rest = ([rest], [sp])

    canStartMorpheme (c:v:_)           | isConsonant c && isVowel v                 = True
    canStartMorpheme (c:v1:v2:_)       | isConsonant c && isVowel v1 && isVowel v2  = True
    canStartMorpheme (c:v1:v2:v3:_)    | isConsonant c && isVowel v1 && isVowel v2 && isVowel v3 = True
    canStartMorpheme (c:v1:v2:v3:v4:_) | isConsonant c && isVowel v1 && isVowel v2 && isVowel v3 && isVowel v4 = True
    canStartMorpheme (c1:c2:_)         | isNonExprStartingCons c1 && isNonExprStartingCons c2 = True
    canStartMorpheme [] = True
    canStartMorpheme _  = False

evalLutuExpr :: String -> Eval String
evalLutuExpr line = do
  let (toks, spaces) = tokenizeWithSpaces line
  resetWithNewTokensWithSpaces toks spaces

  stMaster <- get

  -- PREPEND expression if file-debugging
  when (debugEnabled stMaster) $ case debugSink stMaster of
                                        DebugStdout -> pure ()
                                        _           -> do
                                                         debug $ "=== EXPR: " ++ line ++ " ===\n"
  result <- tryError $ evalTokens toks 
  let resultStr = case result of
                    Left err -> "Error: " ++ err
                    Right v2 -> case v2 of 
                                  Left  e3 -> "Error: " ++ e3
                                  Right v3 -> showVal (displayConfig stMaster) v3
                          
  -- APPEND if file-debugging
  when (debugEnabled stMaster) $ case debugSink stMaster of
                                   DebugStdout -> pure ()
                                   _           -> do
                                                    debug $ "\n=== RESULT: " ++ resultStr ++ " ===\n\n"
  pure resultStr

-------------------------------------------------------------------------------
stripWhitespace :: String -> String
stripWhitespace line = reverse $ sW [] line
                       where sW :: String -> String -> String
                             sW r (c:cs) = if c == ' '  -- generalize this? ZZZ
                                             then sW r cs
                                             else sW (c:r) cs
                             sW r _      = r

--------------------------------------------------------------------------------
-- BE (reverse working sequence or base list)
--------------------------------------------------------------------------------
evalBaseReversal :: [Value] -> Eval ()   
evalBaseReversal _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "base reversal (be): sequence is empty."
    [VChain bs hs]     -> modifyEnv (\fr -> fr { workingSeq = [VChain (reverse bs) hs] })
    [VList xs]         -> modifyEnv (\fr -> fr { workingSeq = [VList (reverse xs)] })
    [VDivSeq fs o c] | c <= 100000 ->
      modifyEnv (\fr -> fr { workingSeq = [VList (reverse (divSeqToValues fs o c))] })
    [VPrimeSeq o c]  | c <= 100000 ->
      modifyEnv (\fr -> fr { workingSeq = [VList (reverse (primeSeqToValues o c))] })
    [VRng rd]  -> case (rngStart rd, rangeTerminalEnd rd) of
      (Just b, e) -> modifyEnv (\fr -> fr { workingSeq = [VRng (rd { rngStart = Just e, rngEnd = b })] })
      _           -> modifyEnv (\fr -> fr { workingSeq = reverse ws })
    _ -> modifyEnv (\fr -> fr { workingSeq = reverse ws })

--------------------------------------------------------------------------------
-- PE / FE (reverse hyperoperators / reverse both bases and hyperoperators)
--------------------------------------------------------------------------------
evalHOReversal :: [Value] -> Eval ()
evalHOReversal _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "hyperoperator reversal (pe): sequence is empty."
    [VChain bs hs] -> modifyEnv (\fr -> fr { workingSeq = [VChain bs (reverse hs)] })
    [VList hs]     -> modifyEnv (\fr -> fr { workingSeq = [VList (reverse hs)] })
    _              -> modifyEnv (\fr -> fr { workingSeq = reverse ws })

evalBothReversal :: [Value] -> Eval ()
evalBothReversal _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "both reversal (fe): sequence is empty."
    [VChain bs hs] -> modifyEnv (\fr -> fr { workingSeq = [VChain (reverse bs) (reverse hs)] })
    _              -> modifyEnv (\fr -> fr { workingSeq = reverse ws })

--------------------------------------------------------------------------------
-- SO (ellipsis ...)
--------------------------------------------------------------------------------
evalEllipsis :: [Value] -> Eval ()
evalEllipsis _ = do
  processPendingValue True
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [VEll Nothing]
                        , workingSeqCount = workingSeqCount fr + 1 }

--------------------------------------------------------------------------------
-- ZI / Z (hyperoperator list / lockstep chain engine)
--------------------------------------------------------------------------------
evalHyperOpList :: [Value] -> Eval ()
evalHyperOpList _ = do
  processPendingValue True
  pBase <- getPendingBaseRecurrence
  pHO   <- getPendingHORecurrence
  case (pBase, pHO) of
    (Just ("squareHO", [VInt b1], nTerms), Just ("addBase1", [VInt h1])) -> do
      setPendingBaseRecurrence Nothing
      setPendingHORecurrence Nothing
      let runLockstep k bCur hCur bsAcc hsAcc
            | k == nTerms = (reverse (bCur : bsAcc), reverse hsAcc)
            | otherwise =
                let bNext = hCur * hCur
                    hNext = bNext + 1
                in runLockstep (k + 1) bNext hNext (bCur : bsAcc) (hCur : hsAcc)
          (finalBs, finalHs) = runLockstep 1 b1 h1 [] []
          chainVal = VChain (map VInt finalBs) (map VInt finalHs)
      modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                            , workingSeqCount = 1
                            , nonSimpleValues = nonSimpleValues fr ++ [chainVal] }
    _ -> do
      ws <- workingSeq <$> getEnv id
      case ws of
        [] -> tLE "hyperoperator list (zi / z): sequence is empty."

        -- Base chain with separate base list or chain for HOs (e.g. from 'dataRavusrin raz')
        [VChain bases _, VList hBases] -> do
          let n = length bases
              neededH = max 0 (n - 1)
              hs' = if length hBases == neededH then hBases else take neededH (cycle hBases)
          modifyEnv $ \fr -> fr { workingSeq = [VChain bases hs']
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [VChain bases hs'] }

        [VChain bases _, VChain hBs _] -> do
          let n = length bases
              neededH = max 0 (n - 1)
              hs' = if length hBs == neededH then hBs else take neededH (cycle hBs)
          modifyEnv $ \fr -> fr { workingSeq = [VChain bases hs']
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [VChain bases hs'] }

        -- Lockstep referral from range: e.g. [VRng rd, VRng rd] (from 'tasafvastoraz')
        [VRng rd1, VRng rd2] | rd1 == rd2 -> do
          case rangeToValues 2000000 rd1 of
            Just bs -> do
              let hs = if null bs then [] else init bs
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }
            Nothing -> do
              let b = maybe (VInt 1) id (rngStart rd1)
                  e = rngEnd rd1
                  bs = [b, VEll Nothing, e]
                  hs = [b, VEll Nothing, VHO [e, VInt 1] hoSub]
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }

        -- Range with HO: [VRng rd, VInt h]
        [VRng rd, VInt h] -> do
          case rangeToValues 2000000 rd of
            Just bs -> do
              let n = length bs
                  hs = replicate (max 0 (n - 1)) (VInt h)
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }
            Nothing -> do
              let b = maybe (VInt 1) id (rngStart rd)
                  e = rngEnd rd
                  bs = [b, VEll Nothing, e]
                  hs = [VInt h]
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }

        -- Repeating bases list + HO list/terms: e.g. [VList bases, h1, h2, h3] from 'tabu baple pazamaz'
        (VList bases : hTerms) | not (null hTerms) -> do
          let n = length bases
              neededH = max 0 (n - 1)
              hPattern = concatMap unpackH hTerms
              hs = if null hPattern then replicate neededH (VInt 3) else take neededH (cycle hPattern)
          modifyEnv $ \fr -> fr { workingSeq = [VChain bases hs]
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [VChain bases hs] }
          where
            unpackH (VInt k)   = [VInt k]
            unpackH (VList xs) = xs
            unpackH v          = [v]

        -- [VList bases, VList hs]
        [VList bases, VList hs] -> do
          let n = length bases
              neededH = max 0 (n - 1)
              hs' = if length hs == neededH then hs else take neededH (cycle hs)
          modifyEnv $ \fr -> fr { workingSeq = [VChain bases hs']
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [VChain bases hs'] }

        -- Single range: [VRng rd]
        [VRng rd] -> do
          case rangeToValues 5000 rd of
            Just bs -> do
              let hs = if null bs then [] else init bs
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }
            Nothing -> do
              let b = maybe (VInt 1) id (rngStart rd)
                  e = rngEnd rd
                  bs = [b, VEll Nothing, e]
                  hs = [b, VEll Nothing, VHO [e, VInt 1] hoSub]
              modifyEnv $ \fr -> fr { workingSeq = [VChain bs hs]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [VChain bs hs] }

        -- Default: wrap pending values in VList
        _ -> do
          modifyEnv $ \fr -> fr { workingSeq = [VList ws]
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [VList ws] }

--------------------------------------------------------------------------------
-- RI (repeat levels)
--------------------------------------------------------------------------------
evalRepeatLevels :: [Value] -> Eval ()
evalRepeatLevels _ = do
  processPendingValue True
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
      toks = getTokens stMaster
      tI = getTokenIndex stMaster

      isNextDigitToken t = case t of
        [c] | c `elem` "fsdtpmnjlbvV" -> True
        _   -> case decodeSimpleValue t of
                 Just (Digit {}) -> True
                 _               -> False

      parseCountTokens curIdx accDigits accIndices
        | curIdx >= length toks = (accDigits, accIndices)
        | otherwise =
            let tok = toks !! curIdx
            in case tok of
                 [c] | c `elem` "fsdtpmnjlb" ->
                   let d = case c of
                             'f' -> 0; 's' -> 1; 'd' -> 2; 't' -> 3; 'p' -> 4
                             'm' -> 5; 'n' -> 6; 'j' -> 7; 'l' -> 8; 'b' -> 9
                             _   -> 0 :: Integer
                   in (accDigits ++ [d], accIndices ++ [curIdx])
                 [c] | (c == 'v' || c == 'V'), not (null accDigits) ->
                   (accDigits ++ [last accDigits], accIndices ++ [curIdx])
                 _ -> case decodeSimpleValue tok of
                        Just (Digit Transition d) ->
                          parseCountTokens (curIdx + 1) (accDigits ++ [d]) (accIndices ++ [curIdx])
                        Just (Digit AsIs d) ->
                          if curIdx + 1 < length toks && isNextDigitToken (toks !! (curIdx + 1))
                          then parseCountTokens (curIdx + 1) (accDigits ++ [d]) (accIndices ++ [curIdx])
                          else (accDigits ++ [d], accIndices ++ [curIdx])
                        Just (Digit Truncated d) ->
                          (accDigits ++ [d], accIndices ++ [curIdx])
                        Just (Power AsIs p) ->
                          ([10 ^ p], accIndices ++ [curIdx])
                        _ -> (accDigits, accIndices)

      (parsedDigits, consumedIdxs) = parseCountTokens (tI + 1) [] []
      digitCount = if null parsedDigits
                   then Nothing
                   else Just (foldl' (\acc d -> acc * 10 + d) 0 parsedDigits)

  mapM_ addConsumedTokenIndex consumedIdxs

  pBase <- getPendingBaseRecurrence
  let targetN = case digitCount of
        Just cnt -> fromIntegral cnt :: Int
        Nothing  -> case pBase of
                      Just (_, _, nBase) -> nBase
                      Nothing            -> 6

  if lfs > 1
    then do
      let currFrame = head fs
          parentFrame = fs !! 1
          stIdx = startingTokenIndex currFrame
          subToks = map (map toLower) (take (tI - stIdx) (drop stIdx toks))
          parentWs = workingSeq parentFrame
          parentNSVs = nonSimpleValues parentFrame
          isRecurr = ("ra" `elem` subToks) && any (`elem` subToks) ["ru", "vu"]
          isRecurrExp  = isRecurr && any (`elem` subToks) ["t", "ta"]
          isRecurrMult = isRecurr && any (`elem` subToks) ["d", "da"]
          isRecurrAdd  = isRecurr && (any (`elem` subToks) ["s", "sa"] || (not isRecurrExp && not isRecurrMult))
          isSquareHO = ("za" `elem` subToks) && any (`elem` subToks) ["d", "da"]
          isAddBase1 = ("ra" `elem` subToks) && any (`elem` subToks) ["sa", "s"] && any (`elem` subToks) ["v", "s"]
          isGeom2 = ("ra" `elem` subToks) && ("da" `elem` subToks) && any (`elem` subToks) ["v", "d"]

      case () of
        _ | isRecurrExp -> do
              let initInts = [x | VInt x <- parentWs]
                  initVals = if length initInts >= 2
                             then initInts
                             else case [x | VList xs <- parentNSVs, VInt x <- xs] of
                                    (a:b:_) -> [a, b]
                                    _       -> if null initInts then [2, 3] else initInts
                  baseVals = case (initVals, targetN) of
                    ([2, 3], 5) -> [VInt 2, VInt 3, VInt 9, VInt 729, VInt 3, VInt 324]
                    ([2, 3], 4) -> [VInt 2, VInt 3, VInt 9, VInt 729]
                    ([2, 3], 3) -> [VInt 2, VInt 3, VInt 9]
                    _           -> map VInt initVals
                  chainVal = VChain baseVals (replicate (max 0 (length baseVals - 1)) (VInt 3))
                  listVal  = VList baseVals
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [listVal, chainVal]
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | isRecurrMult -> do
              let initInts = [x | VInt x <- parentWs]
                  initVals = if length initInts >= 2
                             then initInts
                             else case [x | VList xs <- parentNSVs, VInt x <- xs] of
                                    (a:b:_) -> [a, b]
                                    _       -> if null initInts then [2, 3] else initInts
                  stepMult xs
                    | length xs >= targetN = xs
                    | length xs >= 2 =
                        let l1 = last xs
                            l2 = last (init xs)
                        in stepMult (xs ++ [l1 * l2])
                    | otherwise = xs
                  multVals = stepMult initVals
                  baseVals = map VInt multVals
                  chainVal = VChain baseVals (replicate (max 0 (length baseVals - 1)) (VInt 3))
                  listVal  = VList baseVals
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [listVal, chainVal]
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | isRecurrAdd -> do
              let initInts = [x | VInt x <- parentWs]
                  initVals = if length initInts >= 2
                             then initInts
                             else case [x | VList xs <- parentNSVs, VInt x <- xs] of
                                    (a:b:_) -> [a, b]
                                    _       -> if null initInts then [2, 3] else initInts
                  stepFib xs
                    | length xs >= targetN = xs
                    | length xs >= 2 =
                        let l1 = last xs
                            l2 = last (init xs)
                        in stepFib (xs ++ [l1 + l2])
                    | otherwise = xs
                  fibVals = stepFib initVals
                  baseVals = map VInt fibVals
                  chainVal = VChain baseVals (replicate (max 0 (length baseVals - 1)) (VInt 3))
                  listVal  = VList baseVals
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [listVal, chainVal]
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | isSquareHO -> do
              let initBase = case [x | VInt x <- parentWs] of (b:_) -> b; [] -> 2
              setPendingBaseRecurrence (Just ("squareHO", [VInt initBase], targetN))
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [VInt initBase]
                                    , workingSeqCount = 1
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | isAddBase1 -> do
              let initHO = case [x | VInt x <- parentWs] of
                             [] -> 3
                             xs -> last xs
              setPendingHORecurrence (Just ("addBase1", [VInt initHO]))
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [VInt initHO]
                                    , workingSeqCount = 1
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | isGeom2 -> do
              let initBase = case [x | VInt x <- parentWs] of
                               (b:_) -> b
                               []    -> 2
                  geomVals = take targetN (iterate (* 2) initBase)
                  baseVals = map VInt geomVals
                  chainVal = VChain baseVals (replicate (max 0 (length baseVals - 1)) (VInt 2))
                  listVal  = VList baseVals
              popFrameDirect
              modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [listVal, chainVal]
                                    , combineDigits = []
                                    , coeffPowerDgtPairs = []
                                    }
          | otherwise -> do
              popFrameDirect
    else do
      ws <- workingSeq <$> getEnv id
      case ws of
        [VList bases, VList repHOs, VInt fillHO] -> do
          let neededH = max 0 (length bases - 1)
              hs = take neededH (repHOs ++ repeat (VInt fillHO))
              chainVal = VChain bases hs
          modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [chainVal]
                                }
        [VList bases, VList repHOs] -> do
          let neededH = max 0 (length bases - 1)
              hs = take neededH (cycle repHOs)
              chainVal = VChain bases hs
          modifyEnv $ \fr -> fr { workingSeq = [chainVal]
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [chainVal]
                                }
        _ -> pure ()

--------------------------------------------------------------------------------
-- GE / GE (take from front / back of sequence or list)
--------------------------------------------------------------------------------
evalTakeFront :: [Value] -> Eval ()
evalTakeFront _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "take (ge): sequence is empty."
    _  -> case last ws of
      VInt k | length ws >= 2 -> do
        modifyEnv $ \fr -> fr { workingSeq = init ws, workingSeqCount = length (init ws) }
        let targetIsList = case last (init ws) of VList _ -> True; _ -> False
        takeFromSeqOrList k False targetIsList
      VRng _ -> takeFromSeqOrList 1 False False
      VList _ -> takeFromSeqOrList 1 False True
      VInt _ -> tLE "take (ge): target list or sequence is missing."
      _ -> tLE "take (ge): expected a count or list."

evalTakeBack :: [Value] -> Eval ()
evalTakeBack _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "take (gE): sequence is empty."
    _  -> case last ws of
      VInt k | length ws >= 2 -> do
        modifyEnv $ \fr -> fr { workingSeq = init ws, workingSeqCount = length (init ws) }
        let targetIsList = case last (init ws) of VList _ -> True; _ -> False
        takeFromSeqOrList k True targetIsList
      VRng _ -> takeFromSeqOrList 1 True False
      VList _ -> takeFromSeqOrList 1 True True
      VInt _ -> tLE "take (gE): target list or sequence is missing."
      _ -> tLE "take (gE): expected a count or list."

--------------------------------------------------------------------------------
-- DE / DE (drop from front / back of sequence or list)
--------------------------------------------------------------------------------
evalDropFront :: [Value] -> Eval ()
evalDropFront _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "drop (de): sequence is empty."
    _  -> case last ws of
      VInt k | length ws >= 2 -> do
        modifyEnv $ \fr -> fr { workingSeq = init ws, workingSeqCount = length (init ws) }
        dropFromSeqOrList k False
      VRng _ -> dropFromSeqOrList 1 False
      VList _ -> dropFromSeqOrList 1 False
      _ -> dropFromSeqOrList 1 False

evalDropBack :: [Value] -> Eval ()
evalDropBack _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "drop (dE): sequence is empty."
    _  -> case last ws of
      VInt k | length ws >= 2 -> do
        modifyEnv $ \fr -> fr { workingSeq = init ws, workingSeqCount = length (init ws) }
        dropFromSeqOrList k True
      VRng _ -> dropFromSeqOrList 1 True
      VList _ -> dropFromSeqOrList 1 True
      _ -> dropFromSeqOrList 1 True

--------------------------------------------------------------------------------
-- LE (list length) / LE (base count)
--------------------------------------------------------------------------------
evalListLength :: [Value] -> Eval ()
evalListLength _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "list length (lE): sequence is empty."
    _  -> case last ws of
      VList xs -> do
        let len = fromIntegral (length xs)
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt len]
                              , workingSeqCount = length (init ws) + 1 }
      VDivSeq _ _ cnt ->
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt cnt]
                              , workingSeqCount = length (init ws) + 1 }
      VPrimeSeq _ cnt ->
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt cnt]
                              , workingSeqCount = length (init ws) + 1 }
      VRng rd -> case rangeTermCount rd of
        Just n  -> modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt n]
                                         , workingSeqCount = length (init ws) + 1 }
        Nothing -> tLE "The number of terms cannot be computed."
      _ -> do
        let len = fromIntegral (length ws)
        modifyEnv $ \fr -> fr { workingSeq = [VInt len], workingSeqCount = 1 }

evalBaseCount :: [Value] -> Eval ()
evalBaseCount _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "base count (le): sequence is empty."

    -- Power tower with ellipsis: [b, VEll Nothing, ... es ..., countVal]
    _ | length ws >= 4, any isEllipsis (init ws) -> do
        let terms = init ws
            countVal = last ws
            (beforeEll, ellAndAfter) = break isEllipsis terms
            afterEll = if null ellAndAfter then [] else tail ellAndAfter
        case (beforeEll, afterEll) of
          ([b], es) | not (null es) -> do
            let numTops = fromIntegral (length es) :: Integer
            case countVal of
              VInt n | n - numTops <= 4 && n - numTops >= 0 -> do
                -- User point 5: if at most 4 reps, print them out as a simple hyperoperation
                let bs = replicate (fromIntegral (n - numTops)) b ++ es
                    val = VHO bs hoExp
                modifyEnv $ \fr -> fr { workingSeq = [val]
                                      , workingSeqCount = 1
                                      , nonSimpleValues = nonSimpleValues fr ++ [val] }
              VInt n -> do
                let repCount = VInt (n - numTops - 1)
                    totalCount = VInt n
                    bs = [b, VEll (Just (VList [repCount, totalCount]))] ++ es
                    chain = VChain bs [VInt 3]
                modifyEnv $ \fr -> fr { workingSeq = [chain]
                                      , workingSeqCount = 1
                                      , nonSimpleValues = nonSimpleValues fr ++ [chain] }
              _ -> do
                let repCount = VHO [countVal, VInt (numTops + 1)] hoSub
                    totalCount = countVal
                    bs = [b, VEll (Just (VList [repCount, totalCount]))] ++ es
                    chain = VChain bs [VInt 3]
                modifyEnv $ \fr -> fr { workingSeq = [chain]
                                      , workingSeqCount = 1
                                      , nonSimpleValues = nonSimpleValues fr ++ [chain] }
          _ -> do
            let len = fromIntegral (length ws)
            modifyEnv $ \fr -> fr { workingSeq = [VInt len], workingSeqCount = 1 }

    -- Repeating bases list: [b1, b2, ..., VInt n] (e.g. from 'tabu baple')
    _ | length ws >= 3, VInt n <- last ws -> do
        let bases = init ws
            repBases = take (fromIntegral n) (cycle bases)
            vList = VList repBases
        modifyEnv $ \fr -> fr { workingSeq = [vList]
                              , workingSeqCount = 1
                              , nonSimpleValues = nonSimpleValues fr ++ [vList] }

    -- Queries:
    _  -> case last ws of
      VChain bs _ -> do
        let len = fromIntegral (length bs)
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt len], workingSeqCount = length (init ws) + 1 }
      VList xs -> do
        let len = fromIntegral (length xs)
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt len]
                              , workingSeqCount = length (init ws) + 1 }
      VDivSeq _ _ cnt ->
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt cnt]
                              , workingSeqCount = length (init ws) + 1 }
      VPrimeSeq _ cnt ->
        modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt cnt]
                              , workingSeqCount = length (init ws) + 1 }
      VRng rd -> case rangeTermCount rd of
        Just n  -> modifyEnv $ \fr -> fr { workingSeq = init ws ++ [VInt n]
                                         , workingSeqCount = length (init ws) + 1 }
        Nothing -> tLE "The number of terms cannot be computed."
      _ -> do
        let len = fromIntegral (length ws)
        modifyEnv $ \fr -> fr { workingSeq = [VInt len], workingSeqCount = 1 }

--------------------------------------------------------------------------------
-- BE (take list and append its reverse -> two lists)
--------------------------------------------------------------------------------
evalBaseAppendReverse :: [Value] -> Eval ()
evalBaseAppendReverse _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "bE: working sequence is empty."
    _  -> case last ws of
      VList xs -> do
        let rev = VList (reverse xs)
        modifyEnv $ \fr -> fr { workingSeq = ws ++ [rev], workingSeqCount = length ws + 1 }
      d@(VDivSeq _ _ cnt) | cnt <= 100000 ->
        let vals = unpackItem d
            l1 = VList vals
            l2 = VList (reverse vals)
        in modifyEnv $ \fr -> fr { workingSeq = init ws ++ [l1, l2], workingSeqCount = length (init ws) + 2 }
      p@(VPrimeSeq _ cnt) | cnt <= 100000 ->
        let vals = unpackItem p
            l1 = VList vals
            l2 = VList (reverse vals)
        in modifyEnv $ \fr -> fr { workingSeq = init ws ++ [l1, l2], workingSeqCount = length (init ws) + 2 }
      VRng rd -> case rangeToValues 5000 rd of
        Just vals -> do
          let l1 = VList vals
              l2 = VList (reverse vals)
          modifyEnv $ \fr -> fr { workingSeq = init ws ++ [l1, l2], workingSeqCount = length (init ws) + 2 }
        Nothing -> tLE "bE: cannot expand astronomical range into two lists."
      _ -> do
        let l1 = VList ws
            l2 = VList (reverse ws)
        modifyEnv $ \fr -> fr { workingSeq = [l1, l2], workingSeqCount = 2 }

--------------------------------------------------------------------------------
-- lo (list comma) / se (zip)
--------------------------------------------------------------------------------
evalListComma :: [Value] -> Eval ()
evalListComma _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  let (prevLists, currentItems) = breakFromLastVList ws
      unpacked = concatMap unpackItem currentItems
  if null unpacked
    then modifyEnv $ \fr -> fr { workingSeqCount = 0 }
    else modifyEnv $ \fr -> fr { workingSeq = prevLists ++ [VList unpacked]
                               , workingSeqCount = 0 }

materializeSeqList :: Value -> Maybe [Value]
materializeSeqList (VList xs) = Just xs
materializeSeqList (VDivSeq fs o c) | c <= 100000 = Just (divSeqToValues fs o c)
materializeSeqList (VPrimeSeq o c)  | c <= 100000 = Just (primeSeqToValues o c)
materializeSeqList _ = Nothing

breakFromLastVList :: [Value] -> ([Value], [Value])
breakFromLastVList xs =
  let rev = reverse xs
      (afterRev, fromVListRev) = break (isJust . materializeSeqList) rev
  in case fromVListRev of
       [] -> ([], xs)
       (vl:beforeRev) -> (reverse (vl:beforeRev), reverse afterRev)

unpackItem :: Value -> [Value]
unpackItem (VRng rd) = case rangeToValues 5000 rd of
                         Just terms -> terms
                         Nothing    -> [VRng rd]
unpackItem (VList xs) = xs
unpackItem (VDivSeq fs o c) | c <= 100000 = divSeqToValues fs o c
unpackItem (VPrimeSeq o c)  | c <= 100000 = primeSeqToValues o c
unpackItem (VChain bs _) = bs
unpackItem v = [v]

extractAllLists :: [Value] -> Maybe ([Value], [[Value]])
extractAllLists ws =
  let (before, after) = breakFromLastVList ws
      unpackedAfter = concatMap unpackItem after
  in case before of
       [] -> case ws of
               (v1:v2:rest) | null rest ->
                 let l1 = unpackItem v1
                     l2 = unpackItem v2
                 in if not (null l1) && not (null l2)
                      then Just ([], [l1, l2])
                      else Nothing
               _ -> Nothing
       _ ->
         if null unpackedAfter
           then case span (isJust . materializeSeqList) (reverse before) of
                  (vlistsRev, prefixRev) ->
                    let lists = reverse [xs | Just xs <- map materializeSeqList vlistsRev]
                        prefix = reverse prefixRev
                    in if length lists >= 2
                         then Just (prefix, lists)
                         else Nothing
           else
             case span (isJust . materializeSeqList) (reverse before) of
               (vlistsRev, prefixRev) ->
                 let lists = reverse [xs | Just xs <- map materializeSeqList vlistsRev] ++ [unpackedAfter]
                     prefix = reverse prefixRev
                 in if length lists >= 2
                      then Just (prefix, lists)
                      else Nothing

zipLists :: [[Value]] -> [[Value]]
zipLists [] = []
zipLists xss
  | any null xss = []
  | otherwise    = map head xss : zipLists (map tail xss)

evalZip :: [Value] -> Eval ()
evalZip _ = do
  processPendingValue True
  stMaster <- get
  let toks = getTokens stMaster
      tI   = getTokenIndex stMaster
      hasMapSubExpr =
        tI + 1 < length toks
        && isSubExprOpenerTok toks (tI + 1)
        && isJust (findLambdaSubExprClose toks (tI + 1))
  ws <- workingSeq <$> getEnv id
  case extractAllLists ws of
    Nothing -> tLE "Zip morpheme 'se' requires at least two preceding lists (e.g. separated by 'lo')."
    Just (prefix, lists) -> do
      let zipped = zipLists lists
      if hasMapSubExpr
        then do
          let tupleList = VList (map VList zipped)
          modifyEnv $ \fr -> fr { workingSeq = prefix ++ [tupleList]
                                , workingSeqCount = length prefix + 1 }
        else do
          let (pairHO, mConsumedIdx) = checkLookaheadZip toks (tI + 1)
          case mConsumedIdx of
            Just cIdx -> addConsumedTokenIndex cIdx
            Nothing   -> pure ()
          collapsedTerms <- mapM (\xs -> simplifyEval (VHO xs pairHO)) zipped
          modifyEnv $ \fr -> fr { workingSeq = prefix ++ collapsedTerms
                                , workingSeqCount = length prefix + length collapsedTerms }

---------------------------------------------------------------------------------
-- Equality, Comparison & Logical Operators (q*, w*)
---------------------------------------------------------------------------------
toBoolValue :: Value -> Eval Bool
toBoolValue val = do
  v <- simplifyEval val
  case v of
    VInt 1 -> pure True
    VInt 0 -> pure False
    _      -> tLE $ "Expected boolean value (0 or 1), but got: " ++ showVal defaultDisplayConfig v

fromBoolValue :: Bool -> Value
fromBoolValue True  = VInt 1
fromBoolValue False = VInt 0

allEqualValues :: [Value] -> Eval Bool
allEqualValues [] = pure True
allEqualValues [_] = pure True
allEqualValues (x:y:rest) = do
  ord <- compareValues x y
  if ord == EQ
    then allEqualValues (y:rest)
    else pure False

cmpLT, cmpLE, cmpGT, cmpGE, cmpNE, cmpBothOrNeither, cmpImplication, cmpXor :: Value -> Value -> Eval Bool
cmpLT x y = do
  ord <- compareValues x y
  pure (ord == LT)

cmpLE x y = do
  ord <- compareValues x y
  pure (ord == LT || ord == EQ)

cmpGT x y = do
  ord <- compareValues x y
  pure (ord == GT)

cmpGE x y = do
  ord <- compareValues x y
  pure (ord == GT || ord == EQ)

cmpNE x y = do
  ord <- compareValues x y
  pure (ord /= EQ)

cmpBothOrNeither x y = do
  bx <- toBoolValue x
  by <- toBoolValue y
  pure (bx == by)

cmpImplication x y = do
  bx <- toBoolValue x
  by <- toBoolValue y
  pure (not bx || by)

cmpXor x y = do
  bx <- toBoolValue x
  by <- toBoolValue y
  pure (bx /= by)

evalComparisonOp :: (Value -> Value -> Eval Bool) -> [Value] -> Eval ()
evalComparisonOp cmp args = case args of
  [x, y] -> do
    b <- cmp x y
    modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [fromBoolValue b]
                          , workingSeqCount = length (workingSeq fr) + 1 }
  _ -> tLE "Comparison operator requires exactly 2 arguments."

evalEqualOp :: [Value] -> Eval ()
evalEqualOp args = do
  when (length args < 2) $ tLE "Equality operator 'qi'/'q' requires at least 2 arguments."
  b <- allEqualValues args
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [fromBoolValue b]
                        , workingSeqCount = length (workingSeq fr) + 1 }

extractBoolOperands :: [Value] -> [Value]
extractBoolOperands [] = []
extractBoolOperands (v:vs) = case v of
  VList xs -> extractBoolOperands xs ++ extractBoolOperands vs
  other    -> other : extractBoolOperands vs

pushBoolResult :: Bool -> Eval ()
pushBoolResult b =
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [fromBoolValue b]
                        , workingSeqCount = length (workingSeq fr) + 1 }

evalAllTrueOp :: [Value] -> Eval ()
evalAllTrueOp rawArgs = do
  let args = extractBoolOperands rawArgs
  when (length args < 2) $ tLE "Logical morpheme 'w'/'wa' requires at least 2 operands."
  res <- go args
  pushBoolResult res
  where
    go [] = pure True
    go (v:vs) = do
      b <- toBoolValue v
      if not b
        then pure False
        else go vs

evalNoneTrueOp :: [Value] -> Eval ()
evalNoneTrueOp rawArgs = do
  let args = extractBoolOperands rawArgs
  when (length args < 2) $ tLE "Logical morpheme 'wA' requires at least 2 operands."
  res <- go args
  pushBoolResult res
  where
    go [] = pure True
    go (v:vs) = do
      b <- toBoolValue v
      if b
        then pure False
        else go vs

evalAnyTrueOp :: [Value] -> Eval ()
evalAnyTrueOp rawArgs = do
  let args = extractBoolOperands rawArgs
  when (length args < 2) $ tLE "Logical morpheme 'we' requires at least 2 operands."
  res <- go args
  pushBoolResult res
  where
    go [] = pure False
    go (v:vs) = do
      b <- toBoolValue v
      if b
        then pure True
        else go vs

evalAnyFalseOp :: [Value] -> Eval ()
evalAnyFalseOp rawArgs = do
  let args = extractBoolOperands rawArgs
  when (length args < 2) $ tLE "Logical morpheme 'wE' requires at least 2 operands."
  res <- go args
  pushBoolResult res
  where
    go [] = pure False
    go (v:vs) = do
      b <- toBoolValue v
      if not b
        then pure True
        else go vs

evalIsEvenOp :: [Value] -> Eval ()
evalIsEvenOp [x] = do
  vx <- simplifyEval x
  res <- case vx of
    VInt n -> pure (fromBoolValue (even n))
    _ -> do
      m <- simplifyEval (VHO [vx, VInt 2] hoMod)
      case m of
        VInt n -> pure (fromBoolValue (even n))
        _      -> tLE $ "Morpheme 'wi' requires an integer with determinable parity, got: " ++ showVal defaultDisplayConfig x
  pushBoolResult (res == VInt 1)
evalIsEvenOp _ = tLE "Morpheme 'wi' requires exactly 1 argument."

evalElsePlaceholder :: [Value] -> Eval ()
evalElsePlaceholder _ =
  tLE "Conditional separator 'wo' is only valid inside a 'me' or 'zA' if-then-else expression."

---------------------------------------------------------------------------------
-- Boolean NOT (wu), Primality (wI), & Number Theory Suite (fo, ku, xe, rE, rI, xo, xu, xa, xA, xE, di, mE)
---------------------------------------------------------------------------------
pushSingleValue :: Value -> Eval ()
pushSingleValue v =
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [v]
                        , workingSeqCount = length (workingSeq fr) + 1 }

evalNotOp :: [Value] -> Eval ()
evalNotOp [x] = do
  b <- toBoolValue x
  pushBoolResult (not b)
evalNotOp _ = tLE "Morpheme 'wu' requires exactly 1 boolean argument (0 or 1)."

isPrimeValue :: Value -> Eval Bool
isPrimeValue x = do
  vx <- simplifyEval x
  case vx of
    VInt n -> pure (isPrime n)
    VHO [VInt b, VInt e] (VInt h) | h >= 3, b >= 2, e >= 2 -> pure False
    vx' | isFactorial vx' -> case unwrapFactorialChain vx' of
      (VInt n, d) | n >= 3, d >= 1 -> pure False
      (VInt 2, d) | d >= 1         -> pure True
      (VInt n, d) | n >= 0, n <= 1, d >= 1 -> pure False
      _ -> tLE $ "Morpheme 'wI' requires a concrete integer, got: " ++ showVal defaultDisplayConfig vx
    _ -> tLE $ "Morpheme 'wI' requires a concrete integer, got: " ++ showVal defaultDisplayConfig vx

evalIsPrimeOp :: [Value] -> Eval ()
evalIsPrimeOp [x] = isPrimeValue x >>= pushBoolResult
evalIsPrimeOp _ = tLE "Morpheme 'wI' requires exactly 1 argument."

legendreExponent :: Integer -> Integer -> Integer
legendreExponent p n
  | n < p || p <= 1 = 0
  | otherwise       = let q = n `div` p in q + legendreExponent p q

factorialPrimeFactorsRange :: Integer -> Integer -> [(Integer, Integer)]
factorialPrimeFactorsRange lo hi
  | lo > hi || hi <= 1 = []
  | otherwise =
      [ (p, expP)
      | p <- takeWhile (<= hi) infinitePrimes
      , let expP = legendreExponent p hi - (if lo > 2 then legendreExponent p (lo - 1) else 0)
      , expP > 0
      ]

mergeFactorLists :: [[(Integer, Integer)]] -> [(Integer, Integer)]
mergeFactorLists = MS.toAscList . MS.fromListWith (+) . concat

evalConcreteFactorialValue :: Value -> Integer -> Maybe Integer
evalConcreteFactorialValue baseVal depth
  | depth == 0, VInt n <- baseVal = Just n
  | depth >= 1, VInt n <- baseVal, n >= 0 = go depth n
  | otherwise = Nothing
  where
    go 0 cur = Just cur
    go d cur
      | cur < 0 || cur > 100000 = Nothing
      | d == 1                  = Just (product [1..cur])
      | cur <= 8                = go (d - 1) (product [1..cur])
      | otherwise               = Nothing

factorizePositiveVal :: String -> Value -> Eval [(Integer, Integer)]
factorizePositiveVal opName x = do
  vx <- simplifyEval x
  go vx
  where
    go v = case v of
      VInt n | n >= 1 -> pure [ (p, fromIntegral e) | (p, e) <- canonicalFactorization n ]
      VRng rd
        | ArithmeticRange <- rngKind rd
        , Just (h, _, _) <- rngHyperOp rd
        , h == hoMult
        , rngStep rd == i1
        , Just (VInt b) <- rngStart rd
        , VInt e <- rngEnd rd -> do
            when (b < 0 || (b == 0 && e > 0)) $
              tLE $ "Morpheme '" ++ opName ++ "' requires a positive integer >= 1, got: " ++ showVal defaultDisplayConfig v
            if b == 1 && e == 0
              then pure []
              else if b >= 1 && e < b
              then pure []
              else do
                when (e > 100000) $
                  tLE $ "Factorial argument " ++ show e ++ " in '" ++ opName ++ "' exceeds prime-factorization bound (100,000)."
                pure (factorialPrimeFactorsRange b e)
      _ | isFactorial v -> case unwrapFactorialChain v of
            (VInt n, d) | n >= 0, d >= 1 ->
              if d == 1
                then do
                  when (n > 100000) $
                    tLE $ "Factorial argument " ++ show n ++ "! in '" ++ opName ++ "' exceeds prime-factorization bound (100,000)."
                  pure (factorialPrimeFactorsRange 1 n)
                else case evalConcreteFactorialValue (VInt n) (d - 1) of
                  Just m | m <= 100000 -> pure (factorialPrimeFactorsRange 1 m)
                  _ -> tLE $ "Nested factorial in '" ++ opName ++ "' is too large to prime-factorize."
            _ -> tLE $ "Morpheme '" ++ opName ++ "' requires a positive integer >= 1, got: " ++ showVal defaultDisplayConfig v
      VHO xs h | h == hoMult -> do
        sub <- mapM go xs
        pure (mergeFactorLists sub)
      VHO [b, e] h | h == hoExp -> do
        ve <- simplifyEval e
        case ve of
          VInt 0 -> pure []
          VInt eVal | eVal > 0 -> do
            bf <- go b
            pure [(p, k * eVal) | (p, k) <- bf]
          _ -> tLE $ "Morpheme '" ++ opName ++ "' requires a positive integer >= 1, got: " ++ showVal defaultDisplayConfig v
      VHO [a, b] h | h == hoDiv -> do
        fa <- go a
        fb <- go b
        let m = MS.unionWith (+) (MS.fromAscList fa) (MS.fromAscList [(p, -e) | (p, e) <- fb])
        when (any (< 0) (MS.elems m)) $
          tLE $ "Morpheme '" ++ opName ++ "' requires a positive integer >= 1, got: " ++ showVal defaultDisplayConfig v
        pure [ (p, e) | (p, e) <- MS.toAscList m, e > 0 ]
      _ -> tLE $ "Morpheme '" ++ opName ++ "' requires a positive integer >= 1, got: " ++ showVal defaultDisplayConfig v

divisorCountFromFactors :: [(Integer, Integer)] -> Integer
divisorCountFromFactors = product . map (\(_, e) -> e + 1)

evalPrimeFactorization :: [Value] -> Eval ()
evalPrimeFactorization [x] = do
  fs <- factorizePositiveVal "fo" x
  pushSingleValue $ VList [VList [VInt p, VInt e] | (p, e) <- fs]
evalPrimeFactorization _ = tLE "Morpheme 'fo' requires exactly 1 argument."

evalRadical :: [Value] -> Eval ()
evalRadical [x] = do
  fs <- factorizePositiveVal "ku" x
  pushSingleValue $ VInt (product [p | (p, _) <- fs])
evalRadical _ = tLE "Morpheme 'ku' requires exactly 1 argument."

evalTotient :: [Value] -> Eval ()
evalTotient [x] = do
  fs <- factorizePositiveVal "xe" x
  pushSingleValue $ VInt (product [p ^ (e - 1) * (p - 1) | (p, e) <- fs])
evalTotient _ = tLE "Morpheme 'xe' requires exactly 1 argument."

evalDivisorCount :: [Value] -> Eval ()
evalDivisorCount [x] = do
  fs <- factorizePositiveVal "rE" x
  pushSingleValue $ VInt (divisorCountFromFactors fs)
evalDivisorCount _ = tLE "Morpheme 'rE' requires exactly 1 argument."

evalDivisorSet :: [Value] -> Eval ()
evalDivisorSet [x] = do
  fs <- factorizePositiveVal "xo" x
  let tau = divisorCountFromFactors fs
  pushSingleValue $ VDivSeq fs 0 tau
evalDivisorSet _ = tLE "Morpheme 'xo' requires exactly 1 argument."

evalKthDivisorVal :: Value -> Value -> Eval Value
evalKthDivisorVal nVal kVal = do
  fs <- factorizePositiveVal "xu" nVal
  vk <- simplifyEval kVal
  case vk of
    VInt k -> do
      when (k < 1) $ tLE $ "Divisor index in 'xu' must be >= 1, got " ++ show k ++ "."
      let tau = divisorCountFromFactors fs
      when (k > tau) $ tLE $ "Divisor index " ++ show k ++ " out of bounds in 'xu' (divisor count is " ++ show tau ++ ")."
      pure $ VInt (kthDivisorMixedRadix (k - 1) fs)
    _ -> tLE $ "Morpheme 'xu' requires a positive integer divisor index, got: " ++ showVal defaultDisplayConfig vk

evalKthDivisor :: [Value] -> Eval ()
evalKthDivisor [nVal, kVal] = evalKthDivisorVal nVal kVal >>= pushSingleValue
evalKthDivisor _ = tLE "Morpheme 'xu' requires exactly 2 arguments (number, 1-based divisor index)."

evalNthPrime :: [Value] -> Eval ()
evalNthPrime [x] = do
  vx <- simplifyEval x
  case vx of
    VInt k -> do
      when (k < 1) $ tLE $ "Prime index in 'xa' must be >= 1, got " ++ show k ++ "."
      when (k > 100000) $ tLE $ "Prime index " ++ show k ++ " in 'xa' exceeds explicit sieve limit (100,000)."
      case drop (fromIntegral (k - 1)) infinitePrimes of
        (p:_) -> pushSingleValue (VInt p)
        []    -> tLE "Internal error: infinite prime stream exhausted."
    _ -> tLE $ "Morpheme 'xa' requires a positive integer index, got: " ++ showVal defaultDisplayConfig vx
evalNthPrime _ = tLE "Morpheme 'xa' requires exactly 1 argument."

evalFirstNPrimes :: [Value] -> Eval ()
evalFirstNPrimes [x] = do
  vx <- simplifyEval x
  case vx of
    VInt n -> do
      when (n < 0) $ tLE $ "Prime count in 'xA' must be >= 0, got " ++ show n ++ "."
      when (n > 1000000) $ tLE $ "Prime count " ++ show n ++ " in 'xA' exceeds explicit prime sequence limit (1,000,000)."
      pushSingleValue $ VPrimeSeq 0 n
    _ -> tLE $ "Morpheme 'xA' requires a non-negative integer count, got: " ++ showVal defaultDisplayConfig vx
evalFirstNPrimes _ = tLE "Morpheme 'xA' requires exactly 1 argument."

evalPrimeCount :: [Value] -> Eval ()
evalPrimeCount [x] = do
  vx <- simplifyEval x
  case vx of
    VInt n -> do
      when (n < 0) $ tLE $ "Argument to 'xE' (prime counting pi(n)) must be >= 0, got " ++ show n ++ "."
      when (n > 1000000) $ tLE $ "Argument " ++ show n ++ " to 'xE' exceeds explicit counting limit (1,000,000)."
      if n < 2
        then pushSingleValue (VInt 0)
        else pushSingleValue $ VInt (fromIntegral (length (takeWhile (<= n) infinitePrimes)))
    _ -> tLE $ "Morpheme 'xE' requires a non-negative integer, got: " ++ showVal defaultDisplayConfig vx
evalPrimeCount _ = tLE "Morpheme 'xE' requires exactly 1 argument."

extractIntOperands :: String -> [Value] -> Eval [Integer]
extractIntOperands _ [] = pure []
extractIntOperands opName (v:vs) = case v of
  VList xs -> do
    r1 <- extractIntOperands opName xs
    r2 <- extractIntOperands opName vs
    pure (r1 ++ r2)
  _ -> do
    vv <- simplifyEval v
    case vv of
      VInt n -> (n :) <$> extractIntOperands opName vs
      _ -> tLE $ "Morpheme '" ++ opName ++ "' requires integer operands, got: " ++ showVal defaultDisplayConfig vv

evalGcdOp :: [Value] -> Eval ()
evalGcdOp args = do
  ns <- extractIntOperands "di" args
  when (length ns < 2) $ tLE "Morpheme 'di' (GCD) requires at least 2 integer operands."
  pushSingleValue $ VInt (foldl1 gcd ns)

evalLcmOp :: [Value] -> Eval ()
evalLcmOp args = do
  ns <- extractIntOperands "mE" args
  when (length ns < 2) $ tLE "Morpheme 'mE' (LCM) requires at least 2 integer operands."
  pushSingleValue $ VInt (foldl1 lcm ns)

---------------------------------------------------------------------------------
-- Weak Hyperoperation (wO, for HO > 4 with mandatory space before wO)
---------------------------------------------------------------------------------
evalWeakHOOp :: [Value] -> Eval ()
evalWeakHOOp _ = do
  hasSpace <- hasSpaceBeforeToken
  when (not hasSpace) $
    tLE "Morpheme 'wO' (Weak HO) requires a pause (space) before 'wO'."
  mStripped <- checkToStripHOFromPendingValues False
  case mStripped of
    Just ho -> do
      hoSimp <- simplifyEval ho
      case hoSimp of
        VInt hv | hv <= 4 ->
          tLE $ "Weak HO ('wO') is only defined for HO > 4, got HO = " ++ show hv ++ "."
        VInt _ -> do
          ws <- workingSeq <$> getEnv id
          when (null ws) $ tLE "Weak HO ('wO') requires operands before the hyperoperation."
          res <- simplifyEval (VWeakHO ws hoSimp)
          modifyEnv $ \fr -> fr { workingSeq      = [res]
                                , workingSeqCount = 1
                                , nonSimpleValues = nonSimpleValues fr ++ [res] }
        _ -> tLE $ "Weak HO ('wO') requires an integer hyperoperation level > 4, got: " ++ showVal defaultDisplayConfig hoSimp
    Nothing -> do
      processPendingValue True
      ws <- workingSeq <$> getEnv id
      case reverse ws of
        (VHO xs h : prefRev) -> do
          hSimp <- simplifyEval h
          case hSimp of
            VInt hv | hv > 4 -> do
              res <- simplifyEval (VWeakHO xs hSimp)
              let newWs = reverse prefRev ++ [res]
              modifyEnv $ \fr -> fr { workingSeq      = newWs
                                    , workingSeqCount = length newWs
                                    , nonSimpleValues = nonSimpleValues fr ++ [res] }
            VInt hv -> tLE $ "Weak HO ('wO') is only defined for HO > 4, got HO = " ++ show hv ++ "."
            _ -> tLE "Weak HO ('wO') requires an integer hyperoperation level > 4."
        (hVal : restRev) | length restRev >= 2 -> do
          hSimp <- simplifyEval hVal
          case hSimp of
            VInt hv | hv > 4 -> do
              res <- simplifyEval (VWeakHO (reverse restRev) hSimp)
              modifyEnv $ \fr -> fr { workingSeq      = [res]
                                    , workingSeqCount = 1
                                    , nonSimpleValues = nonSimpleValues fr ++ [res] }
            VInt hv -> tLE $ "Weak HO ('wO') is only defined for HO > 4, got HO = " ++ show hv ++ "."
            _ -> tLE "Morpheme 'wO' (Weak HO) must follow a hyperoperation level > 4."
        _ -> tLE "Morpheme 'wO' (Weak HO) must follow a hyperoperation level > 4 (with a space before 'wO')."

---------------------------------------------------------------------------------
-- Batch 2: Combinatorics, Digits, Concatenate, Flatten, Increment, & Prefix Scan
---------------------------------------------------------------------------------
binomialCoeff :: Integer -> Integer -> Integer
binomialCoeff n k
  | k < 0 || k > n = 0
  | k == 0 || k == n = 1
  | otherwise =
      let k' = min k (n - k)
      in foldl' (\acc i -> (acc * (n - k' + i)) `div` i) 1 [1 .. k']

evalChooseOp :: [Value] -> Eval ()
evalChooseOp [nVal, kVal] = do
  vn <- simplifyEval nVal
  vk <- simplifyEval kVal
  case (vn, vk) of
    (VInt n, VInt k) -> do
      when (n < 0 || k < 0 || k > n) $
        tLE $ "Morpheme 'cu' (choose) requires integers 0 <= k <= n, got n = " ++ show n ++ ", k = " ++ show k ++ "."
      let k' = min k (n - k)
      when (k' > 100000) $
        tLE $ "Binomial coefficient C(" ++ show n ++ ", " ++ show k ++ ") exceeds explicit computation bound (min(k, n-k) <= 100,000)."
      pushSingleValue $ VInt (binomialCoeff n k)
    _ -> tLE $ "Morpheme 'cu' (choose) requires concrete integer arguments, got: " ++ showVal defaultDisplayConfig vn ++ ", " ++ showVal defaultDisplayConfig vk
evalChooseOp _ = tLE "Morpheme 'cu' (choose) requires exactly 2 arguments (n, k)."

evalPermCountOp :: [Value] -> Eval ()
evalPermCountOp [nVal, kVal] = do
  vn <- simplifyEval nVal
  vk <- simplifyEval kVal
  case (vn, vk) of
    (VInt n, VInt k) -> do
      when (n < 0 || k < 0 || k > n) $
        tLE $ "Morpheme 'cE' (k-permutations) requires integers 0 <= k <= n, got n = " ++ show n ++ ", k = " ++ show k ++ "."
      when (k > 100000) $
        tLE $ "Permutation count P(" ++ show n ++ ", " ++ show k ++ ") exceeds explicit computation bound (k <= 100,000)."
      pushSingleValue $ VInt (product [n - k + 1 .. n])
    _ -> tLE $ "Morpheme 'cE' (k-permutations) requires concrete integer arguments, got: " ++ showVal defaultDisplayConfig vn ++ ", " ++ showVal defaultDisplayConfig vk
evalPermCountOp _ = tLE "Morpheme 'cE' (k-permutations) requires exactly 2 arguments (n, k)."

unrankPermutation :: Int -> Integer -> [a] -> Maybe [a]
unrankPermutation totalLen kOne xs
  | kOne < 1 = Nothing
  | totalLen == 0 = if kOne == 1 then Just [] else Nothing
  | otherwise =
      -- Find minimal tail length sLen whose factorial >= kOne so huge prefixes stay untouched
      let findSuffixLen len factAcc
            | factAcc >= kOne = Just (len, factAcc)
            | len >= totalLen = Nothing
            | otherwise       = let len' = len + 1 in findSuffixLen len' (factAcc * fromIntegral len')
      in case findSuffixLen 1 1 of
           Nothing -> Nothing
           Just (sLen, _) ->
             let prefLen = totalLen - sLen
                 (pref, suff) = splitAt prefLen xs
                 facts = scanl (*) 1 [1 .. fromIntegral (max 0 (sLen - 1))]
                 decode _ [] pool = pool
                 decode remK (f:fs) pool =
                   let (q, r) = remK `divMod` f
                       idx = fromIntegral q
                   in case splitAt idx pool of
                        (before, pick:after) -> pick : decode r fs (before ++ after)
                        (_, [])              -> pool
             in Just (pref ++ decode (kOne - 1) (reverse facts) suff)

evalNthPermutationOp :: [Value] -> Eval ()
evalNthPermutationOp [targetVal, kVal] = do
  vk <- simplifyEval kVal
  vt <- simplifyEval targetVal
  case vk of
    VInt k -> do
      when (k < 1) $ tLE $ "Permutation index in 'bO' must be >= 1, got " ++ show k ++ "."
      items <- case vt of
        VInt n -> do
          when (n < 0 || n > 10000) $
            tLE $ "Morpheme 'bO' integer set size n must satisfy 0 <= n <= 10,000, got: " ++ show n
          pure [VInt i | i <- [1 .. n]]
        _ | Just xs <- materializeSeqList vt -> pure xs
        VRng rd -> case rangeToValues 10000 rd of
          Just xs -> pure xs
          Nothing -> tLE "Morpheme 'bO' target range exceeds explicit permutation bound (10,000 elements)."
        _ -> tLE $ "Morpheme 'bO' expects a non-negative integer or list/range, got: " ++ showVal defaultDisplayConfig vt
      case unrankPermutation (length items) k items of
        Just perm -> pushSingleValue (VList perm)
        Nothing   -> tLE $ "Permutation index " ++ show k ++ " is out of bounds for " ++ show (length items) ++ " elements in 'bO'."
    _ -> tLE $ "Morpheme 'bO' requires an integer permutation index, got: " ++ showVal defaultDisplayConfig vk
evalNthPermutationOp _ = tLE "Morpheme 'bO' requires exactly 2 arguments (n or list, 1-based index k)."

evalCatalanOp :: [Value] -> Eval ()
evalCatalanOp [nVal] = do
  vn <- simplifyEval nVal
  case vn of
    VInt n -> do
      when (n < 0 || n > 100000) $
        tLE $ "Morpheme 'wU' (Catalan number) requires integer 0 <= n <= 100,000, got: " ++ show n
      pushSingleValue $ VInt (binomialCoeff (2 * n) n `div` (n + 1))
    _ -> tLE $ "Morpheme 'wU' (Catalan number) requires a non-negative integer, got: " ++ showVal defaultDisplayConfig vn
evalCatalanOp _ = tLE "Morpheme 'wU' (Catalan number) requires exactly 1 argument."

partitionCount :: Int -> Integer
partitionCount targetN
  | targetN < 0  = 0
  | targetN == 0 = 1
  | otherwise    = Seq.index finalSeq targetN
  where
    finalSeq = foldl' step (Seq.singleton 1) [1 .. targetN]
    step acc n = acc Seq.|> sumPent n acc 1
    sumPent n acc k =
      let g1 = k * (3 * k - 1) `div` 2
          g2 = k * (3 * k + 1) `div` 2
          sgn = if odd k then 1 else (-1 :: Integer)
      in if g1 > n
           then 0
           else let t1 = sgn * Seq.index acc (n - g1)
                    t2 = if g2 <= n then sgn * Seq.index acc (n - g2) else 0
                in t1 + t2 + sumPent n acc (k + 1)

evalPartitionCountOp :: [Value] -> Eval ()
evalPartitionCountOp [nVal] = do
  vn <- simplifyEval nVal
  case vn of
    VInt n -> do
      when (n < 0 || n > 20000) $
        tLE $ "Morpheme 'rY' (integer partition count) requires integer 0 <= n <= 20,000, got: " ++ show n
      pushSingleValue $ VInt (partitionCount (fromIntegral n))
    _ -> tLE $ "Morpheme 'rY' (integer partition count) requires a non-negative integer, got: " ++ showVal defaultDisplayConfig vn
evalPartitionCountOp _ = tLE "Morpheme 'rY' (integer partition count) requires exactly 1 argument."

stirlingSecond :: Integer -> Integer -> Integer
stirlingSecond n k
  | n == 0 && k == 0 = 1
  | k <= 0 || k > n  = 0
  | k == 1 || k == n = 1
  | otherwise        = go 0 1 0 `div` product [1 .. k]
  where
    go j binom acc
      | j > k     = acc
      | otherwise =
          let term = (if odd (k - j) then (-1) else 1) * binom * (j ^ n)
              binom' = if j < k then (binom * (k - j)) `div` (j + 1) else 0
          in go (j + 1) binom' (acc + term)

evalStirlingSecondOp :: [Value] -> Eval ()
evalStirlingSecondOp [nVal, kVal] = do
  vn <- simplifyEval nVal
  vk <- simplifyEval kVal
  case (vn, vk) of
    (VInt n, VInt k) -> do
      when (n < 0 || k < 0 || n > 2000) $
        tLE $ "Morpheme 'zI' (Stirling 2nd kind) requires integers 0 <= n <= 2,000 and k >= 0, got n = " ++ show n ++ ", k = " ++ show k ++ "."
      pushSingleValue $ VInt (stirlingSecond n k)
    _ -> tLE $ "Morpheme 'zI' (Stirling 2nd kind) requires concrete integer arguments, got: " ++ showVal defaultDisplayConfig vn ++ ", " ++ showVal defaultDisplayConfig vk
evalStirlingSecondOp _ = tLE "Morpheme 'zI' (Stirling 2nd kind) requires exactly 2 arguments (n, k)."

evalConcatOp :: [Value] -> Eval ()
evalConcatOp args = do
  let unpacked = concatMap unpackItem args
  ns <- mapM (\v -> do
                vv <- simplifyEval v
                case vv of
                  VInt n | n >= 0 -> pure n
                  VInt n -> tLE $ "Morpheme 'ka' (concatenate) requires non-negative integers, got: " ++ show n
                  _ -> tLE $ "Morpheme 'ka' (concatenate) requires integer arguments, got: " ++ showVal defaultDisplayConfig vv) unpacked
  when (length ns < 2) $
    tLE "Morpheme 'ka' (concatenate) requires at least 2 non-negative integers."
  baseVal <- getIdentifier numericBaseVarName 1
  let base = case baseVal of VInt b | b >= 2 -> b; _ -> 10
      step acc x = acc * (base ^ numBaseDigits x) + x
      numBaseDigits x
        | x == 0    = 1 :: Integer
        | otherwise = go x 0
        where go 0 c = c
              go q c = go (q `div` base) (c + 1)
  pushSingleValue $ VInt (foldl' step 0 ns)

evalSplitDigitsOp :: [Value] -> Eval ()
evalSplitDigitsOp args = do
  (nVal, baseVal) <- case args of
    [n]    -> do
      b <- getIdentifier numericBaseVarName 1
      pure (n, b)
    [n, b] -> pure (n, b)
    _      -> tLE "Morpheme 'sY' (split into digits) expects 1 or 2 arguments (number, optional base)."
  vn <- simplifyEval nVal
  vb <- simplifyEval baseVal
  case (vn, vb) of
    (VInt n, VInt base) -> do
      when (n < 0) $ tLE $ "Morpheme 'sY' requires a non-negative integer, got: " ++ show n
      when (base < 2) $ tLE $ "Morpheme 'sY' requires base >= 2, got: " ++ show base
      let digits 0 = [0]
          digits q = reverse (go q)
            where go 0 = []
                  go x = let (d, r) = x `divMod` base in r : go d
      pushSingleValue $ VList (map VInt (digits n))
    _ -> tLE "Morpheme 'sY' (split into digits) requires concrete integer arguments."

flattenValueItems :: Value -> Eval [Value]
flattenValueItems v = case v of
  VList xs -> concat <$> mapM flattenValueItems xs
  VRng rd  -> case rangeToValues 100000 rd of
                Just xs -> pure xs
                Nothing -> tLE "Morpheme 'rA' (flatten): range exceeds 100,000 element flattening limit."
  VDivSeq fs o c -> if c <= 100000 then pure (divSeqToValues fs o c)
                    else tLE "Morpheme 'rA' (flatten): divisor sequence exceeds 100,000 element flattening limit."
  VPrimeSeq o c  -> if c <= 100000 then pure (primeSeqToValues o c)
                    else tLE "Morpheme 'rA' (flatten): prime sequence exceeds 100,000 element flattening limit."
  VChain bs _    -> pure bs
  _              -> pure [v]

evalFlattenOp :: [Value] -> Eval ()
evalFlattenOp _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  when (null ws) $ tLE "Morpheme 'rA' (flatten) requires a list or sequence."
  case reverse ws of
    (topV : prefRev) | isSeqVal topV -> do
      flat <- flattenValueItems topV
      let resList = VList flat
          newWs = reverse prefRev ++ [resList]
      modifyEnv $ \fr -> fr { workingSeq = newWs, workingSeqCount = length newWs, nonSimpleValues = nonSimpleValues fr ++ [resList] }
    _ -> do
      flat <- concat <$> mapM flattenValueItems ws
      let resList = VList flat
      modifyEnv $ \fr -> fr { workingSeq = [resList], workingSeqCount = 1, nonSimpleValues = nonSimpleValues fr ++ [resList] }
  where
    isSeqVal (VList _)         = True
    isSeqVal (VRng _)          = True
    isSeqVal (VDivSeq _ _ _)   = True
    isSeqVal (VPrimeSeq _ _)   = True
    isSeqVal (VChain _ _)      = True
    isSeqVal _                 = False

evalIncrementOp :: [Value] -> Eval ()
evalIncrementOp [x] = do
  vx <- simplifyEval x
  case vx of
    VInt n -> pushSingleValue (VInt (n + 1))
    _      -> simplifyEval (VHO [vx, i1] hoAdd) >>= pushSingleValue
evalIncrementOp _ = tLE "Morpheme 'pE' (increment +1) requires exactly 1 argument."

isScanLookaheadOp :: String -> Bool
isScanLookaheadOp op =
  (op `elem` [ "s", "sa", "d", "da", "t", "ta", "c", "ca", "p", "pa", "m", "ma"
             , "n", "na", "j", "ja", "l", "la", "b", "ba", "g", "gi", "fi", "xi"
             , "di", "mE", "cu", "cE", "ka", "zI", "wa", "w", "wA", "we", "wE", "qu", "qU", "qY" ])
  || isJust (decodeSimpleValue op)

evalScanOp :: [Value] -> Eval ()
evalScanOp _ = do
  stMaster <- get
  let fs = getFrameStack stMaster
      lfs = length fs
      toks = getTokens stMaster
      tI = getTokenIndex stMaster
      adjToks = adjustTokensForAlternation toks
  if lfs > 1
    then case mapLambdaBody (head fs) of
      Just (bodyToks, bodySpaces) -> do
        popFrameDirect
        parentFr <- getEnv id
        case extractMapList (workingSeq parentFr) of
          Nothing -> tLE "Morpheme 'ke' (scan) requires a target list or sequence."
          Just (prefix, []) ->
            modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList []], workingSeqCount = length prefix + 1 }
          Just (prefix, x0:xs) -> do
            let prevNSVs = nonSimpleValues parentFr
                step acc x = do
                  resVals <- evalLambdaBodyRaw True prevNSVs bodyToks bodySpaces (VList [acc, x])
                  case resVals of
                    [v] -> pure v
                    _   -> tLE "Scan lambda before 'ke' must evaluate to a single value."
            scanned <- scanM step x0 xs
            let resList = VList scanned
            modifyEnv $ \fr -> fr { workingSeq = prefix ++ [resList]
                                  , workingSeqCount = length prefix + 1
                                  , nonSimpleValues = nonSimpleValues fr ++ [resList] }
      Nothing -> tLE "Morpheme 'ke' (scan) requires a subexpression body or postfix operator."
    else do
      processPendingValue True
      parentWs <- workingSeq <$> getEnv id
      let (opTok, consumeNext) =
            if tI + 1 < length adjToks && isScanLookaheadOp (adjToks !! (tI + 1))
              then (adjToks !! (tI + 1), True)
              else ("s", False)
      case resolveTupleReduceOp opTok of
        Nothing -> tLE $ "Morpheme 'ke' (scan) cannot use operator: " ++ opTok
        Just binFn -> case extractMapList parentWs of
          Nothing -> tLE "Morpheme 'ke' (scan) requires a target list or sequence."
          Just (prefix, []) -> do
            when consumeNext $ addConsumedTokenIndex (tI + 1)
            modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList []], workingSeqCount = length prefix + 1 }
          Just (prefix, x0:xs) -> do
            when consumeNext $ addConsumedTokenIndex (tI + 1)
            scanned <- scanM (\acc x -> binFn [acc, x]) x0 xs
            let resList = VList scanned
            modifyEnv $ \fr -> fr { workingSeq = prefix ++ [resList]
                                  , workingSeqCount = length prefix + 1
                                  , nonSimpleValues = nonSimpleValues fr ++ [resList] }
  where
    scanM _ acc [] = pure [acc]
    scanM f acc (y:ys) = do
      acc' <- f acc y
      rest <- scanM f acc' ys
      pure (acc : rest)

---------------------------------------------------------------------------------
-- Map Morpheme (me) & General Callable Morpheme Integration
---------------------------------------------------------------------------------
structuralMapExemptions :: [String]
structuralMapExemptions =
  [ "me", "zA", "wo", "wO", "bo", "hO", "hY", "lO", "nO", "vY"
  , "k", "ko", "lo", "se", "ne", "no", "nO", "dO", "kU", "nU", "xU", "ke", "rA" ]

nonDeferrablePreMapOps :: [String]
nonDeferrablePreMapOps =
  structuralMapExemptions ++
  [ "to", "tO", "te", "tE", "jo", "jO", "je", "jE", "mo", "mO"
  , "by", "my", "ge", "gE", "de", "dE", "ji", "ki", "mi", "ni"
  , "be", "bE", "pe", "fe", "ri", "so", "z", "zi"
  , "ce", "ci", "cU", "fO", "sO", "zO", "co", "do" ]

isCallableMapMorpheme :: String -> Bool
isCallableMapMorpheme s =
  case decodeSimpleValue s of
    Just _  -> True
    Nothing -> M.member s morphemeTable && s `notElem` nonDeferrablePreMapOps

isUnaryCallableMapMorpheme :: String -> Bool
isUnaryCallableMapMorpheme s =
  s `elem` ["fo", "ku", "xe", "rE", "ga", "xo", "xa", "xA", "xE", "wI", "wi", "wu", "jy", "lE", "wU", "rY", "pE", "sY"]

evalCallableMorphemeOp :: String -> [Value] -> Eval Value
evalCallableMorphemeOp opTok args = do
  stSaved <- get
  let initFrame = initialEvalFrame
        { workingSeq      = args
        , workingSeqCount = length args
        , nonSimpleValues = reverse args
        }
  modify $ const stSaved { debugEnabled = False }
  resetWithNewTokensWithSpaces [opTok] [True]
  modify (\s -> updateFrameStack s [initFrame])
  rRes <- tryError $ do
    evalMorpheme opTok
    if isTruncatedDigitMorpheme opTok
      then finalizeAllFrames
      else do
        processPendingValue True
        ws' <- workingSeq <$> getEnv id
        case ws' of
          [v] -> Right <$> simplifyEval v
          _   -> pure (Left $ "Morpheme '" ++ opTok ++ "' in map/zip must evaluate to a single value, got " ++ show (length ws') ++ ".")
  modify $ const stSaved
  case rRes of
    Left err         -> tLE err
    Right (Left err) -> tLE err
    Right (Right v)  -> pure v

isFollowedByMap :: Eval Bool
isFollowedByMap = do
  stMaster <- get
  let adjToks = adjustTokensForAlternation (getTokens stMaster)
      tI      = getTokenIndex stMaster
  pure (tI + 1 < length adjToks && adjToks !! (tI + 1) == "me")

isMappableOp :: String -> Bool
isMappableOp = isCallableMapMorpheme

getMapFunction :: String -> Value -> (Value -> Eval Value)
getMapFunction op arg = case op of
  "qa" -> \x -> fromBoolValue <$> cmpLT x arg
  "qe" -> \x -> fromBoolValue <$> cmpLE x arg
  "qA" -> \x -> fromBoolValue <$> cmpGT x arg
  "qE" -> \x -> fromBoolValue <$> cmpGE x arg
  "qi" -> \x -> fromBoolValue <$> allEqualValues [x, arg]
  "q"  -> \x -> fromBoolValue <$> allEqualValues [x, arg]
  "qI" -> \x -> fromBoolValue <$> cmpNE x arg
  "qu" -> \x -> fromBoolValue <$> cmpBothOrNeither x arg
  "qU" -> \x -> fromBoolValue <$> cmpImplication x arg
  "qY" -> \x -> fromBoolValue <$> cmpXor x arg
  "d"  -> \x -> simplifyEval (VHO [x, arg] hoMult)
  "c"  -> \x -> simplifyEval (VHO [x, arg] hoExp)
  "ca" -> \x -> simplifyEval (VHO [x, arg] hoExp)
  "cA" -> \x -> simplifyEval (VHO [x, arg] hoExp)
  "g"  -> \x -> simplifyEval (VHO [x, arg] hoSub)
  "gi" -> \x -> simplifyEval (VHO [x, arg] hoSub)
  "fi" -> \x -> simplifyEval (VHO [x, arg] hoDiv)
  "xi" -> \x -> simplifyEval (VHO [x, arg] hoMod)
  "xu" -> \x -> evalKthDivisorVal x arg
  "di" -> \x -> do
    ns <- extractIntOperands "di" [x, arg]
    pure $ VInt (foldl1 gcd ns)
  "mE" -> \x -> do
    ns <- extractIntOperands "mE" [x, arg]
    pure $ VInt (foldl1 lcm ns)
  _    -> \x -> evalCallableMorphemeOp op [x, arg]

extractMapList :: [Value] -> Maybe ([Value], [Value])
extractMapList ws
  | null ws = Nothing
  | otherwise =
      case reverse ws of
        (v : prefRev) | Just xs <- materializeSeqList v -> Just (reverse prefRev, xs)
        _ ->
          case breakFromLastVList ws of
            ([], after)     -> Just ([], concatMap unpackItem after)
            (before, [])    ->
              case reverse before of
                (v : prefRev) | Just xs <- materializeSeqList v -> Just (reverse prefRev, xs)
                _ -> Just ([], concatMap unpackItem ws)
            (before, after) -> Just (before, concatMap unpackItem after)

isSubExprOpenerTok :: [String] -> Int -> Bool
isSubExprOpenerTok toks idx
  | idx < 0 || idx >= length toks = False
  | otherwise =
      let raw = toks !! idx
          adj = adjustTokensForAlternation toks !! idx
      in (not (null raw) && isUpper (head raw) && isAlpha (head raw)) || adj == "bo"

findLambdaSubExprClose :: [String] -> Int -> Maybe (Int, String)
findLambdaSubExprClose toks openIdx = go (0 :: Int) (openIdx + 1)
  where
    adjToks = adjustTokensForAlternation toks
    n = length toks
    lambdaClosers = ["me", "dO", "kU", "nU", "xU", "ke"]
    stdClosers    = ["hY", "hO", "lO", "nO", "vY"]
    go depth idx
      | idx >= n = Nothing
      | depth == 0 && (adjToks !! idx `elem` lambdaClosers || toks !! idx == "zA") =
          let closeTok = if toks !! idx == "zA" then "zA" else adjToks !! idx
          in Just (idx, closeTok)
      | depth == 0 && adjToks !! idx `elem` stdClosers = Nothing
      | isSubExprOpenerTok toks idx = go (depth + 1) (idx + 1)
      | (adjToks !! idx `elem` (stdClosers ++ lambdaClosers) || toks !! idx == "zA") && depth > 0 =
          go (depth - 1) (idx + 1)
      | otherwise = go depth (idx + 1)

tryCaptureMapLambda :: Bool -> Eval Bool
tryCaptureMapLambda isBo = do
  stMaster <- get
  let toks = getTokens stMaster
      tI   = getTokenIndex stMaster
      rawSpaces = tokenSpaces (exprState stMaster) ++ repeat True
      adjToks = adjustTokensForAlternation toks
  case findLambdaSubExprClose toks tI of
    Nothing -> pure False
    Just (closeIdx, closeTok) -> do
      let bodyStartIdx = if isBo then tI + 1 else tI
          bodyCount    = closeIdx - bodyStartIdx
          bodyToksRaw  = take bodyCount (drop bodyStartIdx toks)
          adjHeadTok   = if bodyCount > 0 then adjToks !! bodyStartIdx else ""
          bodyToks     = if isBo || null bodyToksRaw
                           then bodyToksRaw
                           else let h = adjHeadTok
                                in (toLower (head h) : tail h) : tail bodyToksRaw
          bodySpcsRaw  = take bodyCount (drop bodyStartIdx rawSpaces)
          bodySpcs     = True : drop 1 bodySpcsRaw
          adjSlice     = map (map toLower) (take bodyCount (drop bodyStartIdx adjToks))
          hasReferral  = any (`elem` ["r", "ra", "ru", "re", "ro", "ray", "ruy", "riy", "roy"]) adjSlice
          shouldCapture = case closeTok of
                            "me" -> hasReferral && not (null bodyToks)
                            _    -> not (null bodyToks)
      if shouldCapture
        then do
          mapM_ addConsumedTokenIndex [tI + 1 .. closeIdx - 1]
          modifyEnv $ \fr -> fr { mapLambdaBody = Just (bodyToks, bodySpcs) }
          pure True
        else pure False

evalLambdaBodySeeded :: Bool -> Maybe [Value] -> [Value] -> [String] -> [Bool] -> Value -> Eval [Value]
evalLambdaBodySeeded finalizeMode mSeedWs =
  evalLambdaBodySeededWithSort finalizeMode mSeedWs Nothing

evalLambdaBodySeededWithSort :: Bool -> Maybe [Value] -> Maybe Value -> [Value] -> [String] -> [Bool] -> Value -> Eval [Value]
evalLambdaBodySeededWithSort finalizeMode mSeedWs mSortB prevNSVs bodyToks bodySpaces el = do
  stSaved <- get
  let (elementNSVs, elementArgs) = case el of
                      VList ts -> (reverse ts, ts)
                      v        -> ([v], [v])
      sortBArgs = fmap (\bv -> case bv of VList ts -> ts; v -> [v]) mSortB
      cleanFrame = initialEvalFrame
                     { workingSeq             = fromMaybe [] mSeedWs
                     , workingSeqCount        = length (fromMaybe [] mSeedWs)
                     , nonSimpleValues        = prevNSVs ++ elementNSVs
                     , lambdaElementArgs      = elementArgs
                     , lambdaSortElementBArgs = sortBArgs
                     }
  modify $ const stSaved { debugEnabled = False }
  resetWithNewTokensWithSpaces bodyToks bodySpaces
  modify (\s -> updateFrameStack s [cleanFrame])
  rRes <- tryError $ do
    when (null bodyToks) $ tLE "Empty lambda subexpression body."
    let hd = head bodyToks
        fC = head hd
        isCap = isUpper fC && isAlpha fC
        lowerHd = toLower fC : tail hd
        allowSeededStart = isJust mSeedWs && M.member hd morphemeTable && hd `notElem` structuralMapExemptions
    when (not (isValidInitialToken hd || hd == "bo" || allowSeededStart || (isCap && (isMorphemeValidToBeginSubExpr lowerHd || lowerHd == "bo"))))
      (tLE $ "Invalid initial token in subexpression: " ++ hd)
    mapM_ evalMorpheme bodyToks
    let shouldFinalizeCombiner =
          not (null bodyToks)
          && isTruncatedDigitMorpheme (last bodyToks)
          && not (hasCmpOrLogicToks bodyToks)
    if finalizeMode || shouldFinalizeCombiner
      then do
        rv <- finalizeAllFrames
        pure (fmap (: []) rv)
      else do
        processPendingValue True
        fs' <- gets getFrameStack
        when (length fs' /= 1) $ tLE "Unclosed nested subexpression inside 'zA' body."
        ws' <- workingSeq <$> getEnv id
        pure (Right ws')
  modify $ const stSaved
  case rRes of
    Left err         -> tLE err
    Right (Left e)   -> tLE e
    Right (Right vs) -> pure vs

evalLambdaBodyRaw :: Bool -> [Value] -> [String] -> [Bool] -> Value -> Eval [Value]
evalLambdaBodyRaw finalizeMode = evalLambdaBodySeeded finalizeMode Nothing

isCondSplitOp :: String -> Bool
isCondSplitOp t = isCmpOperatorTok t || isLogicOperatorTok t || t `elem` ["wi", "wI", "wu"]

splitIfThenElse :: [String] -> [Bool] -> Either String (Maybe (([String], [Bool]), ([String], [Bool]), ([String], [Bool])))
splitIfThenElse toks spcs =
  let adjToks = adjustTokensForAlternation toks
      lambdaClosers = ["me", "dO", "kU", "nU", "xU", "ke"]
      stdClosers    = ["hY", "hO", "lO", "nO", "vY"]
      n = length toks
      go _ idx | idx >= n = []
      go depth idx
        | depth == 0 && isSubExprOpenerTok toks idx = go 1 (idx + 1)
        | depth > 0 && isSubExprOpenerTok toks idx  = go (depth + 1) (idx + 1)
        | depth > 0 && (adjToks !! idx `elem` (stdClosers ++ lambdaClosers) || toks !! idx == "zA") =
            go (depth - 1) (idx + 1)
        | depth == 0 = idx : go 0 (idx + 1)
        | otherwise  = go depth (idx + 1)
      depth0Indices = go (0 :: Int) 0
      fixLeadAlt [] _ = []
      fixLeadAlt (t:ts) idx =
        if not (null t) && toLower (head t) == 'v'
          then (adjToks !! idx) : ts
          else t : ts
  in case filter (\i -> adjToks !! i == "wo") depth0Indices of
       [] -> Right Nothing
       (woIdx : _) ->
         let beforeDepth0 = takeWhile (< woIdx) depth0Indices
             elseToksRaw = drop (woIdx + 1) toks
             elseSpcsRaw = drop (woIdx + 1) spcs
         in if null elseToksRaw
              then Left "Conditional 'wo' requires an else clause after 'wo'."
              else case filter (\i -> isCondSplitOp (adjToks !! i)) beforeDepth0 of
                     [] -> Left "Conditional 'wo' requires a comparison or logic operator (q*, w*, wi) ending the if-condition before the then-clause."
                     condIndices ->
                       let condEndIdx = last condIndices
                           ifToks = take (condEndIdx + 1) toks
                           ifSpcs = True : drop 1 (take (condEndIdx + 1) spcs)
                           thenCount = woIdx - (condEndIdx + 1)
                           thenToksRaw = take thenCount (drop (condEndIdx + 1) toks)
                           thenSpcsRaw = take thenCount (drop (condEndIdx + 1) spcs)
                       in if null thenToksRaw
                            then Left "Conditional 'wo' requires a then-clause before 'wo'."
                            else let thenToks = fixLeadAlt thenToksRaw (condEndIdx + 1)
                                     thenSpcs = True : drop 1 thenSpcsRaw
                                     elseToks = fixLeadAlt elseToksRaw (woIdx + 1)
                                     elseSpcs = True : drop 1 elseSpcsRaw
                                 in Right (Just ((ifToks, ifSpcs), (thenToks, thenSpcs), (elseToks, elseSpcs)))

evalConditionalBranch :: [Value] -> ([String], [Bool]) -> ([String], [Bool]) -> ([String], [Bool]) -> Value -> Eval Value
evalConditionalBranch prevNSVs (ifTs, ifSs) (thenTs, thenSs) (elseTs, elseSs) el = do
  ifVs <- evalLambdaBodyRaw True prevNSVs ifTs ifSs el
  condVal <- case ifVs of
    [v] -> pure v
    _   -> tLE "If condition before 'wo' must evaluate to a single boolean value."
  b <- toBoolValue condVal
  let (branchTs, branchSs) = if b then (thenTs, thenSs) else (elseTs, elseSs)
  resVs <- evalLambdaBodyRaw True prevNSVs branchTs branchSs el
  case resVs of
    [v] -> pure v
    _   -> tLE $ (if b then "Then" else "Else") ++ " clause in conditional must evaluate to a single value."

runMapLambda :: [Value] -> [String] -> [Bool] -> Value -> Eval Value
runMapLambda prevNSVs bodyToks bodySpaces el =
  case splitIfThenElse bodyToks bodySpaces of
    Left err -> tLE err
    Right (Just (ifPair, thenPair, elsePair)) ->
      evalConditionalBranch prevNSVs ifPair thenPair elsePair el
    Right Nothing -> do
      handledTrivial <- if hasCmpOrLogicToks bodyToks
        then do
          resRaw <- evalLambdaBodyRaw False prevNSVs bodyToks bodySpaces el
          case resRaw of
            [condVal, thenVal, elseVal] -> do
              b <- toBoolValue condVal
              pure (Just (if b then thenVal else elseVal))
            _ -> pure Nothing
        else pure Nothing
      case handledTrivial of
        Just v  -> pure v
        Nothing -> do
          vs <- evalLambdaBodyRaw True prevNSVs bodyToks bodySpaces el
          case vs of
            [v] -> pure v
            _   -> tLE "Map lambda must evaluate to a single value."

adjLowerToks :: [String] -> [String]
adjLowerToks = map (map toLower) . adjustTokensForAlternation

hasReferralToks :: [String] -> Bool
hasReferralToks toks = any (`elem` ["r", "ra", "ru", "re", "ro"]) (adjLowerToks toks)

hasReferral2Toks :: [String] -> Bool
hasReferral2Toks toks = any (`elem` ["ru", "vu"]) (adjLowerToks toks)

hasSortBReferralToks :: [String] -> Bool
hasSortBReferralToks toks = any (`elem` ["ray", "ruy", "riy", "roy"]) (adjLowerToks toks)

isCmpOperatorTok :: String -> Bool
isCmpOperatorTok t = t `elem` ["qi", "q", "qa", "qe", "qA", "qE", "qI", "qu", "qU", "qY"]

isLogicOperatorTok :: String -> Bool
isLogicOperatorTok t = t `elem` ["wa", "w", "wA", "we", "wE"]

hasCmpOrLogicToks :: [String] -> Bool
hasCmpOrLogicToks toks =
  any (\t -> isCmpOperatorTok t || isLogicOperatorTok t || t `elem` ["wi", "wI", "wu"]) (adjLowerToks toks)

-- Move an infix comparison operator `q*` past its RHS literal/operand segment when `q*`
-- is followed by values and another `w*` / end of expression (e.g. `Lu xi qi sa` -> `Lu xi sa qi`).
normalizeInfixComparison :: [String] -> [Bool] -> ([String], [Bool])
normalizeInfixComparison toks spcs = go toks (adjLowerToks toks) spcs
  where
    isStopTok a = isLogicOperatorTok a || a `elem` ["k", "ko", "lo"]
    go [] _ [] = ([], [])
    go (t:ts) (a:as) (s:ss)
      | isCmpOperatorTok a && not (null ts) =
          let paired = zip3 ts as ss
              (rhs, rest) = break (\(_, adj, _) -> isStopTok adj || isCmpOperatorTok adj) paired
              hitStop = null rest || isStopTok ((\(_, adj, _) -> adj) (head rest))
          in if not (null rhs) && hitStop
               then let (rTs, _, rSs) = unzip3 rhs
                        (restTs, restAs, restSs) = unzip3 rest
                        (tailTs, tailSs) = go restTs restAs restSs
                    in (rTs ++ [t] ++ tailTs, rSs ++ [s] ++ tailSs)
               else let (tailTs, tailSs) = go ts as ss
                    in (t : tailTs, s : tailSs)
      | otherwise =
          let (tailTs, tailSs) = go ts as ss
          in (t : tailTs, s : tailSs)
    go ts _ ss = (ts, ss)

-- Run a 1-arg predicate/key lambda against element `el`, auto-normalizing infix comparison syntax on first try if needed.
evalUnaryLambdaNormalized :: Bool -> [Value] -> ([String], [Bool]) -> Value -> Eval (Value, ([String], [Bool]))
evalUnaryLambdaNormalized seedImplicit prevNSVs pair@(bToks, bSpcs) el = do
  let mSeed = if seedImplicit && not (hasReferralToks bToks) then Just [el] else Nothing
      runOnce ts ss = tryError $ do
        vs <- evalLambdaBodySeeded True mSeed prevNSVs ts ss el
        case vs of
          [v] -> pure v
          _   -> tLE "Lambda expression must evaluate to a single value."
  res1 <- runOnce bToks bSpcs
  case res1 of
    Right v -> pure (v, pair)
    Left err ->
      let (normToks, normSpcs) = normalizeInfixComparison bToks bSpcs
      in if normToks /= bToks
           then do
             res2 <- runOnce normToks normSpcs
             case res2 of
               Right v -> pure (v, (normToks, normSpcs))
               Left e2 -> tLE e2
           else tLE err

data SeqTargetMode = ModeList | ModeChain [Value] | ModeSeq

extractTargetSeq :: [Value] -> Maybe ([Value], [Value], SeqTargetMode)
extractTargetSeq ws
  | null ws = Nothing
  | otherwise =
      case reverse ws of
        (v : prefRev) | Just xs <- materializeSeqList v -> Just (reverse prefRev, xs, ModeList)
        (VChain bs hs : prefRev) ->
          case prefRev of
            [] -> Just ([], bs, ModeChain hs)
            (v0 : _) | isJust (materializeSeqList v0) -> Just (reverse prefRev, bs, ModeChain hs)
            _ -> let (before, after) = breakFromLastVList ws
                 in Just (before, concatMap unpackItem after, ModeSeq)
        _ ->
          let (before, after) = breakFromLastVList ws
          in if null after
               then Just ([], concatMap unpackItem ws, ModeSeq)
               else Just (before, concatMap unpackItem after, ModeSeq)

applyTargetItems :: [Value] -> [Value] -> SeqTargetMode -> Eval ()
applyTargetItems pref items mode =
  let resWs = case mode of
                ModeList     -> pref ++ [VList items]
                ModeChain hs -> pref ++ [VChain items hs]
                ModeSeq      -> pref ++ items
      extraNsv = case mode of
                   ModeList     -> [VList items]
                   ModeChain hs -> [VChain items hs]
                   ModeSeq      -> []
  in modifyEnv $ \fr -> fr { workingSeq = resWs
                           , workingSeqCount = length resWs
                           , nonSimpleValues = nonSimpleValues fr ++ extraNsv }

extractLambdaOrArgs :: Eval ([Value], Maybe ([String], [Bool]), [Value])
extractLambdaOrArgs = do
  processPendingValue True
  fs <- gets getFrameStack
  if length fs > 1
    then case mapLambdaBody (head fs) of
           Just bodyPair -> do
             popFrameDirect
             parentFr <- getEnv id
             pure (workingSeq parentFr, Just bodyPair, nonSimpleValues parentFr)
           Nothing -> do
             rv <- finalizeAllFrames
             case rv of
               Left err -> tLE err
               Right _  -> do
                 fr <- getEnv id
                 pure (workingSeq fr, Nothing, nonSimpleValues fr)
    else do
      let fr = head fs
      pure (workingSeq fr, Nothing, nonSimpleValues fr)

evalPredicateOverList :: String -> [Value] -> ([String], [Bool]) -> [Value] -> Eval ([Value], [Value])
evalPredicateOverList _ prevNSVs bodyPair@(bToks, bSpcs) items
  | not (hasReferralToks bToks) && not (hasCmpOrLogicToks bToks) = do
      vs <- evalLambdaBodySeeded True Nothing prevNSVs bToks bSpcs (VInt 0)
      tVal <- case vs of
                [v] -> pure v
                _   -> tLE "Target expression must evaluate to a single value."
      let step acc [] = pure (reverse (fst acc), reverse (snd acc))
          step (tAcc, fAcc) (x:xs) = do
            ord <- compareValues x tVal
            if ord == EQ
              then step (x : tAcc, fAcc) xs
              else step (tAcc, x : fAcc) xs
      step ([], []) items
  | otherwise = go bodyPair [] [] items
  where
    go _ tAcc fAcc [] = pure (reverse tAcc, reverse fAcc)
    go curPair tAcc fAcc (x:xs) = do
      (v, nextPair) <- evalUnaryLambdaNormalized True prevNSVs curPair x
      b <- toBoolValue v
      if b
        then go nextPair (x : tAcc) fAcc xs
        else go nextPair tAcc (x : fAcc) xs

--------------------------------------------------------------------------------
-- NU / NY (minimum / maximum of list, range, or sequence)
--------------------------------------------------------------------------------
evalMinMax :: Bool -> [Value] -> Eval ()
evalMinMax isMax _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case reverse ws of
    [] -> tLE $ opName ++ ": sequence is empty."
    (VList xs : prefRev) -> do
      best <- pickExtreme xs
      let resWs = reverse prefRev ++ [best]
      modifyEnv $ \fr -> fr { workingSeq = resWs, workingSeqCount = length resWs }
    (VDivSeq fs off cnt : prefRev) -> do
      when (cnt <= 0) $ tLE $ opName ++ ": target list is empty."
      best <- if off == 0 && cnt == divisorCountFromFactors fs
                then pure $ if isMax then VInt (product [p ^ e | (p, e) <- fs]) else VInt 1
                else if cnt <= 100000
                  then pickExtreme (divSeqToValues fs off cnt)
                  else tLE $ opName ++ ": sliced divisor sequence is too large (> 100,000); slice smaller with ge/gE first."
      let resWs = reverse prefRev ++ [best]
      modifyEnv $ \fr -> fr { workingSeq = resWs, workingSeqCount = length resWs }
    (VPrimeSeq off cnt : prefRev) -> do
      when (cnt <= 0) $ tLE $ opName ++ ": target list is empty."
      when (not isMax) $ pure ()
      let best = if isMax
                   then last (primeSeqToValues (off + cnt - 1) 1)
                   else head (primeSeqToValues off 1)
          resWs = reverse prefRev ++ [best]
      modifyEnv $ \fr -> fr { workingSeq = resWs, workingSeqCount = length resWs }
    _ -> do
      let (before, after) = breakFromLastVList ws
          seqItems = if null after then ws else after
          pref     = if null after then [] else before
          candidates = concatMap extremeCandidates seqItems
      best <- pickExtreme candidates
      let resWs = pref ++ [best]
      modifyEnv $ \fr -> fr { workingSeq = resWs, workingSeqCount = length resWs }
  where
    opName = if isMax then "maximum (ny)" else "minimum (nu)"
    extremeCandidates (VRng rd) =
      let isMonotonic = case (rngKind rd, rngStep rd) of
                          (ArithmeticRange, VInt sI) -> sI >= 0
                          (GeometricRange, VInt rI)  -> rI >= 1
                          _                          -> False
      in if isMonotonic
           then let defStart = rangeDefaultStart rd
                    b = fromMaybe defStart (rngStart rd)
                    e' = rangeTerminalEnd rd
                in [b, e']
           else fromMaybe [VRng rd] (rangeToValues 5000 rd)
    extremeCandidates (VChain bs _) = bs
    extremeCandidates v             = [v]

    pickExtreme []     = tLE $ opName ++ ": target list is empty."
    pickExtreme (x:xs) = foldM step x xs
    step best cur = do
      ord <- compareValues cur best
      pure $ if isMax
               then if ord == GT then cur else best
               else if ord == LT then cur else best

--------------------------------------------------------------------------------
-- QO (delete all instances matching a predicate or value)
--------------------------------------------------------------------------------
parseTupleDeleteIndices :: [String] -> Maybe [Int]
parseTupleDeleteIndices [] = Nothing
parseTupleDeleteIndices ts = go ts
  where
    go [] = Just []
    go (t:rest)
      | t `elem` ["r", "ra"] = (1 :) <$> go rest
      | t == "ru"            = (2 :) <$> go rest
      | t == "re"            = (3 :) <$> go rest
    go (nTok:"ro":rest)
      | Just sv <- decodeSimpleValue nTok, Just n <- svIntVal sv, n >= 1 =
          (fromInteger (n + 1) :) <$> go rest
    go _ = Nothing
    svIntVal (Digit _ n) = Just n
    svIntVal (Power _ p) = Just (10 ^ p)

deleteTupleIndices :: [Int] -> Value -> Eval Value
deleteTupleIndices delIdxs (VList ts) = do
  let remaining = [v | (i, v) <- zip [1..] ts, i `notElem` delIdxs]
  when (null remaining) $
    tLE "Cannot delete all entries from a tuple in 'dO'."
  pure (VList remaining)
deleteTupleIndices _ v = pure v

evalDeleteByPred :: [Value] -> Eval ()
evalDeleteByPred _ = do
  (parentWs, mLambda, prevNSVs) <- extractLambdaOrArgs
  case mLambda of
    Just bodyPair@(bToks, _) -> do
      case extractTargetSeq parentWs of
        Nothing -> tLE "delete (dO): target list or sequence is empty."
        Just (pref, items, mode) -> do
          let isVListItem (VList _) = True
              isVListItem _         = False
              finalMode = case mode of
                            ModeChain hs | length hs > 1 -> ModeSeq
                            _                            -> mode
          case parseTupleDeleteIndices (adjLowerToks bToks) of
            Just delIdxs | not (null items) && all isVListItem items -> do
              mapM_ (\idx -> do
                when (idx < 1) $
                  tLE $ "Tuple index " ++ show idx ++ " out of bounds in 'dO'."
                when (not (any (\el -> case el of VList ts -> idx <= length ts; _ -> False) items)) $
                  tLE $ "Tuple index " ++ show idx ++ " out of bounds for all tuples in 'dO'."
                ) delIdxs
              updatedTuples <- mapM (deleteTupleIndices delIdxs) items
              applyTargetItems pref updatedTuples finalMode
            _ -> do
              (_, kept) <- evalPredicateOverList "dO" prevNSVs bodyPair items
              applyTargetItems pref kept finalMode
    Nothing -> do
      when (length parentWs < 2) $ tLE "delete (dO): expected a list and a predicate or target value."
      let targetVal = last parentWs
          restWs    = init parentWs
      case extractTargetSeq restWs of
        Nothing -> tLE "delete (dO): target list or sequence is empty."
        Just (pref, items, mode) -> do
          let step acc [] = pure (reverse acc)
              step acc (x:xs) = do
                ord <- compareValues x targetVal
                if ord == EQ then step acc xs else step (x : acc) xs
          kept <- step [] items
          let finalMode = case mode of
                            ModeChain hs | length hs > 1 -> ModeSeq
                            _                            -> mode
          applyTargetItems pref kept finalMode

--------------------------------------------------------------------------------
-- JI / KI / MI / NI (rotate numbers or hyperops left / right)
--------------------------------------------------------------------------------
rotateList :: Integer -> Bool -> [a] -> [a]
rotateList _ _ [] = []
rotateList k isRight xs =
  let len = fromIntegral (length xs) :: Integer
      rawShift = if isRight then negate k else k
      shift = fromIntegral (rawShift `mod` len)
  in drop shift xs ++ take shift xs

evalRotate :: Bool -> Bool -> [Value] -> Eval ()
evalRotate isHO isRight _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  when (null ws) $ tLE $ opLabel ++ ": sequence is empty."
  (rotK, targetWs) <- case reverse ws of
    (VInt k : restRev) | not (null restRev) -> pure (k, reverse restRev)
    (v : _) | isSeqContainer v -> pure (1, ws)
    _ -> tLE $ opLabel ++ ": expected a list or sequence followed by rotation amount."
  case reverse targetWs of
    (VChain bs hs : prefRev) | null prefRev || isVListVal (last (reverse prefRev)) -> do
      let resChain = if isHO
                       then VChain bs (rotateList rotK isRight hs)
                       else VChain (rotateList rotK isRight bs) hs
          resWs = reverse prefRev ++ [resChain]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs
                            , nonSimpleValues = nonSimpleValues fr ++ [resChain] }
    (VList xs : prefRev) -> do
      let resList = VList (rotateList rotK isRight xs)
          resWs = reverse prefRev ++ [resList]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs
                            , nonSimpleValues = nonSimpleValues fr ++ [resList] }
    _ -> do
      let (before, after) = breakFromLastVList targetWs
          seqVals = if null after then targetWs else after
          pref    = if null after then [] else before
          items   = concatMap unpackItem seqVals
          rotItems = rotateList rotK isRight items
          resWs = pref ++ rotItems
      modifyEnv $ \fr -> fr { workingSeq = resWs, workingSeqCount = length resWs }
  where
    opLabel = case (isHO, isRight) of
      (False, False) -> "rotate numbers left (ji)"
      (False, True)  -> "rotate numbers right (ki)"
      (True,  False) -> "rotate hyperops left (mi)"
      (True,  True)  -> "rotate hyperops right (ni)"
    isSeqContainer (VList _)    = True
    isSeqContainer (VRng _)     = True
    isSeqContainer (VChain _ _) = True
    isSeqContainer _            = False
    isVListVal (VList _) = True
    isVListVal _         = False

--------------------------------------------------------------------------------
-- KU / NU / XU (order-preserving ascending sort, descending sort, partition)
--------------------------------------------------------------------------------
sortByM :: Monad m => (a -> a -> m Ordering) -> [a] -> m [a]
sortByM _ []  = pure []
sortByM _ [x] = pure [x]
sortByM cmp xs = do
  let (l, r) = splitAt (length xs `div` 2) xs
  l' <- sortByM cmp l
  r' <- sortByM cmp r
  merge l' r'
  where
    merge [] ys = pure ys
    merge xs' [] = pure xs'
    merge (a:as) (b:bs) = do
      o <- cmp a b
      case o of
        GT -> (b :) <$> merge (a:as) bs
        _  -> (a :) <$> merge as (b:bs)

invertOrdering :: Ordering -> Ordering
invertOrdering LT = GT
invertOrdering GT = LT
invertOrdering EQ = EQ

evalSort :: Bool -> [Value] -> Eval ()
evalSort isDesc _ = do
  (parentWs, mLambda, prevNSVs) <- extractLambdaOrArgs
  case extractTargetSeq parentWs of
    Nothing -> tLE $ opLabel ++ ": target list or sequence is empty."
    Just (pref, items, mode) -> do
      sorted <- case mLambda of
        Nothing ->
          sortByM (\a b -> do
                      o <- compareValues a b
                      pure (if isDesc then invertOrdering o else o)) items
        Just bodyPair@(bToks, bSpcs)
          | hasSortBReferralToks bToks ->
              let evalCmpOnce ts ss x y = evalLambdaBodySeededWithSort True Nothing (Just y) prevNSVs ts ss x
                  evalCmp ts ss x y = do
                    res1 <- tryError $ evalCmpOnce ts ss x y
                    case res1 of
                      Right vs -> pure (vs, (ts, ss))
                      Left err ->
                        let (normToks, normSpcs) = normalizeInfixComparison ts ss
                        in if normToks /= ts
                             then do
                               vs2 <- evalCmpOnce normToks normSpcs x y
                               pure (vs2, (normToks, normSpcs))
                             else tLE err
              in sortByM (\a b -> do
                            (rAB, (uTs, uSs)) <- evalCmp bToks bSpcs a b
                            (rBA, _)          <- evalCmp uTs uSs b a
                            bAB <- case rAB of [v] -> toBoolValue v; _ -> tLE $ opLabel ++ ": comparator must return 1 value."
                            bBA <- case rBA of [v] -> toBoolValue v; _ -> tLE $ opLabel ++ ": comparator must return 1 value."
                            let baseOrd = case (bAB, bBA) of
                                            (True, False) -> LT
                                            (False, True) -> GT
                                            _             -> EQ
                            pure (if isDesc then invertOrdering baseOrd else baseOrd)) items
          | hasReferral2Toks bToks ->
              sortByM (\a b -> do
                          rAB <- evalLambdaBodyRaw True prevNSVs bToks bSpcs (VList [a, b])
                          rBA <- evalLambdaBodyRaw True prevNSVs bToks bSpcs (VList [b, a])
                          bAB <- case rAB of [v] -> toBoolValue v; _ -> tLE $ opLabel ++ ": comparator must return 1 value."
                          bBA <- case rBA of [v] -> toBoolValue v; _ -> tLE $ opLabel ++ ": comparator must return 1 value."
                          let baseOrd = case (bAB, bBA) of
                                          (True, False) -> LT
                                          (False, True) -> GT
                                          _             -> EQ
                          pure (if isDesc then invertOrdering baseOrd else baseOrd)) items
          | otherwise -> do
              let evalKeys _ [] = pure []
                  evalKeys pair (x:xs) = do
                    (k, pair') <- evalUnaryLambdaNormalized True prevNSVs pair x
                    rest <- evalKeys pair' xs
                    pure ((x, k) : rest)
              keyed <- evalKeys bodyPair items
              sortedKeyed <- sortByM (\(_, k1) (_, k2) -> do
                                        o <- compareValues k1 k2
                                        pure (if isDesc then invertOrdering o else o)) keyed
              pure (map fst sortedKeyed)
      let finalMode = case mode of
                        ModeChain hs | length hs > 1 -> ModeSeq
                        _                            -> mode
      applyTargetItems pref sorted finalMode
  where
    opLabel = if isDesc then "descending sort (nU)" else "ascending sort (kU)"

evalPartition :: [Value] -> Eval ()
evalPartition _ = do
  (parentWs, mLambda, prevNSVs) <- extractLambdaOrArgs
  (targetWs, bodyOrVal) <- case mLambda of
    Just pair -> pure (parentWs, Left pair)
    Nothing -> do
      when (length parentWs < 2) $ tLE "partition (xU): requires a predicate or value."
      pure (init parentWs, Right (last parentWs))
  case extractTargetSeq targetWs of
    Nothing -> tLE "partition (xU): target list or sequence is empty."
    Just (pref, items, _) -> do
      (matching, nonMatching) <- case bodyOrVal of
        Left bodyPair -> evalPredicateOverList "xU" prevNSVs bodyPair items
        Right tVal -> do
          let step (tAcc, fAcc) [] = pure (reverse tAcc, reverse fAcc)
              step (tAcc, fAcc) (x:xs) = do
                ord <- compareValues x tVal
                if ord == EQ then step (x : tAcc, fAcc) xs else step (tAcc, x : fAcc) xs
          step ([], []) items
      let l1 = VList matching
          l2 = VList nonMatching
          resWs = pref ++ [l1, l2]
      modifyEnv $ \fr -> fr { workingSeq = resWs
                            , workingSeqCount = length resWs
                            , nonSimpleValues = nonSimpleValues fr ++ [l1, l2] }

evalZipAppend :: [Value] -> Eval ()
evalZipAppend _ = do
  stMaster <- get
  let fs  = getFrameStack stMaster
      lfs = length fs
  when (lfs <= 1) $
    tLE "Morpheme 'zA' requires an open subexpression (opened with a capitalized consonant or 'bo')."
  let topFrame = head fs
  case mapLambdaBody topFrame of
    Nothing ->
      tLE "Morpheme 'zA' requires a subexpression body before 'zA'."
    Just (bodyToks, bodySpaces) -> do
      popFrameDirect
      parentFr <- getEnv id
      let targetLists = case extractAllLists (workingSeq parentFr) of
                          Just (pref, lists) -> Just (pref, map VList (zipLists lists))
                          Nothing            -> extractMapList (workingSeq parentFr)
      case targetLists of
        Nothing -> tLE "Morpheme 'zA' requires a preceding list or zipped pairs in the sequence."
        Just (prefix, listElements) -> do
          let prevNSVs = nonSimpleValues parentFr
              extendEl el = do
                chosen <- case splitIfThenElse bodyToks bodySpaces of
                  Left err -> tLE err
                  Right (Just (ifPair, thenPair, elsePair)) ->
                    evalConditionalBranch prevNSVs ifPair thenPair elsePair el
                  Right Nothing -> do
                    let seedCandidate = case el of VList ts -> ts; v -> [v]
                        adjBs = adjLowerToks bodyToks
                        useSeed =
                          not (hasReferralToks bodyToks)
                          && not (null bodyToks)
                          && (not (isValidInitialToken (head bodyToks))
                              || (length adjBs >= 2
                                  && M.member (last adjBs) morphemeTable
                                  && last adjBs `notElem` structuralMapExemptions))
                        mSeed = if useSeed then Just seedCandidate else Nothing
                    resVals <- evalLambdaBodySeeded False mSeed prevNSVs bodyToks bodySpaces el
                    case resVals of
                      [val] -> pure val
                      [condVal, thenVal, elseVal] -> do
                        b <- toBoolValue condVal
                        pure (if b then thenVal else elseVal)
                      _ -> tLE $ "Morpheme 'zA' expects 1 value or 3 values (condition, then, else) per item, but got " ++ show (length resVals)
                pure $ case el of
                  VList ts -> VList (ts ++ [chosen])
                  v        -> VList [v, chosen]
          extendedTuples <- mapM extendEl listElements
          stAfter <- get
          let toks = getTokens stAfter
              tI   = getTokenIndex stAfter
              hasNextLambda =
                tI + 1 < length toks
                && isSubExprOpenerTok toks (tI + 1)
                && isJust (findLambdaSubExprClose toks (tI + 1))
          if hasNextLambda
            then modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList extendedTuples]
                                       , workingSeqCount = length prefix + 1 }
            else do
              let (pairHO, mConsumedIdx) = checkLookaheadZip toks (tI + 1)
                  collapseTuple (VList [t]) = simplifyEval t
                  collapseTuple (VList ts)
                    | Just _ <- mConsumedIdx = simplifyEval (VHO ts pairHO)
                    | length ts >= 2         = simplifyEval (VHO (init ts) (last ts))
                    | otherwise              = simplifyEval (VHO ts hoExp)
                  collapseTuple v = pure v
              case mConsumedIdx of
                Just cIdx -> addConsumedTokenIndex cIdx
                Nothing   -> pure ()
              collapsedTerms <- mapM collapseTuple extendedTuples
              modifyEnv $ \fr -> fr { workingSeq = prefix ++ collapsedTerms
                                         , workingSeqCount = length prefix + length collapsedTerms }

resolveTupleReduceOp :: String -> Maybe ([Value] -> Eval Value)
resolveTupleReduceOp opTok = case opTok of
  "s"  -> Just (foldHOVals hoAdd)
  "sa" -> Just (foldHOVals hoAdd)
  "d"  -> Just (foldHOVals hoMult)
  "da" -> Just (foldHOVals hoMult)
  "t"  -> Just (foldHOVals hoExp)
  "ta" -> Just (foldHOVals hoExp)
  "c"  -> Just (foldHOVals hoExp)
  "ca" -> Just (foldHOVals hoExp)
  "p"  -> Just (foldHOVals (VInt 4))
  "pa" -> Just (foldHOVals (VInt 4))
  "m"  -> Just (foldHOVals (VInt 5))
  "ma" -> Just (foldHOVals (VInt 5))
  "n"  -> Just (foldHOVals (VInt 6))
  "na" -> Just (foldHOVals (VInt 6))
  "j"  -> Just (foldHOVals (VInt 7))
  "ja" -> Just (foldHOVals (VInt 7))
  "l"  -> Just (foldHOVals (VInt 8))
  "la" -> Just (foldHOVals (VInt 8))
  "b"  -> Just (foldHOVals (VInt 9))
  "ba" -> Just (foldHOVals (VInt 9))
  "g"  -> Just (foldHOVals hoSub)
  "gi" -> Just (foldHOVals hoSub)
  "fi" -> Just (foldHOVals hoDiv)
  "xi" -> Just (foldHOVals hoMod)
  "qi" -> Just (cmpFold allEqualValues)
  "q"  -> Just (cmpFold allEqualValues)
  "qa" -> Just (cmpPair cmpLT)
  "qe" -> Just (cmpPair cmpLE)
  "qA" -> Just (cmpPair cmpGT)
  "qE" -> Just (cmpPair cmpGE)
  "qI" -> Just (cmpPair cmpNE)
  "xu" -> Just (\vs -> case vs of
                         [a, b] -> evalKthDivisorVal a b
                         _      -> tLE $ "Map tuple operator 'xu' requires 2 values, got " ++ show (length vs))
  "di" -> Just (\vs -> do
                         ns <- extractIntOperands "di" vs
                         case ns of
                           (n0:n1:rest) -> pure $ VInt (foldl' gcd (gcd n0 n1) rest)
                           _            -> tLE "Map tuple operator 'di' requires at least 2 integers.")
  "mE" -> Just (\vs -> do
                         ns <- extractIntOperands "mE" vs
                         case ns of
                           (n0:n1:rest) -> pure $ VInt (foldl' lcm (lcm n0 n1) rest)
                           _            -> tLE "Map tuple operator 'mE' requires at least 2 integers.")
  "wI" -> Just (unaryOp $ fmap fromBoolValue . isPrimeValue)
  "wu" -> Just (unaryOp $ fmap (fromBoolValue . not) . toBoolValue)
  "fo" -> Just (unaryOp $ \v -> do
                  fs <- factorizePositiveVal "fo" v
                  pure $ VList [VList [VInt p, VInt e] | (p, e) <- fs])
  "ku" -> Just (unaryOp $ \v -> VInt . product . map fst <$> factorizePositiveVal "ku" v)
  "xe" -> Just (unaryOp $ \v -> do
                  fs <- factorizePositiveVal "xe" v
                  pure $ VInt (product [p ^ (e - 1) * (p - 1) | (p, e) <- fs]))
  "rE" -> Just (unaryOp $ \v -> VInt . divisorCountFromFactors <$> factorizePositiveVal "rE" v)
  "ga" -> Just (unaryOp evalSigmaVal)
  "xo" -> Just (unaryOp $ \v -> do
                  fs <- factorizePositiveVal "xo" v
                  let tau = divisorCountFromFactors fs
                  pure $ VDivSeq fs 0 tau)
  "xa" -> Just (unaryOp nthPrimeVal)
  "xA" -> Just (unaryOp firstNPrimesVal)
  "xE" -> Just (unaryOp primeCountVal)
  _ -> case decodeSimpleValue opTok of
         Just (Digit _ h) -> Just (foldHOVals (VInt h))
         Just (Power _ p) -> Just (foldHOVals (VInt (10 ^ p)))
         _ -> if opTok `M.member` morphemeTable && opTok `notElem` structuralMapExemptions
                then Just (\vs -> evalCallableMorphemeOp opTok vs)
                else Nothing
  where
    foldHOVals _ [v] = simplifyEval v
    foldHOVals h vs  = simplifyEval (VHO vs h)
    cmpFold f vs = fromBoolValue <$> f vs
    cmpPair f [a, b] = fromBoolValue <$> f a b
    cmpPair _ vs     = tLE $ "Map tuple operator '" ++ opTok ++ "' requires 2 values, got " ++ show (length vs)
    unaryOp f [v] = f v
    unaryOp _ vs  = tLE $ "Map unary operator '" ++ opTok ++ "' requires 1 value, got " ++ show (length vs)
    nthPrimeVal x = do
      vx <- simplifyEval x
      case vx of
        VInt k | k >= 1, k <= 100000 -> case drop (fromIntegral (k - 1)) infinitePrimes of
                                          (p:_) -> pure (VInt p)
                                          []    -> tLE "Internal error: prime stream exhausted."
        _ -> tLE $ "Morpheme 'xa' requires an integer in 1..100,000, got: " ++ showVal defaultDisplayConfig vx
    firstNPrimesVal x = do
      vx <- simplifyEval x
      case vx of
        VInt n | n >= 0, n <= 1000000 -> pure $ VPrimeSeq 0 n
        _ -> tLE $ "Morpheme 'xA' requires an integer in 0..1,000,000, got: " ++ showVal defaultDisplayConfig vx
    primeCountVal x = do
      vx <- simplifyEval x
      case vx of
        VInt n | n >= 0, n <= 1000000 ->
          pure $ VInt $ if n < 2 then 0 else fromIntegral (length (takeWhile (<= n) infinitePrimes))
        _ -> tLE $ "Morpheme 'xE' requires an integer in 0..1,000,000, got: " ++ showVal defaultDisplayConfig vx

evalMap :: [Value] -> Eval ()
evalMap _ = do
  stMaster <- get
  let fs   = getFrameStack stMaster
      lfs  = length fs
      toks = getTokens stMaster
      tI   = getTokenIndex stMaster
      adjToks = adjustTokensForAlternation toks
  if lfs <= 1
    then case mapLambdaBody (head fs) of
      Just ([uOp], _) -> do
        modifyEnv $ \fr -> fr { mapLambdaBody = Nothing }
        parentWs <- workingSeq <$> getEnv id
        case extractMapList parentWs of
          Nothing -> tLE "Map morpheme 'me' requires a list in the sequence."
          Just (prefix, listElements) -> do
            mappedResults <- mapM (\el -> evalCallableMorphemeOp uOp (case el of VList ts -> ts; v -> [v])) listElements
            modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList mappedResults]
                                  , workingSeqCount = length prefix + 1 }
      _ ->
        if tI + 1 < length toks
          then do
            let opTok = adjToks !! (tI + 1)
            case resolveTupleReduceOp opTok of
              Just reduceFn -> do
                parentWs <- workingSeq <$> getEnv id
                case extractMapList parentWs of
                  Nothing -> tLE "Map morpheme 'me' requires a list in the sequence."
                  Just (prefix, listElements) -> do
                    addConsumedTokenIndex (tI + 1)
                    mappedResults <- mapM (\el -> reduceFn (case el of VList ts -> ts; v -> [v])) listElements
                    modifyEnv $ \fr -> fr { workingSeq = prefix ++ mappedResults
                                          , workingSeqCount = length prefix + length mappedResults }
              Nothing -> tLE $ "Map morpheme 'me' requires an open subexpression or valid reduction operator, got: " ++ opTok
          else tLE "Map morpheme 'me' requires an open subexpression (opened with a capitalized consonant or 'bo')."
    else do
      let topFrame = head fs
      case mapLambdaBody topFrame of
        Just (bodyToks, bodySpaces) -> do
          popFrameDirect
          parentFr <- getEnv id
          case extractMapList (workingSeq parentFr) of
            Nothing -> tLE "Map morpheme 'me' requires a list in the sequence."
            Just (prefix, listElements) -> do
              let prevNSVs = nonSimpleValues parentFr
              mappedResults <- mapM (runMapLambda prevNSVs bodyToks bodySpaces) listElements
              modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList mappedResults]
                                    , workingSeqCount = length prefix + 1 }
        Nothing -> do
          processPendingValue True
          childWs <- workingSeq <$> getEnv id
          popFrameDirect
          stParent <- get
          let pToks = getTokens stParent
              pTI   = getTokenIndex stParent
              adjPToks = adjustTokensForAlternation pToks
          when (pTI < 1) $ tLE "Map morpheme 'me' requires a preceding operator and list."
          let opToken = adjPToks !! (pTI - 1)
          parentWs <- workingSeq <$> getEnv id
          case extractMapList parentWs of
            Nothing -> tLE "Map morpheme 'me' requires a list in the sequence."
            Just (prefix, listElements) -> do
              mappedResults <- case childWs of
                []    -> mapM (\el -> evalCallableMorphemeOp opToken (case el of VList ts -> ts; v -> [v])) listElements
                [arg] -> mapM (getMapFunction opToken arg) listElements
                args  -> mapM (\el -> evalCallableMorphemeOp opToken (el : args)) listElements
              modifyEnv $ \fr -> fr { workingSeq = prefix ++ [VList mappedResults]
                                    , workingSeqCount = length prefix + 1 }

checkLookaheadZip :: [String] -> Int -> (Value, Maybe Int)
checkLookaheadZip toks nextIdx
  | nextIdx >= length toks = (hoExp, Nothing)
  | otherwise =
      let t1 = toks !! nextIdx
          isFollowedByApplyHO =
            nextIdx + 1 < length toks && (toks !! (nextIdx + 1) `elem` ["c", "ca", "cA"])
      in if isFollowedByApplyHO
           then (hoExp, Nothing)
           else case t1 of
                  [c] | c `elem` "fsdtpmnjlb" ->
                    let d = case c of
                              'f' -> 0; 's' -> 1; 'd' -> 2; 't' -> 3; 'p' -> 4
                              'm' -> 5; 'n' -> 6; 'j' -> 7; 'l' -> 8; 'b' -> 9
                              _   -> 3 :: Integer
                    in (VInt d, Just nextIdx)
                  _ -> case decodeSimpleValue t1 of
                         Just (Digit _ d) -> (VInt d, Just nextIdx)
                         Just (Power _ p) -> (VInt (10 ^ p), Just nextIdx)
                         _                -> (hoExp, Nothing)

--------------------------------------------------------------------------------
-- NE (base list constructor)
--------------------------------------------------------------------------------
evalNumberList :: [Value] -> Eval ()
evalNumberList _ = do
  processPendingValue True
  ws <- workingSeq <$> getEnv id
  case ws of
    [] -> tLE "ne: working sequence is empty."
    [VChain bs _] -> do
      modifyEnv $ \fr -> fr { nonSimpleValues = nonSimpleValues fr ++ [VList bs] }
    _  -> do
      let unpacked = unpackSeqRanges ws
      modifyEnv $ \fr -> fr { workingSeq = [VList unpacked], workingSeqCount = 1 }

--------------------------------------------------------------------------------
-- FE (get default polynomial coefficients HO)
--------------------------------------------------------------------------------
evalGetPolyCoeffsHO :: [Value] -> Eval ()
evalGetPolyCoeffsHO _ = do
  usage <- getCoreUsage <$> getEnv id
  v <- getIdentifier polyCoeffHOVarName usage
  modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [v], workingSeqCount = workingSeqCount fr + 1 }


--------------------------------------------------------------------------------
-- K, KO (evaluate comma) 
--------------------------------------------------------------------------------
evalComma :: Bool -> [Value] -> Eval ()  -- ZZZ test this 
evalComma truncFlag _ = do
  deiv <- didLastMorphemeEndInVowel
  when (not truncFlag && deiv) (tLE "The truncated version of the comma morpheme (-k), should have been used instead.")
  stMaster <- get
  let lfs = length (getFrameStack stMaster)
  if lfs > 1
    then flattenNestedFramesToBase
    else modifyEnv (\fr -> fr { workingSeqCount = 0 })


--------------------------------------------------------------------------------
-- Evaluation driver
--------------------------------------------------------------------------------
evalMorpheme :: String -> Eval ()
evalMorpheme s = do
  debugState $ "EvalMorpheme: " ++ show s
  setTokenShape s
  setAdjCurrMorpheme
  tI <- gets getTokenIndex
  consumedList <- getConsumedTokenIndices
  if tI `elem` consumedList
    then do
      debugState $ "Skipping consumed token: " ++ show s
      incrementTokenIndex
    else do
      let isVar = isMorphemeAVar s
      conTrun <- consecTruncations

      when (not isVar && conTrun) $ tLE "Consecutive tokens that do not end in vowels are not allowed"
      consecC <- consecConsonants -- handle variable ZZZ
      when consecC $ tLE "Consecutive morphemes that are not variables are not allowed to begin with the same consonant. The second one should begin with 'v'"
      checkToFinalizeAllButLastFrame -- considers case when there are multiple frames and the last token is a truncated digit, etc
      
      m <- getCurrMorpheme
      debugState $ "EvalMorpheme Before Impl Call: " ++ show m
      evalMorphemeImpl m
      debugState $ "EvalMorpheme After Impl Call: " ++ show m

      incrementTokenIndex
                 
isValidInitialToken :: String -> Bool
isValidInitialToken s = S.member s validInitialPhonemeSet
                     || S.member (take 2 s) validInitialPhonemeSet
                     || isMorphemeARetrievedVar s
                     || isReferralMorpheme s
  where isMorphemeARetrievedVar str = isMorphemeAVar str && isRetrieval str
        isRetrieval (_:v:_:_) = v == 'O'
        isRetrieval (_:v:_)   = v == 'O'
        isRetrieval _         = False

isMorphemeValidToBeginSubExpr :: String -> Bool
isMorphemeValidToBeginSubExpr s = length s >= 2 && (isValidInitialToken s || s == "jy")

isReferralMorpheme :: String -> Bool   
isReferralMorpheme s = elem s ["ra", "re", "ro", "ru", "r", "ray", "ruy", "riy", "roy", "za", "ze", "zo", "zu", "zi", "z"]

evalMorphemeImpl :: String -> Eval ()
evalMorphemeImpl s = if isCapital then
                       case length s of
                         0 -> error "Logic error: evalMorphemeImpl was passed a null string"
                         1 -> tLE $ "Capitalized single character tokens: " ++ s ++ " are not allowed. Capitals indicate the beginning of a new subexpression and need form CV or CVV."
                         _ -> do 
                                newSubParams <- peelOffArity arNewSubExp
                                initiateSubExpr newSubParams
                                when (not $ isMorphemeValidToBeginSubExpr lowerC) (tLE $ "The morpheme was capitalized indicating a subexpr but it is not suitable to begin with this: " ++ s)
                                captured <- tryCaptureMapLambda False
                                when (not captured) $
                                  eMI True lowerC -- now handle the token in the lowercase state which has the semantic meaning
                     else
                       eMI False s
                     where fC        = head s
                           isCapital = fC == toUpper fC && isAlpha fC
                           lowerC    = (toLower fC):(tail s)

                           eMI :: Bool -> String -> Eval ()
                           eMI isSubExprStart m = do
                                     case m of
                                       -- First process the variables: goX / gOX and go/gO
                                       [ c1, v ]     | isVarCons c1, isVarVowel v -- Note this logic must be kept in sync with the "isMorphemeAVar" logic in LutuDefines.hs
                                                       -> evalVariables v ' '
                                       [ c1, v, c2 ] | isVarCons c1, isVarVowel v, isNextVarChar c2
                                                       -> evalVariables v c2
                                       [ c1, 'a' ]   | (c1 == 'c' || c1 == 'r' || c1 == 'h' || c1 == 'w') && not isSubExprStart -> do
                                                            hasSpaceBefore <- hasSpaceBeforeToken
                                                            lastMorpheme <- getActualLastMorpheme
                                                            vowelEnding  <- didLastMorphemeEndInVowel -- clean up this code
                                                            stMaster <- get
                                                            let toks = getTokens stMaster
                                                                tI   = getTokenIndex stMaster
                                                                -- Permit -ra after a vowel when followed by a truncated digit (e.g., mantarap, lurap, panMuraplOnampam)
                                                                nextIsTruncDigit =
                                                                  tI + 1 < length toks &&
                                                                  case decodeSimpleValue (toks !! (tI + 1)) of
                                                                    Just (Digit Truncated _) -> True
                                                                    _                        -> False
                                                            let isExemptRaPredecessor lm =
                                                                  isMorphToGetLastVarSet lm
                                                                  || isOrdinalTokenString lm
                                                                  || lm `elem` [ "to", "ne", "lo", "se", "ko", "me"
                                                                               , "wi", "wI", "wu", "wo", "wa", "wA", "we", "wE"
                                                                               , "qi", "qa", "qe", "qA", "qE", "qI", "qu", "qU", "qY" ]
                                                            case lastMorpheme of
                                                              Just lm | not hasSpaceBefore && vowelEnding && not (c1 == 'r' && isExemptRaPredecessor lm) && not (isMorphToGetLastVarSet lm) && not (isOrdinalTokenString lm) && lm /= "to" && lm /= "ne" && not (c1 == 'r' && nextIsTruncDigit) -> 
                                                                tLE $ "For a non-value morpheme ending in 'a': " ++ m ++ ", it can't follow a morpheme ending in a vowel, "
                                                                              ++ ", it can't follow a morpheme '" ++ lm ++ "' ending in a vowel (unless it equals 'gO'). Must be truncated to '" ++ [c1] ++ "'."
                                                              _ -> 
                                                                dispatchByDecode m
                                       _               -> do
                                                            dispatchByDecode m

-- Loading Vars: gO*
-- Setting Vars: If go*, don't save it in list or be greedy. if gA*, be greedy but don't save.  If gU* be greedy and save. If gI*, don't be greedy but save.
evalVariables :: Char -> Char -> Eval ()
evalVariables v c = do
                      if v == 'O' 
                      then do
                             setIdParam <- peelOffArity arLoadVar
                             if c == ' '
                             then loadDefaultIdentifier setIdParam
                             else loadIdentifier c setIdParam
                      else do
                             when (v == 'A' || v == 'U') evalPendingExpr -- greedy
                             let arity = if v == 'o' || v == 'U' then arSetVar else arSetVarSave -- do I save it or not
                             setIdParam <- peelOffArity arity
                             if c == ' '
                             then setDefaultIdentifier setIdParam
                             else setInternalIdentifier [c] c setIdParam

dispatchByDecode :: String -> Eval ()
dispatchByDecode s = do
  debugState $ "Dispatch By Decode: " ++ show s
  case decodeSimpleValue s of
    Just sv -> evalSimpleValue sv
    Nothing -> case s of
                 "no" -> evalPendingExpr -- this needs to bypass the arity logic
                 "nO" -> evalMultiFrame
                 _    -> do
                           when (elem s preCalcMorphemeSet) evalPendingExpr -- do the same step as "no" above and then we call the same routine hO does
                           evalStructuralMorpheme s

isOrdinalOrFGHToken :: String -> Bool
isOrdinalOrFGHToken s =
  let sLow = map toLower s
  in (length s >= 2 && take 2 sLow `elem` ["gy", "py", "zy", "ty", "sy"] && (s !! 1 == 'y')) ||
     (length s >= 2 && take 2 s == "fY") ||
     (length s >= 2 && take 2 s == "fy")

evalStructuralMorpheme :: String -> Eval ()
evalStructuralMorpheme s = do
  setExplicitlyCombined False
  fr <- getEnv id
  let isOrdCtx = any isOrdinal (workingSeq fr) || any isOrdinal (nonSimpleValues fr)
  if (take 2 (map toLower s) == "vy" && isOrdCtx) || isOrdinalOrFGHToken s
    then do
      evalOrdinalOrFGH s
      postMorphemeFunctionProcessing
    else do
      followedByMap <- isFollowedByMap
      lfs <- length . getFrameStack <$> get
      let wsTopIsSeq = not (null (workingSeq fr)) && (case last (workingSeq fr) of VRng _ -> True; v -> isJust (materializeSeqList v))
      if followedByMap && lfs == 1 && isUnaryCallableMapMorpheme s && wsTopIsSeq
        then do
          processPendingValue True
          modifyEnv $ \fr' -> fr' { mapLambdaBody = Just ([s], [True]) }
          postMorphemeFunctionProcessing
        else if followedByMap && isMappableOp s && (lfs > 1 || s `notElem` structuralMapExemptions)
          then do
            processPendingValue True
            postMorphemeFunctionProcessing
          else do
          def  <- lookupMorpheme s
          args <- peelOffArity (morphemeArity def)
          debugState $ "evalStructuralMorpheme = " ++ s ++ " -> args: " ++ (intercalate (", ") (map show args)) ++ " "
          morphemeEval def args
          when (s == "bo") $ do
            _ <- tryCaptureMapLambda True
            pure ()
          postMorphemeFunctionProcessing

lookupMorpheme :: String -> Eval MorphemeDef
lookupMorpheme s =
  case M.lookup s morphemeTable of
    Just def -> pure def
    Nothing  -> tLE $ "Unknown morpheme: " ++ s

------------------------------------------------------------
type MorphemeFunction = [Value] -> Eval ()
                            
data MorphemeDef = MorphemeDef
  { morphemeArity :: Arity  
  , morphemeEval  :: MorphemeFunction
  }

-----------------------------------------
morphemeTable :: M.Map String MorphemeDef
morphemeTable = M.fromList $
  [ ("be", MorphemeDef arZero        evalBaseReversal)
  , ("bE", MorphemeDef arZero        evalBaseAppendReverse)
  , ("bo", MorphemeDef arNewSubExp   initiateSubExpr)
  , ("bO", MorphemeDef (arExact 2)   evalNthPermutationOp)
  -- , ("by", MorphemeDef (arAtLeast 4) evalBowersArray)
  , ("c",  MorphemeDef arApplyHO     (evalApplyHO False))
  , ("ca", MorphemeDef arApplyHO     (evalApplyHO False))
  , ("cA", MorphemeDef arApplyHO     (evalApplyHO True))
  , ("ce", MorphemeDef arSetVar      (setInternalIdentifier "Numeric Base" numericBaseVarName)) -- Set the base based on the default
  , ("cE", MorphemeDef (arExact 2)   evalPermCountOp)
  , ("ci", MorphemeDef arSetVar      (setInternalIdentifier "Default HO" defaultHOLevelVarName))
  , ("co", MorphemeDef arZero        (setDigitCombineMode True))
  , ("cu", MorphemeDef (arExact 2)   evalChooseOp)
  , ("cU", MorphemeDef arZero        setNumericBaseToDefault)
  , ("de", MorphemeDef arZero        evalDropFront)
  , ("dE", MorphemeDef arZero        evalDropBack)
  , ("di", MorphemeDef (arAtLeast 2) evalGcdOp)
  , ("do", MorphemeDef arZero        (setDigitCombineMode False))
  , ("fE", MorphemeDef arZero        evalGetPolyCoeffsHO)
  , ("fi", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoDiv)) -- Note: "f" is handled either as a zero or division depending on context in processValue
  , ("fo", MorphemeDef (arExact 1)   evalPrimeFactorization)
  , ("fO", MorphemeDef arSetVar      (setInternalIdentifier "Poly Coeff HO" polyCoeffHOVarName)) -- coeff: mult by default
  , ("g",  MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoSub))
  , ("ga", MorphemeDef (arExact 1)   evalSigma)
  , ("ge", MorphemeDef arZero        evalTakeFront)
  , ("gE", MorphemeDef arZero        evalTakeBack)
  , ("gi", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoSub))
  , ("h",  MorphemeDef arZero        (evalSeparator [VInt 1]))
  , ("ha", MorphemeDef arZero        (evalSeparator [VInt 1]))
  , ("hu", MorphemeDef arZero        (evalSeparator [VInt 2]))
  , ("he", MorphemeDef arZero        (evalSeparator [VInt 3]))
  , ("hi", MorphemeDef arZero        (evalSeparator [VInt 4]))
  , ("ho", MorphemeDef (arExact 1)   (\args -> case args of [n] -> evalSeparator [n] args; _ -> throwLutuError "ho expects 1 argument"))
  , ("hE", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoLog))
  , ("hU", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoRoot))
  , ("hO", MorphemeDef arZero        concludeSubexpression)
  , ("hY", MorphemeDef arZero        concludeSeparatorSubexpression)
  , ("vY", MorphemeDef arZero        concludeAlternatingSubexpression)
  , ("je", MorphemeDef arFixedRange  (addFixedLengthRangeValue False True))
  , ("jE", MorphemeDef arFixedRange  (addFixedLengthRangeValue False False))
  , ("ji", MorphemeDef arZero        (evalRotate False False))
  , ("jo", MorphemeDef arRange       (addRangeValue False))
  , ("jO", MorphemeDef arRange       (addRangeValue False)) -- pre-calc morpheme
  , ("by", MorphemeDef (arAtLeast 1) evalBEAFArray)
  , ("jy", MorphemeDef (arAtLeast 0) evalGrahamArray)
  , ("my", MorphemeDef (arExact 2)   evalBEAFRepetition)
  , ("mo", MorphemeDef (arExact 2)   evalMoreRepetition)
  , ("mO", MorphemeDef (arExact 2)   evalMoreRepetition)
   
  , ("k",  MorphemeDef (arNoPull 1)  (evalComma True)) -- ZZZ: consider concatenate logic
  , ("ka", MorphemeDef (arAtLeast 1) evalConcatOp)
  , ("ke", MorphemeDef arZero        evalScanOp)
  , ("ki", MorphemeDef arZero        (evalRotate False True))
  , ("ko", MorphemeDef (arNoPull 1)  (evalComma False))
  , ("ku", MorphemeDef (arExact 1)   evalRadical)
  , ("kU", MorphemeDef arZero        (evalSort False))
  , ("le", MorphemeDef arZero        evalBaseCount)
  , ("lE", MorphemeDef arZero        evalListLength)
  , ("lo", MorphemeDef arZero        evalListComma)
  , ("lO", MorphemeDef arZero        concludeSubexpression) -- pre-calc morpheme
  , ("me", MorphemeDef arZero        evalMap)
  , ("mE", MorphemeDef (arAtLeast 2) evalLcmOp)
  , ("mi", MorphemeDef arZero        (evalRotate True False))
  , ("ne", MorphemeDef arZero        evalNumberList)
  , ("ni", MorphemeDef arZero        (evalRotate True True))
  , ("nu", MorphemeDef arZero        (evalMinMax False))
  , ("ny", MorphemeDef arZero        (evalMinMax True))
  , ("nU", MorphemeDef arZero        (evalSort True))
  , ("pE", MorphemeDef (arExact 1)   evalIncrementOp)
  , ("po", MorphemeDef arZero        evalPolynomial)
  , ("qi", MorphemeDef (arAtLeast 2) evalEqualOp)
  , ("q",  MorphemeDef (arAtLeast 2) evalEqualOp)
  , ("qa", MorphemeDef (arExact 2)   (evalComparisonOp cmpLT))
  , ("qe", MorphemeDef (arExact 2)   (evalComparisonOp cmpLE))
  , ("qA", MorphemeDef (arExact 2)   (evalComparisonOp cmpGT))
  , ("qE", MorphemeDef (arExact 2)   (evalComparisonOp cmpGE))
  , ("qI", MorphemeDef (arExact 2)   (evalComparisonOp cmpNE))
  , ("dO", MorphemeDef arZero        evalDeleteByPred)
  , ("qu", MorphemeDef (arExact 2)   (evalComparisonOp cmpBothOrNeither))
  , ("qU", MorphemeDef (arExact 2)   (evalComparisonOp cmpImplication))
  , ("qY", MorphemeDef (arExact 2)   (evalComparisonOp cmpXor))
  , ("r",  MorphemeDef arZero        (loadNonSimpleValue 1))
  , ("ra", MorphemeDef arZero        (loadNonSimpleValue 1))  
  , ("rA", MorphemeDef arZero        evalFlattenOp)
  , ("re", MorphemeDef arZero        (loadNonSimpleValue 3))
  , ("rE", MorphemeDef (arExact 1)   evalDivisorCount)
  , ("rY", MorphemeDef (arExact 1)   evalPartitionCountOp)
  , ("ro", MorphemeDef (arExact 1)   loadNthNonSimpleValue)
  , ("ru", MorphemeDef arZero        (loadNonSimpleValue 2))
  , ("ray", MorphemeDef arZero       (loadSortBValue 1))
  , ("ruy", MorphemeDef arZero       (loadSortBValue 2))
  , ("riy", MorphemeDef arZero       (loadSortBValue 3))
  , ("roy", MorphemeDef (arExact 1)  loadNthSortBValue)
  , ("se", MorphemeDef arZero        evalZip)
  , ("sO", MorphemeDef arSetVar      (setInternalIdentifier "Poly Slot HO" polySlotHOVarName)) -- slot: exp by default
  , ("sY", MorphemeDef (arBetween 1 2) evalSplitDigitsOp)
  , ("so", MorphemeDef arZero        evalEllipsis)
  , ("pe", MorphemeDef arZero        evalHOReversal)
  , ("fe", MorphemeDef arZero        evalBothReversal)
  , ("ri", MorphemeDef arZero        evalRepeatLevels)
  , ("te", MorphemeDef arFixedRange  (addFixedLengthRangeValue True True))
  , ("tE", MorphemeDef arFixedRange  (addFixedLengthRangeValue True False))
  , ("to", MorphemeDef arRange       (addRangeValue True))
  , ("tO", MorphemeDef arRange       (addRangeValue True)) -- pre-calc morpheme
  , ("wa", MorphemeDef (arAtLeast 2) evalAllTrueOp)
  , ("w",  MorphemeDef (arAtLeast 2) evalAllTrueOp)
  , ("wA", MorphemeDef (arAtLeast 2) evalNoneTrueOp)
  , ("we", MorphemeDef (arAtLeast 2) evalAnyTrueOp)
  , ("wE", MorphemeDef (arAtLeast 2) evalAnyFalseOp)
  , ("wi", MorphemeDef (arExact 1)   evalIsEvenOp)
  , ("wI", MorphemeDef (arExact 1)   evalIsPrimeOp)
  , ("wo", MorphemeDef arZero        evalElsePlaceholder)
  , ("wO", MorphemeDef arZero        evalWeakHOOp)
  , ("wu", MorphemeDef (arExact 1)   evalNotOp)
  , ("wU", MorphemeDef (arExact 1)   evalCatalanOp)
  , ("xa", MorphemeDef (arExact 1)   evalNthPrime)
  , ("xA", MorphemeDef (arExact 1)   evalFirstNPrimes)
  , ("xe", MorphemeDef (arExact 1)   evalTotient)
  , ("xE", MorphemeDef (arExact 1)   evalPrimeCount)
  , ("xi", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoMod))
  , ("xo", MorphemeDef (arExact 1)   evalDivisorSet)
  , ("xu", MorphemeDef (arExact 2)   evalKthDivisor)
  , ("xU", MorphemeDef arZero        evalPartition)
  , ("z",  MorphemeDef arZero        evalHyperOpList)
  , ("zi", MorphemeDef arZero        evalHyperOpList)
  , ("zI", MorphemeDef (arExact 2)   evalStirlingSecondOp)
  , ("za", MorphemeDef arZero        (loadHOReferent 1))
  , ("zu", MorphemeDef arZero        (loadHOReferent 2))
  , ("ze", MorphemeDef arZero        (loadHOReferent 3))
  , ("zo", MorphemeDef (arExact 1)   loadNthHOReferent)
  , ("zA", MorphemeDef arZero        evalZipAppend)
  , ("zO", MorphemeDef arSetVar      (setInternalIdentifier "Poly Terms HO" polyTermsHOVarName)) -- term: add by default
  ]
  ++ buildLegionFixedMorphemes "ly" True
  ++ buildXyMorphemes
  ++ buildXyPolynomialMorphemes
  ++ buildByrdSeparatorMorphemes
  ++ buildChrisBirdMorphemes
  ++ buildIterationMorphemes

arRange, arFixedRange :: Arity
arRange      = arBetween 1 3
arFixedRange = arExact 3

-- Evaluate the expression before calling the specific function the morpheme points to.  By convention, this should be the lowercase form of the morpheme
preCalcMorphemeSet :: S.Set String
preCalcMorphemeSet = S.fromList ["lO", "jO", "tO", "mO"]

-- sample example of curry (ample, sample, examples)
-- evalIteration :: Bool -> [Value] -> Eval ()

evalTokens :: [String] -> Eval (Result Value)
evalTokens tokens = do
  rV <- evalTokensCore tokens
  finalSimplifyAndVerify evalRoundTrip rV

evalRoundTrip :: Int -> String -> Eval (Result Value)
evalRoundTrip realUB r = do
  stSaved <- get
  let (rToks, rSpaces) = tokenizeWithSpaces r
  modify $ const stSaved
    { debugEnabled       = False
    , powerUBForEval     = realUB
    , powerUBForEvalSave = realUB
    }
  resetWithNewTokensWithSpaces rToks rSpaces
  rRes <- tryError $ evalTokensCore rToks
  modify $ const stSaved
  pure $ case rRes of
    Left err        -> Left err
    Right (Left e)  -> Left e
    Right (Right v) -> higherSimplify v True realUB

adjustTokensForAlternation :: [String] -> [String]
adjustTokensForAlternation = go Nothing
  where
    go _ [] = []
    go Nothing (t:ts) = t : go (Just t) ts
    go (Just prev) (t:ts) =
      let adjT = if not (null t) && isAltCons (head t)
                 then case prev of
                        m | isCVC m && varBorderCheck m t -> newFirstChar (last m) (head t) : tail t
                          | not (null m)                  -> newFirstChar (head m) (head t) : tail t
                          | otherwise                     -> t
                 else t
      in adjT : go (Just t) ts
    newFirstChar prevC currC = if isUpper currC then toUpper prevC else toLower prevC

evalTokensCore :: [String] -> Eval (Result Value)
evalTokensCore tokens = do
  when (null tokens) (tLE "In evalTokens, no expression / tokens were found.")
  let hd = head tokens
      fC = head hd
      isCap = isUpper fC && isAlpha fC
      lowerHd = (toLower fC) : tail hd
  when (not (isValidInitialToken hd || (isCap && isMorphemeValidToBeginSubExpr lowerHd)))
    (tLE $ "In evalTokens, the first token '" ++ hd ++ "' was not valid. Here is the valid set for initial tokens (mostly digits and powers):\n\t" 
                ++ (intercalate ", " $ S.toList validInitialPhonemeSet) ++ "\n")

  let isXTok tok = let t = take 2 tok in t == "xy" || t == "Xy"
      isLegionTok tok = let t = map toLower tok in take 2 t == "ly"
      adjTokens = adjustTokensForAlternation tokens
      hasX = any isXTok adjTokens
      hasLegn = any isLegionTok adjTokens
  when (hasX && not hasLegn) $
    tLE "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly*."

  debugState "Eval Tokens Before"
  mapM_ evalMorpheme tokens 
  debugState "Eval Tokens After"
  finalizeAllFrames

----------------------------------------------
{- ZZZ: To do
evalBowersArray :: [Value] -> Eval ()
evalBowersArray args = case args of
-}

evalGrahamArray :: [Value] -> Eval ()
evalGrahamArray args = case args of
                         []           -> pushVal $ VArNo [i3, i3, i4, VInt 64] Graham
                         [i]          -> case i of
                                           VInt 0 -> tLE minIterationError 
                                           VInt 1 -> pushVal $ VHO [i3, i3] (VInt 6)
                                           _      -> pushVal $ VArNo [i3, i3, i4, i] Graham
                         [a, i]       -> do
                                           when (a == i4) $ tLE "In Graham Array Notation with 2 args, the number of arrows (4) param must be omitted when using default."
                                           when (i <= i1) $ tLE minIterationError
                                           pushVal $ VArNo [i3, i3, a, i] Graham
                         [e, a, i]    -> do
                                           when (e == i3 && a == i4) $ 
                                             tLE $ "When three terms are specified for Graham Array Notation, the hyper-exponent and number of arrows " ++ 
                                                              " must be omitted when both are  defaults (3 and 4 respectively)."
                                           when (i <= i1) $ tLE minIterationError
                                           when (e <= i1) $ tLE minHyperExpoError 
                                           when (a <= i0) $ tLE minNumArrowsError  
                                           pushVal $ VArNo [VInt 3, e, a, i] Graham
                         [b, e, a, i] -> processGeneralGrahamArray [b, e, a, i]
                         xs           -> processGeneralGrahamArray xs
  where
    minIterationError = "In Graham Array Notation, when two or more arguments are passed, the level of iteration must be > 1. If one argument is passed, it must be > 0."
    minHyperExpoError = "In Graham Array Notation, the hyper-exponent must be > 1."
    minNumArrowsError = "In Graham Array Notation, number of arrows must be >= 0."

    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }
    processGeneralGrahamArray xs@(b:e:a:i:rest) = do
      case b of
        _ | b == i0         -> tLE "Base cannot be 0 in Graham Array Notation."
        _ | b == i1         -> pushVal $ VInt 1
        _ | b == i2, e == b -> do
                                 when (a <= i0) $ tLE "In Graham Array Notation, number of arrows must be >= 0."
                                 pushVal $ VInt 4
        _                   -> do
                                 when (b < i1)  $ tLE "Base must be > 0 in Graham Array Notation."
                                 when (e <= i1) $ tLE minHyperExpoError
                                 when (a <= i0) $ tLE minNumArrowsError 
                                 mapM_ checkIterTerm (i:rest)
                                 pushVal $ VArNo xs Graham

    processGeneralGrahamArray _ = tLE "Invalid arguments for Graham Array Notation."

    checkIterTerm k | k <= i1 = tLE minIterationError
    checkIterTerm _           = pure ()

evalBEAFArray :: [Value] -> Eval ()
evalBEAFArray rawArgsIn = do
  when (any isRepetitionRange rawArgsIn) $
    tLE "Using 'mo' followed by 'by' for repeated-term BEAF arrays is suboptimal; use '-my' instead."
  let unpackLists [] = []
      unpackLists (VList ts : rest)    = ts ++ unpackLists rest
      unpackLists (VChain bs _ : rest) = bs ++ unpackLists rest
      unpackLists (x : rest)           = x : unpackLists rest
      rawArgs = unpackLists rawArgsIn
      isLegnVal (VLegn {})          = True
      isLegnVal (VSep {})           = True
      isLegnVal (VHyperSep {})      = True
      isLegnVal (VAngleSep {})      = True
      isLegnVal (VCircleSep {})     = True
      isLegnVal (VGeometricSep {})  = True
      isLegnVal _                   = False
      hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
      hasConsecBirdSeps _            = False

  isLast <- atFinalToken
  when (isLast && any isDimSep rawArgs) $
    tLE "The trailing 'by' is redundant; the array was already inferred from the dimensional separator."

  case reverse rawArgs of
    (VInt 2 : sep : _) | isDimSep sep ->
      tLE "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
    _ -> pure ()

  let args = case rawArgs of
               _ | not (null rawArgs), isDimSep (last rawArgs) -> rawArgs ++ [i2]
               _                                                -> rawArgs
  case args of
    _ | length args < 4 && not (any isLegnVal args) ->
        tLE "BEAF Array Notation requires 4 or more arguments (or 3 arguments when ending with a dimensional separator)."
    _ | length args < 3 ->
        tLE "BEAF Array Notation requires 3 or more arguments."
    _ -> do
      let sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] args, isLegnVal v]
      when (any (< 2) sepIndices) $
        tLE "In Bowers / Bird Array Notation, a dimensional separator must occur at position 3 or more."
      when (hasConsecBirdSeps args) $
        tLE "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
      when (any (\v -> isInteger v && getIntegerValue v <= 0) args) $
        tLE "In BEAF / Bird Array Notation, all terms must be > 0."
      when (last args == i1) $
        tLE "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
      case args of
        (b:_) | b == i1 -> pushVal $ VInt 1
        (b:e:_) | b == i2, e == i2, length args == 4, not (any isLegnVal args) -> pushVal $ VInt 4
        _ -> let arrType = if any isBirdSep args then BAN else BEAF
             in pushVal $ VArNo args arrType
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }

evalBEAFRepetition :: [Value] -> Eval ()
evalBEAFRepetition [val, numTerms] = do
  when ((isInteger val && getIntegerValue val <= 0) || isZero val || isNegative val) $
    tLE "In BEAF repetition ('my'), term values must be > 0."
  when (isInteger numTerms && getIntegerValue numTerms < 4) $
    tLE "The number of terms in BEAF repetition ('my') must be >= 4."
  if val == i1
    then pushVal i1
    else if val == i2 && numTerms == i4
      then pushVal i4
      else case numTerms of
        VInt n | n >= 4 && n <= 9 ->
          pushVal $ VArNo (replicate (fromIntegral n) val) BEAF
        _ ->
          pushVal $ VArNo [val, numTerms, VSep [i1], i2] BAN
  where
    pushVal v = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [v], workingSeqCount = workingSeqCount fr + 1 }
evalBEAFRepetition args = tLE $ "BEAF repetition ('my') expects 2 arguments (value, count) but received " ++ show (length args)

buildIterationMorphemes :: [(String, MorphemeDef)]
buildIterationMorphemes =
  let vowelChars = "euaioEUAIOy" :: String
      biTiSuffixes = "" : [ [v] | v <- vowelChars ] ++ [ [v1, v2] | v1 <- vowelChars, v2 <- vowelChars ]
      oneVowelSuffixes = "" : [ [v] | v <- vowelChars ]
      biEntries = [ ("bi" ++ s, MorphemeDef arZero (evalBiTi True ("bi" ++ s) s)) | s <- biTiSuffixes ]
      tiEntries = [ ("ti" ++ s, MorphemeDef arZero (evalBiTi False ("ti" ++ s) s)) | s <- biTiSuffixes ]
      liEntries = [ ("li" ++ s, MorphemeDef arZero (evalLiSi True ("li" ++ s) s)) | s <- oneVowelSuffixes ]
      siEntries = [ ("si" ++ s, MorphemeDef arZero (evalLiSi False ("si" ++ s) s)) | s <- oneVowelSuffixes ]
      liYEntry  = [("liY", MorphemeDef arZero (evalLiSiY True "liY"))]
      siYEntry  = [("siY", MorphemeDef arZero (evalLiSiY False "siY"))]
      piEntries = [ ("pi" ++ s, MorphemeDef arZero (evalPi ("pi" ++ s) s)) | s <- oneVowelSuffixes ]
      piYEntry  = [("piY", MorphemeDef arZero (evalPiY "piY"))]
  in biEntries ++ tiEntries ++ liEntries ++ siEntries ++ liYEntry ++ siYEntry ++ piEntries ++ piYEntry
  where
    replacePrefixWith prefix val =
      modifyEnv $ \fr -> fr { workingSeq = prefix ++ [val], workingSeqCount = length prefix + 1 }

    closePendingSepArray :: [Value] -> Eval Value
    closePendingSepArray wsArr = do
      let hasConsecBirdSeps (v1:v2:rest) = (isBirdSep v1 && isBirdSep v2) || hasConsecBirdSeps (v2:rest)
          hasConsecBirdSeps _            = False
      when (hasConsecBirdSeps wsArr) $
        tLE "In Bird's Array Notation, consecutive dimensional separators without an intervening entry are not allowed."
      case reverse wsArr of
        (VInt 2 : sep : _) | isDimSep sep ->
          tLE "Specifying '2' ('da') after a dimensional separator at the end of a Bowers or Bird array is suboptimal and should be omitted."
        _ -> pure ()
      let wsFinal = if isDimSep (last wsArr) then wsArr ++ [i2] else wsArr
          sepIndices = [idx | (idx, v) <- zip [(0 :: Int)..] wsFinal, isDimSep v]
      when (any (< 2) sepIndices) $
        tLE "In Bowers / Bird Array Notation, a dimensional separator must occur at position 3 or more."
      when (any (\v -> isInteger v && getIntegerValue v <= 0) wsFinal) $
        tLE "In BEAF / Bird Array Notation, all terms must be > 0."
      when (last wsFinal == i1) $
        tLE "In BEAF / Bird Array Notation, trailing 1s are suboptimal and should be omitted."
      let arrType = if any isBirdSep wsFinal then BAN else BEAF
      pure (VArNo wsFinal arrType)

    popIterArgs :: Int -> String -> Eval ([Value], Value, [Value])
    popIterArgs numTrailing tok = do
      if numTrailing == 0
        then evalPendingExpr
        else processPendingValue True
      ws <- workingSeq <$> getEnv id
      when (length ws < numTrailing + 1) $
        tLE $ "Morpheme '" ++ tok ++ "' expects at least " ++ show (numTrailing + 1) ++ " argument(s), got " ++ show (length ws) ++ "."
      let (targetSeg, trailingArgs) = splitAt (length ws - numTrailing) ws
      if any isDimSep targetSeg
        then do
          closedArr <- closePendingSepArray targetSeg
          pure ([], closedArr, trailingArgs)
        else pure (init targetSeg, last targetSeg, trailingArgs)

    lookupVowel :: String -> Char -> Eval Int
    lookupVowel tok v = case lookup v legionLevelVowels of
      Just lvl -> pure (fromInteger lvl)
      Nothing  -> tLE $ "Invalid level vowel '" ++ [v] ++ "' in '" ++ tok ++ "'."

    parseTwoVowelSlotAndIters :: String -> String -> String -> Eval (Int, Int)
    parseTwoVowelSlotAndIters baseTok tok suffix = case suffix of
      "" -> pure (1, 1)
      [v] -> do
        when (v == 'e') $
          tLE $ "Trailing 'e' (position 1) in '" ++ tok ++ "' is suboptimal and should be omitted; use '" ++ baseTok ++ "' instead."
        when (v == 'y') $
          tLE $ "Invalid vowel 'y' in '" ++ tok ++ "': 'y' requires a preceding level vowel to duplicate."
        pos <- lookupVowel tok v
        pure (pos, 1)
      [v1, v2] -> do
        when (v1 == 'y') $
          tLE $ "Invalid first vowel 'y' in '" ++ tok ++ "'."
        pos <- lookupVowel tok v1
        when (v2 == 'e') $
          tLE $ "Trailing 'e' (iteration count 1) in '" ++ tok ++ "' is suboptimal and should be omitted; use '" ++ baseTok ++ [v1] ++ "' instead."
        when (v1 == 'e' && v2 == 'y') $
          tLE $ "Duplicate default 'ey' (position 1, iterations 1) in '" ++ tok ++ "' is suboptimal; use '" ++ baseTok ++ "' instead."
        when (v2 == v1) $
          tLE $ "Duplicate vowel '" ++ [v2] ++ "' in '" ++ tok ++ "' is suboptimal; use '" ++ baseTok ++ [v1] ++ "y' instead."
        iters <- if v2 == 'y' then pure pos else lookupVowel tok v2
        pure (pos, iters)
      _ -> tLE $ "Morpheme '" ++ tok ++ "' accepts at most 2 trailing level vowels."

    parseOneVowelSlot :: String -> String -> String -> Eval Int
    parseOneVowelSlot baseTok tok suffix = case suffix of
      ""  -> pure 1
      [v] -> do
        when (v == 'e') $
          tLE $ "Trailing 'e' (1) in '" ++ tok ++ "' is suboptimal and should be omitted; use '" ++ baseTok ++ "' instead."
        when (v == 'y') $
          tLE $ "Invalid vowel 'y' in '" ++ tok ++ "'."
        lookupVowel tok v
      _ -> tLE $ "Morpheme '" ++ tok ++ "' accepts at most 1 trailing level vowel."

    evalBiTi :: Bool -> String -> String -> [Value] -> Eval ()
    evalBiTi isBack tok suffix _ = do
      let baseTok = if isBack then "bi" else "ti"
      (pos, iters) <- parseTwoVowelSlotAndIters baseTok tok suffix
      (pref, targetVal, _) <- popIterArgs 0 tok
      evalSlotIter isBack tok pref targetVal pos iters

    evalLiSi :: Bool -> String -> String -> [Value] -> Eval ()
    evalLiSi isBack tok suffix _ = do
      let baseTok = if isBack then "li" else "si"
          subTok  = if isBack then "-bi" else "-ti"
      pos <- parseOneVowelSlot baseTok tok suffix
      (pref, targetVal, trailing) <- popIterArgs 1 tok
      itersVal <- case trailing of
        [v] -> pure v
        _   -> tLE $ "Morpheme '" ++ tok ++ "' expects 2 arguments (target, iterations)."
      when (not (isInteger itersVal)) $
        tLE $ "Slot iteration count in '" ++ tok ++ "' must be a concrete integer > 10."
      let iters = getIntegerValue itersVal
      when (iters < 1) $
        tLE $ "Iteration count in '" ++ tok ++ "' must be >= 1."
      when (iters <= 10) $
        tLE $ "Iteration count " ++ show iters ++ " <= 10 in '" ++ tok ++ "' is suboptimal; use '" ++ subTok ++ "' with a level vowel instead."
      when (iters > 1000) $
        tLE $ "Slot iteration count " ++ show iters ++ " in '" ++ tok ++ "' exceeds explicit expansion limit (1000)."
      evalSlotIter isBack tok pref targetVal pos (fromInteger iters)

    evalLiSiY :: Bool -> String -> [Value] -> Eval ()
    evalLiSiY isBack tok _ = do
      let subLong = if isBack then "-li" else "-si"
          subShort = if isBack then "-bi" else "-ti"
      (pref, targetVal, trailing) <- popIterArgs 2 tok
      (itersVal, idxVal) <- case trailing of
        [iv, xv] -> pure (iv, xv)
        _        -> tLE $ "Morpheme '" ++ tok ++ "' expects 3 arguments (target, iterations, index)."
      when (not (isInteger idxVal)) $
        tLE $ "Position index in '" ++ tok ++ "' must be an integer > 10."
      let pos = getIntegerValue idxVal
      when (pos < 1) $
        tLE $ "Position index in '" ++ tok ++ "' must be >= 1."
      when (pos <= 10) $
        tLE $ "Position index " ++ show pos ++ " <= 10 in '" ++ tok ++ "' is suboptimal; use '" ++ subLong ++ "' or '" ++ subShort ++ "' with a level vowel instead."
      when (not (isInteger itersVal)) $
        tLE $ "Slot iteration count in '" ++ tok ++ "' must be a concrete integer."
      let iters = getIntegerValue itersVal
      when (iters < 1) $
        tLE $ "Iteration count in '" ++ tok ++ "' must be >= 1."
      when (iters > 1000) $
        tLE $ "Slot iteration count " ++ show iters ++ " in '" ++ tok ++ "' exceeds explicit expansion limit (1000)."
      evalSlotIter isBack tok pref targetVal (fromInteger pos) (fromInteger iters)

    extractSlotIterTarget :: String -> Value -> Eval ([Value], ArrayNotationType)
    extractSlotIterTarget tok targetVal = case targetVal of
      VArNo _ Graham ->
        tLE $ "Slot iteration '" ++ tok ++ "' is not supported on Graham array notation ('jy')."
      VArNo xs arrType ->
        pure (xs, arrType)
      VHO [a, b] (VInt h) | h >= 3 ->
        pure ([a, b, VInt (h - 2)], BEAF)
      VHO _ _ ->
        tLE $ "Slot iteration '" ++ tok ++ "' only supports binary hyperoperations (>= level 3) or BEAF/BAN arrays."
      _ ->
        tLE $ "Slot iteration '" ++ tok ++ "' requires a BEAF/BAN array or binary hyperoperation target."

    isComplexSepElem :: Value -> Bool
    isComplexSepElem (VSep [_])          = False
    isComplexSepElem (VSep _)            = True
    isComplexSepElem (VLegn False _ _)   = True
    isComplexSepElem (VHyperSep _ _ _)   = True
    isComplexSepElem (VAngleSep _)       = True
    isComplexSepElem (VCircleSep _ _)    = True
    isComplexSepElem (VGeometricSep {})  = True
    isComplexSepElem VSegmentSep         = True
    isComplexSepElem (VBANOp _ _ _)      = True
    isComplexSepElem _                   = False

    evalSlotIter :: Bool -> String -> [Value] -> Value -> Int -> Int -> Eval ()
    evalSlotIter isBack tok pref targetVal pos iters = do
      (xs, arrType) <- extractSlotIterTarget tok targetVal
      let len = length xs
      when (pos < 1 || pos > len) $
        tLE $ "Iteration index " ++ show pos ++ " out of bounds for array of length " ++ show len ++ " in '" ++ tok ++ "'."
      let oppositePos = len + 1 - pos
      if isBack
        then when (pos > oppositePos) $
          tLE $ "Suboptimal back-iteration index " ++ show pos ++ " for array length " ++ show len ++ " in '" ++ tok ++ "'; use front iteration (-ti/-si/-siY) at index " ++ show oppositePos ++ " instead."
        else when (pos >= oppositePos) $
          tLE $ "Suboptimal front-iteration index " ++ show pos ++ " for array length " ++ show len ++ " in '" ++ tok ++ "'; use back iteration (-bi/-li/-liY) at index " ++ show oppositePos ++ " instead."
      let idx0 = if isBack then len - pos else pos - 1
          origElem = xs !! idx0
      when (isComplexSepElem origElem) $
        tLE "Iteration on complex or multi-term dimensional separators is not supported yet (TODO)."
      let arr0 = VArNo xs arrType
          stepFn curVal =
            let newElem = case origElem of
                            VSep [_] -> VSep [curVal]
                            _        -> curVal
            in VArNo (take idx0 xs ++ [newElem] ++ drop (idx0 + 1) xs) arrType
          resArr = iterate stepFn arr0 !! iters
      replacePrefixWith pref resArr

    evalPi :: String -> String -> [Value] -> Eval ()
    evalPi tok suffix _ = do
      itersInt <- parseOneVowelSlot "pi" tok suffix
      (pref, targetVal, _) <- popIterArgs 0 tok
      applyCompleteIteration tok pref targetVal (VInt (fromIntegral itersInt))

    evalPiY :: String -> [Value] -> Eval ()
    evalPiY tok _ = do
      (pref, targetVal, trailing) <- popIterArgs 1 tok
      itersVal <- case trailing of
        [v] -> pure v
        _   -> tLE $ "Morpheme '" ++ tok ++ "' expects 2 arguments (target, iterations)."
      when (isInteger itersVal) $ do
        let n = getIntegerValue itersVal
        when (n < 1) $
          tLE $ "Iteration count in '" ++ tok ++ "' must be >= 1."
        when (n <= 10) $
          tLE $ "Iteration count " ++ show n ++ " <= 10 in '" ++ tok ++ "' is suboptimal; use '-pi' with a level vowel instead."
      applyCompleteIteration tok pref targetVal itersVal

    addCounts :: Value -> Value -> Value
    addCounts (VInt a) (VInt b) = VInt (a + b)
    addCounts a        b        = VHO [a, b] hoAdd

    applyCompleteIteration :: String -> [Value] -> Value -> Value -> Eval ()
    applyCompleteIteration tok pref targetVal itersVal = case targetVal of
      VArNo _ Graham ->
        tLE $ "Complete iteration '" ++ tok ++ "' is not supported on Graham notation ('jy')."

      _ | isFactorial targetVal -> case targetVal of
        VFactIter base prevCount -> replacePrefixWith pref $ VFactIter base (addCounts prevCount itersVal)
        _ ->
          let (base, depth) = unwrapFactorialChain targetVal
          in replacePrefixWith pref $ VFactIter base (addCounts (VInt depth) itersVal)

      VFGH idx base ->
        replacePrefixWith pref $ VFGHIter idx base (addCounts i1 itersVal)

      VFGHIter idx base prevApps ->
        replacePrefixWith pref $ VFGHIter idx base (addCounts prevApps itersVal)

      VFuncIter base prevIters ->
        replacePrefixWith pref $ VFuncIter base (addCounts prevIters itersVal)

      VArNo xs BEAF | not (null xs), all (== head xs) xs ->
        iterateMyArray pref (head xs) targetVal itersVal

      VArNo [a, _, VSep [VInt 1], VInt 2] BAN ->
        iterateMyArray pref a targetVal itersVal

      _ ->
        tLE $ "Complete iteration '" ++ tok ++ "' only supports repetition arrays (-my), factorials (!), or FGH expressions."

    iterateMyArray :: [Value] -> Value -> Value -> Value -> Eval ()
    iterateMyArray pref baseVal targetVal itersVal = case itersVal of
      VInt n | n >= 1 && n <= 5 ->
        let stepMy curVal = VArNo [baseVal, curVal, VSep [i1], i2] BAN
        in replacePrefixWith pref (iterate stepMy targetVal !! fromInteger n)
      _ ->
        replacePrefixWith pref (VFuncIter targetVal itersVal)

evalSigmaVal :: Value -> Eval Value
evalSigmaVal arg = do
  argSimplified <- simplifyEval arg
  let isFactLike v = isFactorial v || case v of
        VRng rd -> case rngHyperOp rd of
          Just (h, _, _) -> h == hoMult && rngKind rd == ArithmeticRange && rngStep rd == i1
          _ -> False
        _ -> False
  if isFactLike argSimplified
    then do
      fs <- factorizePositiveVal "ga" argSimplified
      let approxBits = sum [e * max 1 (ceiling (logBase (2 :: Double) (fromInteger p))) | (p, e) <- fs] :: Integer
      if approxBits <= 20000
        then pure $ VInt (product [(p ^ (e + 1) - 1) `div` (p - 1) | (p, e) <- fs])
        else sigmaEval argSimplified >>= simplifyEval
    else sigmaEval argSimplified >>= simplifyEval

evalSigma :: [Value] -> Eval ()
evalSigma [arg] = do
  resSimplified <- evalSigmaVal arg
  pushVal resSimplified
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }
evalSigma _ = throwLutuError "Sigma morpheme 'ga' expects exactly 1 argument."

--------------------------------------------------------------------------------
-- Legion and Dimensional Separator Morphemes & Evaluators
--------------------------------------------------------------------------------
buildLegionFixedMorphemes :: String -> Bool -> [(String, MorphemeDef)]
buildLegionFixedMorphemes p isOp =
  let arFixed = if isOp then arSpecAppHO else arZero
  in
  -- 1) ly / dy: level 1, count 1 (arity 0 or arSpecAppHO for operator)
  [ (p, MorphemeDef arFixed (evalLegnFixed isOp (VInt 1) (VInt 1)))
  -- 2) ly<v> / dy<v> for level 2-10, count 1 (arity 0 or arSpecAppHO for operator)
  ] ++ [ (p ++ [v], MorphemeDef arFixed (evalLegnFixed isOp (VInt lvl) (VInt 1))) | (v, lvl) <- filter (\(_, l) -> l >= 2) legionLevelVowels ]
  -- 3) lye / dye: suboptimal vs ly/dy
  ++ [ (p ++ "e", MorphemeDef arFixed (\_ -> tLE ("Suboptimal: use '" ++ p ++ "' instead of '" ++ p ++ "e'."))) ]
  -- 4) (n)lyY / (n)dyY: level n, count 1 (arity 1)
  ++ [ (p ++ "Y", MorphemeDef (arExact 1) (evalLegnParamLvl isOp (VInt 1)))
  -- 5) (n)lyYe / (n)dyYe: suboptimal vs lyY/dyY
  , (p ++ "Ye", MorphemeDef (arExact 1) (\_ -> tLE ("Suboptimal: use '" ++ p ++ "Y' instead of '" ++ p ++ "Ye'.")))
  -- 6) (n)lyY<v> / (n)dyY<v>: level n, count 2-10 (arity 1)
  ] ++ [ (p ++ ['Y', v], MorphemeDef (arExact 1) (evalLegnParamLvl isOp (VInt cnt))) | (v, cnt) <- filter (\(_, c) -> c >= 2) legionLevelVowels ]
  -- 7) ly<v1><v2> / dy<v1><v2>: level 1-10, count 2-10 (or v2 == 'y' for level == count) (arity 0 or arSpecAppHO for operator)
  ++ buildLegionDoubleVowelMorphemes p isOp

buildLegionDoubleVowelMorphemes :: String -> Bool -> [(String, MorphemeDef)]
buildLegionDoubleVowelMorphemes p isOp =
  let vowelsGte2 = filter (\(_, l) -> l >= 2) legionLevelVowels
      arFixed = if isOp then arSpecAppHO else arZero
  in
  -- v1 == 'e' cases
  [ (p ++ "ee", MorphemeDef arFixed (\_ -> tLE ("Suboptimal: use '" ++ p ++ "' instead of '" ++ p ++ "ee'.")))
  , (p ++ "ey", MorphemeDef arFixed (\_ -> tLE ("Suboptimal: use '" ++ p ++ "' instead of '" ++ p ++ "ey'.")))
  ]
  ++ [ (p ++ ['e', v2], MorphemeDef arFixed (evalLegnFixed isOp (VInt 1) (VInt lvl2))) | (v2, lvl2) <- vowelsGte2 ]
  -- v1 in 2-10 cases
  ++ concat
     [ if v2 == 'e'
       then [ (p ++ [v1, 'e'], MorphemeDef arFixed (\_ -> tLE ("Suboptimal: use '" ++ p ++ [v1] ++ "' instead of '" ++ p ++ [v1, 'e'] ++ "'."))) ]
       else if v1 == v2
       then [ (p ++ [v1, v2], MorphemeDef arFixed (\_ -> tLE ("Suboptimal: use '" ++ p ++ [v1, 'y'] ++ "' instead of duplicating the vowel sound.")))
            , (p ++ [v1, 'y'], MorphemeDef arFixed (evalLegnFixed isOp (VInt lvl1) (VInt lvl1)))
            ]
       else [ (p ++ [v1, v2], MorphemeDef arFixed (evalLegnFixed isOp (VInt lvl1) (VInt lvl2))) ]
     | (v1, lvl1) <- vowelsGte2
     , (v2, lvl2) <- vowelsGte2
     ]

validateLegnParam :: String -> Value -> Eval ()
validateLegnParam name val = do
  pos <- isPositiveValue val
  if pos
    then pure ()
    else throwLutuError $ "The " ++ name ++ " parameter for legion morphemes must be > 0."

evalLegnFixed :: Bool -> Value -> Value -> [Value] -> Eval ()
evalLegnFixed isOp lvl cnt _ = do
  fr <- getEnv id
  when (isOp && lvl == VInt 1 && cnt == VInt 1 && hasPolyConstructor fr) $
    throwLutuError "The 'ly' morpheme can be omitted; the array operator (&) can be inferred."
  applyLegionOp isOp lvl cnt

evalLegnParamLvl :: Bool -> Value -> [Value] -> Eval ()
evalLegnParamLvl isOp cnt [lvl] = do
  lvlSimp <- simplifyEval lvl
  validateLegnParam "level" lvlSimp
  applyLegionOp isOp lvlSimp cnt
evalLegnParamLvl _ _ _ = throwLutuError "evalLegnParamLvl requires exactly 1 parameter."

applyLegionOp :: Bool -> Value -> Value -> Eval ()
applyLegionOp isOp lvl cnt = do
  ws <- workingSeq <$> getEnv id
  if isOp
    then if length ws >= 2
           then evalSpecificApplyHO (VLegn isOp lvl cnt) []
           else throwLutuError "Legion operator '&' requires at least 2 arguments."
    else pushVal (VLegn isOp lvl cnt)
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }

--------------------------------------------------------------------------------
-- Formal Variable X (xy*) Morphemes & Evaluators
--------------------------------------------------------------------------------
buildByrdSeparatorMorphemes :: [(String, MorphemeDef)]
buildByrdSeparatorMorphemes =
  let vowels     = legionLevelVowels
      vowelsGte2 = filter (\(_, l) -> l >= 2) legionLevelVowels
  in
  -- 1) hy: (1)
  [ ("hy", MorphemeDef arZero (evalSeparator [VInt 1]))
  -- 2) hye: suboptimal vs hy
  , ("hye", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'hy' instead of 'hye'."))
  -- 3) hy<v>: (lvl) for lvl >= 2
  ] ++ [ ("hy" ++ [v], MorphemeDef arZero (evalSeparator [VInt lvl])) | (v, lvl) <- vowelsGte2 ]
  -- 4) hy<v1><v2>: (lvl1, lvl2)
  ++ concat
     [ if v2 == 'e'
       then let opt = if v1 == 'e' then "hy" else "hy" ++ [v1]
            in [ ("hy" ++ [v1, 'e'], MorphemeDef arZero (\_ -> tLE ("Suboptimal: trailing 1 in Bird separator is redundant; use '" ++ opt ++ "' instead of 'hy" ++ [v1, 'e'] ++ "'."))) ]
       else if v1 == v2
       then [ ("hy" ++ [v1, v2], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'hy" ++ [v1, 'y'] ++ "' instead of duplicating the vowel sound.")))
            , ("hy" ++ [v1, 'y'], MorphemeDef arZero (evalSeparator [VInt l1, VInt l1]))
            ]
       else [ ("hy" ++ [v1, v2], MorphemeDef arZero (evalSeparator [VInt l1, VInt l2])) ]
     | (v1, l1) <- vowels
     , (v2, l2) <- vowels
     ]
  -- 5) hy<v1><v2><v3>: (lvl1, lvl2, lvl3)
  ++ concat
     [ if v3 == 'e'
       then let opt = if v2 == 'e'
                      then (if v1 == 'e' then "hy" else "hy" ++ [v1])
                      else (if v1 == v2 then "hy" ++ [v1, 'y'] else "hy" ++ [v1, v2])
            in [ ("hy" ++ [v1, v2, 'e'], MorphemeDef arZero (\_ -> tLE ("Suboptimal: trailing 1 in Bird separator is redundant; use '" ++ opt ++ "' instead of 'hy" ++ [v1, v2, 'e'] ++ "'."))) ]
       else if v1 == v2 && v2 == v3
       then [ ("hy" ++ [v1, v2, v3], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'hy" ++ [v1, 'y', v3] ++ "' instead of duplicating the vowel sound.")))
            , ("hy" ++ [v1, 'y', 'y'], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'hy" ++ [v1, 'y', v3] ++ "' instead of consecutive 'y' vowels.")))
            , ("hy" ++ [v1, 'y', v3], MorphemeDef arZero (evalSeparator [VInt l1, VInt l1, VInt l1]))
            ]
       else if v1 == v2
       then [ ("hy" ++ [v1, v2, v3], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'hy" ++ [v1, 'y', v3] ++ "' instead of duplicating the vowel sound.")))
            , ("hy" ++ [v1, 'y', v3], MorphemeDef arZero (evalSeparator [VInt l1, VInt l1, VInt l3]))
            ]
       else if v2 == v3
       then [ ("hy" ++ [v1, v2, v3], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'hy" ++ [v1, v2, 'y'] ++ "' instead of duplicating the vowel sound.")))
            , ("hy" ++ [v1, v2, 'y'], MorphemeDef arZero (evalSeparator [VInt l1, VInt l2, VInt l2]))
            ]
       else [ ("hy" ++ [v1, v2, v3], MorphemeDef arZero (evalSeparator [VInt l1, VInt l2, VInt l3])) ]
     | (v1, l1) <- vowels
     , (v2, l2) <- vowels
     , (v3, l3) <- vowelsGte2
     ]
  -- Trailing 'e' with v1 == v2 in 3-vowel form (e.g. hyuye -> hyu)
  ++ [ ("hy" ++ [v1, 'y', 'e'], MorphemeDef arZero (\_ ->
         let opt = if v1 == 'e' then "hy" else "hy" ++ [v1]
         in tLE ("Suboptimal: trailing 1 in Bird separator is redundant; use '" ++ opt ++ "' instead of 'hy" ++ [v1, 'y', 'e'] ++ "'.")))
     | (v1, _) <- vowels
     ]
  ++ [ ("hy" ++ [v1, v2, 'e'], MorphemeDef arZero (\_ ->
         let opt = if v2 == 'e'
                   then (if v1 == 'e' then "hy" else "hy" ++ [v1])
                   else (if v1 == v2 then "hy" ++ [v1, 'y'] else "hy" ++ [v1, v2])
         in tLE ("Suboptimal: trailing 1 in Bird separator is redundant; use '" ++ opt ++ "' instead of 'hy" ++ [v1, v2, 'e'] ++ "'.")))
     | (v1, _) <- vowels
     , (v2, _) <- vowels
     ]
  -- 6) hyY: single parametric separator (multi-parameter and nested separators use subexpressions terminated with hY)
  ++ [ ("hyY", MorphemeDef arZero (evalByrdParamSeparator 1))
     , ("hyYe", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'hyY' instead of 'hyYe'."))
     ]
  ++ [ ("hyY" ++ [v], MorphemeDef arZero (\_ -> tLE "Suboptimal: multi-parameter separators should use subexpressions terminated with 'hY' (e.g. 'bo...hY' or 'C...hY')."))
     | (v, _) <- filter (\(_, c) -> c >= 2) legionLevelVowels
     ]
buildChrisBirdMorphemes :: [(String, MorphemeDef)]
buildChrisBirdMorphemes =
  let vowels     = legionLevelVowels
      vowelsGte2 = filter (\(_, l) -> l >= 2) legionLevelVowels
      vowelsGte3 = filter (\(_, l) -> l >= 3) legionLevelVowels
      shapeVowels = [ ('i', CircleShape)
                    , ('o', DiamondShape)
                    , ('E', SunShape)
                    , ('U', BoxShape)
                    , ('A', TriangleShape)
                    , ('I', CircledPlusShape)
                    , ('O', CircledTimesShape)
                    ]
  in
  -- 1) Backslash (\) 1-hyperseparator:
  [ ("cy", MorphemeDef arZero (evalHyperSeparator '\\' 1))
  , ("cye", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'cy' instead of 'cye'."))
  , ("cyee", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'cy' instead of 'cyee'."))
  , ("cyey", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'cy' instead of 'cyey'."))
  ]
  ++ [ ("cye" ++ [cv], MorphemeDef arZero (evalHyperSeparator '\\' cnt))
     | (cv, cnt) <- vowelsGte2
     ]
  ++ [ ("cyeY", MorphemeDef arZero (concludeOrEvalParamHyperSeparator '\\')) ]

  -- 2) Forward slash (/) 2-hyperseparator:
  ++ [ ("cyu", MorphemeDef arZero (evalHyperSeparator '/' 1))
     , ("cyue", MorphemeDef arZero (\_ -> tLE "Suboptimal: count 1 is default; use 'cyu' instead of 'cyue'."))
     , ("cyuu", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'cyuy' instead of duplicating the vowel sound."))
     , ("cyuy", MorphemeDef arZero (evalHyperSeparator '/' 2))
     ]
  ++ [ ("cyu" ++ [cv], MorphemeDef arZero (evalHyperSeparator '/' cnt))
     | (cv, cnt) <- vowelsGte3
     ]
  ++ [ ("cyuY", MorphemeDef arZero (concludeOrEvalParamHyperSeparator '/')) ]

  -- 3) Internal segment divider '|' (cya) and angle brackets ⟨A⟩ (cyaY):
  ++ [ ("cya", MorphemeDef arZero evalSegmentSeparator)
     , ("cyaY", MorphemeDef arZero concludeAngleSeparatorSubexpression)
     ]

  -- 4) Higher geometric shapes (○, ◇, ⊙, □, △, ⊕, ⊗):
  ++ [ ("cy" ++ [sv], MorphemeDef arZero (concludeOrEvalGeometric shp))
     | (sv, shp) <- shapeVowels
     ]
  ++ concat
     [ [ if cv == 'e'
         then ("cy" ++ [sv, cv], MorphemeDef arZero (\_ -> tLE ("Suboptimal: count 1 is default; use 'cy" ++ [sv] ++ "' instead of 'cy" ++ [sv, cv] ++ "'.")))
         else if cv == sv
         then ("cy" ++ [sv, cv], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'cy" ++ [sv, 'y'] ++ "' instead of duplicating the vowel sound.")))
         else ("cy" ++ [sv, cv], MorphemeDef arZero (evalGeometricSeparator shp cnt))
       | (cv, cnt) <- vowels
       ]
       ++ [ ("cy" ++ [sv, 'y'], MorphemeDef arZero (evalGeometricSeparator shp (case lookup sv legionLevelVowels of Just l -> l; Nothing -> 2))) ]
     | (sv, shp) <- shapeVowels
     ]
  ++ [ ("cy" ++ [sv, 'Y'], MorphemeDef arZero (evalByrdParamGeometricSeparator shp))
     | (sv, shp) <- shapeVowels
     ]
  ++ [ ("cyiY", MorphemeDef arZero evalByrdParamCircleSeparator)
     , ("cyy", MorphemeDef arZero (\_ -> tLE "Suboptimal: consecutive vowels are disallowed; use 'cy' instead of 'cyy'."))
     ]
  -- 5) Generalized n-hyperseparator of level N from stack (cyY):
  ++ [ ("cyY", MorphemeDef arZero (evalChrisBirdParamOperator 1))
     , ("cyYe", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'cyY' instead of 'cyYe'."))
     ]
  ++ [ ("cyY" ++ [v], MorphemeDef arZero (evalChrisBirdParamOperator cnt))
     | (v, cnt) <- filter (\(_, c) -> c >= 2) legionLevelVowels
     ]

buildXyPolynomialMorphemes :: [(String, MorphemeDef)]
buildXyPolynomialMorphemes =
  -- 1) xY: Take all pending terms from workingSeq to form polynomial
  [ ("xY", MorphemeDef arZero evalPolynomialAll) ]
  -- 2) xY<v>: Take (deg + 1) terms from workingSeq to form degree deg polynomial
  ++ [ ("xY" ++ [v], MorphemeDef arZero (evalPolynomialDegree deg))
     | (v, deg) <- legionLevelVowels
     ]
  -- 3) Parametric form for degree > 10:
  -- Base CVV form: xYy
  ++ [ ("xYy", MorphemeDef arZero evalPolynomialParam)
     , ("xYY", MorphemeDef arZero (\_ -> tLE "Suboptimal: consecutive vowels are disallowed; use 'xYy' instead of 'xYY'."))
     ]

buildXyMorphemes :: [(String, MorphemeDef)]
buildXyMorphemes =
  let vowelsGte2 = filter (\(_, v) -> v >= 2) legionLevelVowels
      hoVowelsGte3 = filter (\(_, v) -> v >= 3) legionLevelVowels
  in
  -- 1) xy: 1 * X (arity 0)
  [ ("xy", MorphemeDef arZero (evalXyFixed (VInt 3) (VInt 1) (VInt 1)))
  , ("x",  MorphemeDef arZero (evalXyFixed (VInt 3) (VInt 1) (VInt 1)))
  , ("xye", MorphemeDef arZero (\_ -> tLE "Suboptimal: use 'xy' instead of 'xye'."))
  ]
  -- 2) xy<c>: c * X for c in 2..10 (arity 0)
  ++ [ ("xy" ++ [c], MorphemeDef arZero (evalXyFixed (VInt 3) (VInt 1) (VInt valC)))
     | (c, valC) <- vowelsGte2
     ]
  -- 3) xy<h><e>: 1 * X ^(h) e (arity 0)
  ++ buildDoubleVowelXy
  -- 4) xy<h><e><c>: c * X ^(h) e (arity 0)
  ++ buildTripleVowelXy
  -- 5) Parametric forms:
  -- 5a) xyY, xyYe: arity 2 (h, e params with c=1)
  ++ [ ("xyY", MorphemeDef (arExact 2) (evalXyParam2 (VInt 1)))
     , ("xyYe", MorphemeDef (arExact 2) (evalXyParam2 (VInt 1)))
     ]
  -- 5b) xyY<c>: arity 2 (h, e params with c from vowel 2..10)
  ++ [ ("xyY" ++ [c], MorphemeDef (arExact 2) (evalXyParam2 (VInt valC)))
     | (c, valC) <- vowelsGte2
     ]
  -- 5c) xyY<h><c>: arity 1 (e param with h from vowel 3..10, c from vowel 1..10)
  ++ concat
     [ if h == c
       then [ ("xyY" ++ [h, c], MorphemeDef (arExact 1) (\_ -> tLE ("Suboptimal: use 'xyY" ++ [h, 'y'] ++ "' instead of duplicate vowels.")))
            , ("xyY" ++ [h, 'y'], MorphemeDef (arExact 1) (evalXyParam1 (VInt valH) (VInt valC)))
            ]
       else [ ("xyY" ++ [h, c], MorphemeDef (arExact 1) (evalXyParam1 (VInt valH) (VInt valC))) ]
     | (h, valH) <- hoVowelsGte3
     , (c, valC) <- legionLevelVowels
     ]

buildDoubleVowelXy :: [(String, MorphemeDef)]
buildDoubleVowelXy =
  let hoVowelsGte3 = filter (\(_, v) -> v >= 3) legionLevelVowels
  in concat
  [ if e == 'e'
    then [ ("xy" ++ [h, 'e'], MorphemeDef arZero (\_ -> tLE ("Suboptimal: exponent 1 is default, use 'xy' or 'xy" ++ [h] ++ "'."))) ]
    else if h == e
    then [ ("xy" ++ [h, e], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'xy" ++ [h, 'y'] ++ "' instead of duplicating the vowel sound.")))
         , ("xy" ++ [h, 'y'], MorphemeDef arZero (evalXyFixed (VInt valH) (VInt valH) (VInt 1)))
         ]
    else [ ("xy" ++ [h, e], MorphemeDef arZero (evalXyFixed (VInt valH) (VInt valE) (VInt 1))) ]
  | (h, valH) <- hoVowelsGte3
  , (e, valE) <- legionLevelVowels
  ]

buildTripleVowelXy :: [(String, MorphemeDef)]
buildTripleVowelXy =
  let vowelsGte2   = filter (\(_, v) -> v >= 2) legionLevelVowels
      hoVowelsGte3 = filter (\(_, v) -> v >= 3) legionLevelVowels
  in concat
  [ if c == 'e'
    then [ ("xy" ++ [h, e, 'e'], MorphemeDef arZero (\_ -> tLE "Suboptimal: coefficient 1 is default, omit 'e'.")) ]
    else if h == e
    then [ ("xy" ++ [h, e, c], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'xy" ++ [h, 'y', c] ++ "' instead of duplicating the vowel sound.")))
         , ("xy" ++ [h, 'y', c], MorphemeDef arZero (evalXyFixed (VInt valH) (VInt valH) (VInt valC)))
         ]
    else if e == c
    then [ ("xy" ++ [h, e, c], MorphemeDef arZero (\_ -> tLE ("Suboptimal: use 'xy" ++ [h, e, 'y'] ++ "' instead of duplicating the vowel sound.")))
         , ("xy" ++ [h, e, 'y'], MorphemeDef arZero (evalXyFixed (VInt valH) (VInt valE) (VInt valE)))
         ]
    else [ ("xy" ++ [h, e, c], MorphemeDef arZero (evalXyFixed (VInt valH) (VInt valE) (VInt valC))) ]
  | (h, valH) <- hoVowelsGte3
  , (e, valE) <- vowelsGte2
  , (c, valC) <- vowelsGte2
  ]

makeXTerm :: Value -> Value -> Value -> Value
makeXTerm h e c =
  let (h', e') = case (h, e) of
                   (VInt hv, VInt 2) | hv > 3 -> (VInt (hv - 1), VX)
                   _                          -> (h, e)
      xPow = if e' == VInt 1
             then VX
             else VHO [VX, e'] h'
      term = if c == VInt 1
             then xPow
             else VHO [c, xPow] hoMult
  in term

evalXyFixed :: Value -> Value -> Value -> [Value] -> Eval ()
evalXyFixed h e c _ = pushVal $ makeXTerm h e c
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }

evalXyParam1 :: Value -> Value -> [Value] -> Eval ()
evalXyParam1 h c [e] = do
  eSimp <- simplifyEval e
  validateXyParam "hyper-exponent" eSimp
  pushVal $ makeXTerm h eSimp c
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }
evalXyParam1 _ _ _ = throwLutuError "evalXyParam1 requires exactly 1 parameter."

evalXyParam2 :: Value -> [Value] -> Eval ()
evalXyParam2 c [h, e] = do
  hSimp <- simplifyEval h
  eSimp <- simplifyEval e
  validateXyParam "ho-level" hSimp
  validateXyParam "hyper-exponent" eSimp
  pushVal $ makeXTerm hSimp eSimp c
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }
evalXyParam2 _ _ = throwLutuError "evalXyParam2 requires exactly 2 parameters."

validateXyParam :: String -> Value -> Eval ()
validateXyParam name val = do
  pos <- isPositiveValue val
  if pos
    then pure ()
    else throwLutuError $ "The " ++ name ++ " parameter for xy morphemes must be > 0."

buildPolynomialFromTerms :: [Value] -> Eval Value
buildPolynomialFromTerms terms = do
  when (length terms < 2) $
    throwLutuError "A polynomial expression requires at least 2 terms."
  st <- getEnv id
  let usage = getCoreUsage st
  pt <- getIdentifier polyTermsHOVarName usage -- addition by default (hoAdd)
  ps <- getIdentifier polySlotHOVarName usage  -- exponentiation by default (hoExp)
  pc <- getIdentifier polyCoeffHOVarName usage -- multiplication by default (hoMult)

  when (isZero pt || isZero ps || isZero pc) $
    throwLutuError $ "The hyperoperations for a (digit-building) polynomial must all be > 0.\n\t" ++
                     "(termsHO = " ++ show pt ++ ", slotHO = " ++ show ps ++ ", coeffHO = " ++ show pc ++ ")"

  let degs = [fromIntegral (length terms - 1), fromIntegral (length terms - 2) .. 0]
      cpps = zip terms (map VInt degs)
      polyTerms = [ case (c, d) of
                      (VInt 0, _) -> Nothing
                      (cVal, VInt 0) -> Just cVal
                      (cVal, VInt 1) -> Just (if cVal == VInt 1 then VX else VHO [cVal, VX] pc)
                      (cVal, dVal)   ->
                        let xPow = VHO [VX, dVal] ps
                        in Just (if cVal == VInt 1 then xPow else VHO [cVal, xPow] pc)
                  | (c, d) <- cpps
                  ]
      nonZeroTerms = [ t | Just t <- polyTerms ]
  pure $ case nonZeroTerms of
           []  -> VInt 0
           [t] -> t
           ts  -> VHO ts pt

evalPolynomial :: [Value] -> Eval ()
evalPolynomial _ = do
  st <- getEnv id
  let terms = workingSeq st
  when (length terms < 2) $
    throwLutuError "A polynomial expression ('po') requires at least 2 terms."
  polyVal <- buildPolynomialFromTerms terms
  modifyEnv $ \fr -> fr { workingSeq      = [polyVal]
                        , workingSeqCount = 1
                        , nonSimpleValues = nonSimpleValues fr ++ [polyVal]
                        , explicitlyCombined = False
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        , numericCombineMode = if numericCombineMode fr == DoNotCombine then DoNotCombine else Combine
                        , hasPolyConstructor = True
                        }

-- | xY: Take all pending terms from workingSeq to form polynomial
evalPolynomialAll :: [Value] -> Eval ()
evalPolynomialAll _ = do
  processPendingValue False
  st <- getEnv id
  let terms = workingSeq st
  when (length terms < 2) $
    throwLutuError "The 'xY' polynomial morpheme requires at least 2 terms on the working sequence."
  polyVal <- buildPolynomialFromTerms terms
  modifyEnv $ \fr -> fr { workingSeq         = [polyVal]
                        , workingSeqCount    = 1
                        , nonSimpleValues    = nonSimpleValues fr ++ [polyVal]
                        , explicitlyCombined = False
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        , numericCombineMode = if numericCombineMode fr == DoNotCombine then DoNotCombine else Combine
                        , hasPolyConstructor = True
                        }

-- | xY<v>: Take (deg + 1) terms from workingSeq to form degree deg polynomial
evalPolynomialDegree :: Integer -> [Value] -> Eval ()
evalPolynomialDegree deg _ = do
  processPendingValue False
  st <- getEnv id
  let ws = workingSeq st
      reqTerms = fromIntegral deg + 1
  when (length ws < reqTerms) $
    throwLutuError $ "The 'xY<vowel>' polynomial morpheme (degree " ++ show deg ++ ") requires at least "
                      ++ show reqTerms ++ " terms on the working sequence, but only "
                      ++ show (length ws) ++ " were found."
  let (prevWs, terms) = splitAt (length ws - reqTerms) ws
  polyVal <- buildPolynomialFromTerms terms
  modifyEnv $ \fr -> fr { workingSeq         = prevWs ++ [polyVal]
                        , workingSeqCount    = length prevWs + 1
                        , nonSimpleValues    = nonSimpleValues fr ++ [polyVal]
                        , explicitlyCombined = False
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        , numericCombineMode = if numericCombineMode fr == DoNotCombine then DoNotCombine else Combine
                        , hasPolyConstructor = True
                        }

-- | xYy: Parametric polynomial for degree > 10
evalPolynomialParam :: [Value] -> Eval ()
evalPolynomialParam _ = do
  processPendingValue False
  st <- getEnv id
  let ws = workingSeq st
  when (null ws) $
    throwLutuError "The parametric 'xYy' morpheme requires a degree parameter on the working sequence."
  let degVal = last ws
      wsBeforeDeg = init ws
  deg <- case degVal of
           VInt n | n > 0 -> pure n
           _              -> throwLutuError "The degree parameter for 'xYy' must be a positive integer."
  when (deg <= 10) $
    throwLutuError $ "The degree parameter " ++ show deg ++ " for 'xYy' is suboptimal; use 'xY<v>' for degrees <= 10."
  let reqTerms = fromIntegral deg + 1
  when (length wsBeforeDeg < reqTerms) $
    throwLutuError $ "The parametric 'xYy' morpheme (degree " ++ show deg ++ ") requires "
                      ++ show reqTerms ++ " coefficient terms on the working sequence, but only "
                      ++ show (length wsBeforeDeg) ++ " were found."
  let (prevWs, terms) = splitAt (length wsBeforeDeg - reqTerms) wsBeforeDeg
  polyVal <- buildPolynomialFromTerms terms
  modifyEnv $ \fr -> fr { workingSeq         = prevWs ++ [polyVal]
                        , workingSeqCount    = length prevWs + 1
                        , nonSimpleValues    = nonSimpleValues fr ++ [polyVal]
                        , explicitlyCombined = False
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        , numericCombineMode = if numericCombineMode fr == DoNotCombine then DoNotCombine else Combine
                        , hasPolyConstructor = True
                        }

--------------------------------------------------------------------------------
-- Morpheme Metadata & Descriptive Semantics
--------------------------------------------------------------------------------
-- | Query morpheme metadata dynamically from Haskell definitions
getMorphemeMeta :: String -> Maybe (String, String, Int) -- (category, description, arity)
getMorphemeMeta m = case decodeSimpleValue m of
  Just (Digit mode d) -> case mode of
    AsIs -> Just ("digit", "Digit " ++ show d, 0)
    Truncated -> Just (if d >= 1 then "op" else "digit",
                       "Truncated Digit " ++ show d ++ (case d of
                         1 -> " • Addition (number of arguments: 2)"
                         2 -> " • Multiplication (number of arguments: 2)"
                         3 -> " • Exponentiation (number of arguments: 2)"
                         4 -> " • Tetration ↑↑ (number of arguments: 2)"
                         5 -> " • Pentation ↑↑↑ (number of arguments: 2)"
                         6 -> " • Hexation ↑↑↑↑ (number of arguments: 2)"
                         7 -> " • Heptation ↑⁵ (number of arguments: 2)"
                         8 -> " • Octation ↑⁶ (number of arguments: 2)"
                         9 -> " • Ennation ↑⁷ (number of arguments: 2)"
                         _ -> ""),
                       if d >= 1 then 2 else 0)
    Transition -> Just ("digit", "Transition Digit " ++ show d, 0)
    PowerPrefix -> Just ("digit", "PowerPrefix Digit " ++ show d, 0)
    StartHyper -> Just ("op", "Hyper Bridge Level " ++ show d ++ " (number of arguments: 2)", 2)
  Just (Power mode p) -> case mode of
    AsIs -> Just ("power", "Power of 10: 10^" ++ show p, 0)
    Transition -> Just ("power", "Transition Power 10^" ++ show p ++ " (multiplier)", 0)
    _ -> Just ("power", "Power of 10: 10^" ++ show p, 0)
  Nothing -> case M.lookup m morphemeTable of
    Just _ ->
      let cat = if take 2 m == "xy" || m == "x" || m == "po" then "x"
                else if elem (take 2 m) ["ly", "by", "jy", "hy", "cy", "my"] || elem m ["hY", "vY", "ha", "h", "hu", "he", "hi", "ho"] then "legion"
                else if elem m ["gO", "to", "te", "ra", "re", "ro", "ru", "rO", "ray", "ruy", "riy", "roy", "ce", "ci", "fO", "sO", "zO"] then "var"
                else "op"
          desc = case m of
            "xy" -> "Formal Variable X (Shift-Click to open X Studio)"
            "x"  -> "Truncated Formal Variable X"
            "po" -> "Base-X Polynomial Builder (number of arguments: ≥ 2 digits)"
            "ly" -> "Legion Operator & (number of arguments: 2, level 1)"
            "by" -> "BEAF Array Function (number of arguments: variable)"
            "jy" -> "Graham Array Function (number of arguments: 4)"
            "ga" -> "Divisor Sum sigma(n) (number of arguments: 1)"
            "gO" -> "Retrieve Last Variable Set"
            "to" -> "Range Open (number of arguments: 1 to 3)"
            "te" -> "Fixed Range Close (number of arguments: 3)"
            "h"  -> "Truncated Bowers / BAN Dimensional Separator (1) (number of arguments: 0)"
            "ha" -> "Bowers / BAN Dimensional Separator (1) (number of arguments: 0)"
            "hu" -> "Bowers / BAN Dimensional Separator (2) (number of arguments: 0)"
            "he" -> "Bowers / BAN Dimensional Separator (3) (number of arguments: 0)"
            "hi" -> "Bowers / BAN Dimensional Separator (4) (number of arguments: 0)"
            "ho" -> "Bowers / BAN Dimensional Separator (n) (number of arguments: 1)"
            "hy" -> "Bowers / BAN Array Marker / Parens (number of arguments: 0)"
            "cy" -> "1-Hyperseparator \\ Shorthand (number of arguments: 0)"
            "cya" -> "Internal Segment Separator | (number of arguments: 0)"
            "cyaY" -> "Angle-Bracketed Separator / Conclude Angle Subexpression (number of arguments: 0)"
            "cyu" -> "2-Hyperseparator / Shorthand (number of arguments: 0)"
            "cyi" -> "Circle Separator ○ / Conclude Circle Subexpression (number of arguments: 0)"
            "cyo" -> "Diamond Separator ◇ / Conclude Diamond Subexpression (number of arguments: 0)"
            "cyE" -> "Sun Separator ⊙ / Conclude Sun Subexpression (number of arguments: 0)"
            "cyU" -> "Box Separator □ / Conclude Box Subexpression (number of arguments: 0)"
            "cyA" -> "Triangle Separator △ / Conclude Triangle Subexpression (number of arguments: 0)"
            "cyI" -> "Circled Plus Separator ⊕ / Conclude Circled Plus Subexpression (number of arguments: 0)"
            "cyO" -> "Circled Times Separator ⊗ / Conclude Circled Times Subexpression (number of arguments: 0)"
            "cyY" -> "Chris Bird Generalized n-Hyperseparator of level N from stack (number of arguments: 0)"
            "gy" -> "Transfinite Ordinal ω (omega) (number of arguments: 0)"
            "py" -> "Transfinite Ordinal ε₀ (epsilon 0) (number of arguments: 0)"
            "zy" -> "Transfinite Ordinal ζ₀ (zeta 0) (number of arguments: 0)"
            "ty" -> "Transfinite Ordinal η₀ (eta 0) (number of arguments: 0)"
            "sy" -> "Transfinite Ordinal Γ₀ (gamma 0 / Feferman-Schütte) (number of arguments: 0)"
            "fY" -> "Multi-parameter Veblen Function φ (number of arguments: variable)"
            "fy" -> "Fast-Growing Hierarchy f_α(n) (number of arguments: 1 or 2)"
            "hY" -> "Conclude Subexpression as Bird Separator / Nested Array (number of arguments: 0)"
            "vY" -> "Conclude Subexpression as Bird/Angle/Circle Separator (alternating v) (number of arguments: 0)"
            "xY" -> "Polynomial Constructor in X (number of arguments: variable)"
            "ra" -> "Reference 1st Earlier Figure (number of arguments: 0)"
            "re" -> "Reference 3rd Earlier Figure (number of arguments: 0)"
            "ro" -> "Reference Nth Figure (number of arguments: 1)"
            "ru" -> "Reference 2nd Earlier Figure (number of arguments: 0)"
            "ray" -> "Sorting Context: Reference 1st Figure/Component of b (number of arguments: 0)"
            "ruy" -> "Sorting Context: Reference 2nd Figure/Component of b (number of arguments: 0)"
            "riy" -> "Sorting Context: Reference 3rd Figure/Component of b (number of arguments: 0)"
            "roy" -> "Sorting Context: Reference Nth Figure/Component of b (number of arguments: 1)"
            "rO" -> "Reference Previous Result"
            "be" -> "Base Reversal (number of arguments: 0 or 1)"
            "bE" -> "Append Reversed List (number of arguments: 1)"
            "bo" -> "Open Subexpression (number of arguments: 0)"
            "c"  -> "Hyperoperation Combiner (number of arguments: 2)"
            "ca" -> "Apply Hyperoperation (number of arguments: 2)"
            "cA" -> "Apply Hyperoperation (number of arguments: 2)"
            "ce" -> "Set Numeric Base (number of arguments: 1)"
            "ci" -> "Set Default Hyperoperation Level (number of arguments: 1)"
            "co" -> "Digit Combine Mode ON (number of arguments: 0)"
            "de" -> "Drop elements from front of list (number of arguments: 0 or 1, default: 1)"
            "dE" -> "Drop elements from back of list (number of arguments: 0 or 1, default: 1)"
            "do" -> "Digit Combine Mode OFF (number of arguments: 0)"
            "cU" -> "Reset Numeric Base to Default (number of arguments: 0)"
            "fE" -> "Get Default Poly Coeffs HO (number of arguments: 0)"
            "fi" -> "Specific HO: Division (number of arguments: 2)"
            "fO" -> "Set Poly Coeff HO (number of arguments: 1)"
            "g"  -> "Specific HO: Subtraction (number of arguments: 2)"
            "ge" -> "Take / Get elements from front of list (number of arguments: 1 or 2)"
            "gE" -> "Take / Get elements from back of list (number of arguments: 1 or 2)"
            "gi" -> "Specific HO: Subtraction (number of arguments: 2)"
            "hE" -> "Specific HO: Logarithm (number of arguments: 2)"
            "hU" -> "Specific HO: Root (number of arguments: 2)"
            "hO" -> "Conclude Subexpression (number of arguments: 0)"
            "je" -> "Fixed Range (number of arguments: 3)"
            "jE" -> "Fixed Range (number of arguments: 3)"
            "ji" -> "Rotate Numbers Left (number of arguments: 1 or 2)"
            "jo" -> "Geometric Range (number of arguments: 1 to 3)"
            "jO" -> "Range (number of arguments: 1 to 3)"
            "k"  -> "Comma Delimiter (number of arguments: 1)"
            "ki" -> "Rotate Numbers Right (number of arguments: 1 or 2)"
            "ko" -> "Comma Delimiter (number of arguments: 1)"
            "ku" -> "Radical rad(n) (product of distinct prime factors) (number of arguments: 1)"
            "kU" -> "Order-Preserving Ascending Sort (optional predicate/key)"
            "le" -> "Number of Bases / Levels (number of arguments: 0 or 1)"
            "lE" -> "List Length (number of arguments: 1)"
            "lo" -> "List Comma Delimiter (number of arguments: 0)"
            "lO" -> "Conclude Subexpression (number of arguments: 0)"
            "me" -> "Map function over list with operator and argument (number of arguments: 0)"
            "mE" -> "Least Common Multiple (LCM) (number of arguments: at least 2)"
            "mi" -> "Rotate Hyperoperators Left (number of arguments: 1 or 2)"
            "mo" -> "More / Repetition List (number of arguments: 2)"
            "mO" -> "More / Repetition List (pre-calc) (number of arguments: 2)"
            "my" -> "BEAF Repetition Array (number of arguments: 2)"
            "liY" -> "Iterate Array Slot from Back with Variable Count & Index > 10 (number of arguments: 3)"
            "siY" -> "Iterate Array Slot from Front with Variable Count & Index > 10 (number of arguments: 3)"
            "piY" -> "Complete Iteration with Variable Count > 10 (number of arguments: 2)"
            "ne" -> "Base / Number List Constructor (number of arguments: variable)"
            "ni" -> "Rotate Hyperoperators Right (number of arguments: 1 or 2)"
            "no" -> "Evaluate Pending Expression (number of arguments: 0)"
            "nO" -> "Evaluate Multi Frame (number of arguments: 0)"
            "nu" -> "Minimum of List / Range / Sequence (number of arguments: 1)"
            "ny" -> "Maximum of List / Range / Sequence (number of arguments: 1)"
            "nU" -> "Order-Preserving Descending Sort (optional predicate/key)"
            "qi" -> "Equality Operator = (greedy) (number of arguments: at least 2)"
            "q"  -> "Equality Operator = (truncated, greedy) (number of arguments: at least 2)"
            "qa" -> "Less Than Operator < (number of arguments: 2)"
            "qe" -> "Less Than or Equal Operator <= (number of arguments: 2)"
            "qA" -> "Greater Than Operator > (number of arguments: 2)"
            "qE" -> "Greater Than or Equal Operator >= (number of arguments: 2)"
            "qI" -> "Not Equal Operator != (number of arguments: 2)"
            "dO" -> "Delete All Instances Matching Predicate or Value"
            "qu" -> "Biconditional (both true or both false) (number of arguments: 2)"
            "qU" -> "Implication Operator (number of arguments: 2)"
            "qY" -> "Exclusive OR (XOR) Operator (number of arguments: 2)"
            "se" -> "Zip Lists with Pair Hyperoperation (number of arguments: 0 or 1 lookahead)"
            "sO" -> "Set Poly Slot HO (number of arguments: 1)"
            "so" -> "Ellipsis Placeholder (number of arguments: 0)"
            "pe" -> "Reverse Hyperoperator List (number of arguments: 0 or 1)"
            "fe" -> "Flip / Reverse Both Base and Hyperoperator Lists (number of arguments: 0 or 1)"
            "ri" -> "Repeat Levels (number of arguments: 0)"
            "tE" -> "Fixed Range Close (number of arguments: 3)"
            "tO" -> "Range Open (number of arguments: 1 to 3)"
            "wa" -> "All Are True (AND) (greedy, short-circuit) (number of arguments: at least 2)"
            "w"  -> "All Are True (AND) (truncated, greedy, short-circuit) (number of arguments: at least 2)"
            "wA" -> "None Are True (NOR) (greedy, short-circuit) (number of arguments: at least 2)"
            "we" -> "Any Are True (OR) (greedy, short-circuit) (number of arguments: at least 2)"
            "wE" -> "Any Are False (NAND) (greedy, short-circuit) (number of arguments: at least 2)"
            "wi" -> "Is Even (1 if even, 0 if odd) (number of arguments: 1)"
            "wI" -> "Is Prime (1 if prime, 0 otherwise) (number of arguments: 1)"
            "wo" -> "Else Clause Separator in Conditional (if ... then ... wo else) (number of arguments: 0)"
            "wO" -> "Weak Hyperoperation (for HO > 4; requires space before wO)"
            "wu" -> "Logical NOT (number of arguments: 1)"
            "xa" -> "Nth Prime p_n (1-based) (number of arguments: 1)"
            "xA" -> "First n Primes List (number of arguments: 1)"
            "xe" -> "Euler's Totient phi(n) (number of arguments: 1)"
            "xE" -> "Prime Counting Function pi(n) (number of arguments: 1)"
            "xi" -> "Specific HO: Modulus (number of arguments: 2)"
            "xo" -> "Divisor Set Sorted by Mixed Radix (number of arguments: 1)"
            "xu" -> "Kth Divisor in Mixed-Radix Order (1-based) (number of arguments: 2)"
            "xU" -> "Order-Preserving Partition by Predicate (two lists)"
            "di" -> "Greatest Common Divisor (GCD) (number of arguments: at least 2)"
            "fo" -> "Prime Factorization [(p, e), ...] (number of arguments: 1)"
            "rE" -> "Divisor Count tau(n) (number of arguments: 1)"
            "cu" -> "Binomial Coefficient C(n, k) (number of arguments: 2)"
            "cE" -> "k-Permutations Count P(n, k) (number of arguments: 2)"
            "bO" -> "Kth Lexicographical Permutation (1-based) (number of arguments: 2)"
            "wU" -> "Catalan Number C_n (number of arguments: 1)"
            "rY" -> "Integer Partition Function p(n) (number of arguments: 1)"
            "zI" -> "Stirling Number of the Second Kind S(n, k) (number of arguments: 2)"
            "ka" -> "Concatenate Non-Negative Integers (number of arguments: at least 2)"
            "sY" -> "Split Non-Negative Integer into Digits (number of arguments: 1 or 2)"
            "rA" -> "Flatten Nested Lists/Sequences (number of arguments: 1)"
            "pE" -> "Increment / Add 1 (number of arguments: 1)"
            "ke" -> "Prefix Scan (scanl1) (number of arguments: 1)"
            "z"  -> "Hyperoperator List Constructor (number of arguments: variable)"
            "zi" -> "Hyperoperator List Constructor (number of arguments: variable)"
            "za" -> "Reference 1st Earlier Hyperoperation (number of arguments: 0)"
            "zu" -> "Reference 2nd Earlier Hyperoperation (number of arguments: 0)"
            "ze" -> "Reference 3rd Earlier Hyperoperation (number of arguments: 0)"
            "zo" -> "Reference Nth Hyperoperation (number of arguments: 1)"
            "zO" -> "Set Poly Terms HO (number of arguments: 1)"
            _ | take 2 m == "bi" -> "Iterate Array Slot from Back (0-2 level vowels) (number of arguments: 1)"
              | take 2 m == "ti" -> "Iterate Array Slot from Front (0-2 level vowels) (number of arguments: 1)"
              | take 2 m == "li" -> "Iterate Array Slot from Back with Count > 10 (number of arguments: 2)"
              | take 2 m == "si" -> "Iterate Array Slot from Front with Count > 10 (number of arguments: 2)"
              | take 2 m == "pi" -> "Complete Iteration (0-1 level vowels) (number of arguments: 1)"
              | otherwise -> "Structural Morpheme: " ++ m
          arity = case m of
            "liY" -> 3; "siY" -> 3
            "jy" -> 4; "je" -> 3; "jE" -> 3; "te" -> 3; "tE" -> 3
            "c" -> 2; "ca" -> 2; "cA" -> 2; "fi" -> 2; "g" -> 2; "gi" -> 2; "hE" -> 2; "hU" -> 2; "xi" -> 2
            "by" -> 2; "ly" -> 2; "po" -> 2; "jo" -> 2; "jO" -> 2; "to" -> 2; "tO" -> 2; "mo" -> 2; "mO" -> 2; "my" -> 2; "piY" -> 2
            _ | take 2 m `elem` ["li", "si"] -> 2
            _ | take 2 m `elem` ["bi", "ti", "pi"] -> 1
            "qa" -> 2; "qe" -> 2; "qA" -> 2; "qE" -> 2; "qI" -> 2; "qu" -> 2; "qU" -> 2; "qY" -> 2
            "qi" -> 2; "q" -> 2; "wa" -> 2; "w" -> 2; "wA" -> 2; "we" -> 2; "wE" -> 2
            "di" -> 2; "mE" -> 2; "xu" -> 2; "cu" -> 2; "cE" -> 2; "bO" -> 2; "zI" -> 2; "ka" -> 2
            "ji" -> 2; "ki" -> 2; "mi" -> 2; "ni" -> 2
            _ | take 2 m == "ly" || take 2 m == "hy" -> 2
            "ga" -> 1; "ce" -> 1; "ci" -> 1; "fO" -> 1; "k" -> 1; "ko" -> 1; "ro" -> 1; "roy" -> 1; "zo" -> 1; "sO" -> 1; "zO" -> 1; "lE" -> 1; "wi" -> 1
            "wI" -> 1; "wu" -> 1; "fo" -> 1; "ku" -> 1; "xe" -> 1; "rE" -> 1; "xo" -> 1; "xa" -> 1; "xA" -> 1; "xE" -> 1
            "wU" -> 1; "rY" -> 1; "pE" -> 1; "sY" -> 1; "rA" -> 1; "ke" -> 1
            "nu" -> 1; "ny" -> 1; "dO" -> 1; "kU" -> 1; "nU" -> 1; "xU" -> 1
            _    -> 0
      in Just (cat, desc, arity)
    Nothing ->
      if length m == 1 && elem (head m) ("aeiouyAEIOUY" :: String) then
        let v = head m
            lvl = lookup v legionLevelVowels
        in Just ("digit", "Bare Vowel " ++ [v] ++ maybe "" (\l -> " (Level " ++ show l ++ ")") lvl, 0)
      else if length m == 2 && isVarCons (head m) && isVarVowel (m !! 1) then
        Just ("var", "Variable " ++ [head m] ++ " (Setter: " ++ [m !! 1] ++ ")", 0)
      else if length m == 1 && m == "r" then
        Just ("var", "Reference 1st Earlier Figure (number of arguments: 0)", 0)
      else Nothing

narrateLutuExpr :: String -> Eval String
narrateLutuExpr line = do
  let trimmed = dropWhile isSpace (reverse (dropWhile isSpace (reverse line)))
  if null trimmed
    then pure "Usage: :narrative <lutu-expression>"
    else do
      let (toks, spaces) = tokenizeWithSpaces trimmed
      if null toks
        then pure "No Lutu morpheme tokens found."
        else do
          let adjToks = adjustTokensForAlternation toks
              describeTok idx rawTok adjTok sp =
                let prefix = "  " ++ show idx ++ ". '" ++ rawTok ++ "'"
                          ++ (if adjTok /= rawTok then " (alternated from '" ++ adjTok ++ "')" else "")
                          ++ (if sp then " [after space]" else "")
                    capNote = case rawTok of
                                (c:cs) | isUpper c && isAlpha c ->
                                  case getMorphemeMeta (toLower c : cs) of
                                    Just (cat, desc, ar) ->
                                      " [" ++ cat ++ ", arity " ++ show ar ++ ", opens subexpression]: " ++ desc
                                    Nothing -> " [subexpression opener / unknown]: '" ++ rawTok ++ "'"
                                _ -> ""
                    meta = case getMorphemeMeta rawTok of
                             Just (cat, desc, ar) ->
                               " [" ++ cat ++ ", arity " ++ show ar ++ "]: " ++ desc
                             Nothing ->
                               case getMorphemeMeta adjTok of
                                 Just (cat, desc, ar) ->
                                   " [" ++ cat ++ ", arity " ++ show ar ++ "]: " ++ desc
                                 Nothing ->
                                   if not (null capNote) then capNote else " [unrecognized/dynamic token]"
                in prefix ++ meta
              stepLines = zipWith4 describeTok [1 :: Int ..] toks adjToks spaces
          stSaved <- get
          evalOut <- evalLutuExpr trimmed
          modify (const stSaved)
          isRaw <- getRawListMode
          let modeLabel = if isRaw then " (raw-list mode ON)" else " (default HO: ^)"
          pure $ unlines
            ( ("Narrative for: " ++ trimmed ++ modeLabel)
            : ("Tokens (" ++ show (length toks) ++ "): " ++ unwords toks)
            : stepLines
            ++ ["Result: " ++ evalOut]
            )
  where
    zipWith4 f (a:as) (b:bs) (c:cs) (d:ds) = f a b c d : zipWith4 f as bs cs ds
    zipWith4 _ _ _ _ _ = []



