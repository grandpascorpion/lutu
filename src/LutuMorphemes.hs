module LutuMorphemes (evalLutuExpr, stripWhitespace, isMorphemeValidToBeginSubExpr, isValidInitialToken, morphemeTable, MorphemeDef(..), getMorphemeMeta) where

import LutuArity ( Arity(..), PeelType(..), arZero, arExact, arNoPull, arAtLeast, arNewSubExp, arSetVar, arSetVarSave, arLoadVar, arApplyHO, arBetween, arSpecAppHO, peelOffArity )
import LutuValueMorphemes ( decodeSimpleValue, evalSimpleValue )

import LutuDefines ( ArrayNotationType(..), NumericCombineMode(..), Result, Value(..), DebugSink(..), showVal
                   , isConsonant, isVowel, isNonExprStartingCons, isAltCons, isVarCons, isMorphToGetLastVarSet 
                   , numericBaseVarName, defaultHOLevelVarName, hoAdd, hoSub, hoDiv, hoRoot, hoLog, hoMult
                   , polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName
                   , validInitialPhonemeSet, i0, i1, i2, i3, i4
                   , isVarVowel, isMorphemeAVar, isNextVarChar, isInteger, isZero, getIntegerValue, legionLevelVowels, isXExpr
                   , isCVC, varBorderCheck
                   , SimpleValue(..), ValueMorphemeMode(..)
                   )

import LutuState ( Eval, EvalState(..), EvalFrame(..)
                 , concludeSubexpression, concludeSeparatorSubexpression, concludeAngleSeparatorSubexpression, concludeAlternatingSubexpression, evalPendingExpr, evalMultiFrame
                 , consecTruncations, consecConsonants {- , isValidTruncCommaSuccessor -}
                 , debugState, debug
                 , didLastMorphemeEndInVowel, getActualLastMorpheme, getCurrMorpheme, setAdjCurrMorpheme, postMorphemeFunctionProcessing
                 , finalizeAllFrames, checkToFinalizeAllButLastFrame, flattenNestedFramesToBase, setEvalMinPowerOf10
                 , get, getEnv, getFrameStack
                 , incrementTokenIndex
                 , loadDefaultIdentifier, loadIdentifier, setDefaultIdentifier, setInternalIdentifier, setDefaultIdentifier, loadNonSimpleValue, loadNthNonSimpleValue
                 , setNumericBaseToDefault, addRangeValue, addFixedLengthRangeValue, evalMoreRepetition, evalSeparator, evalHyperSeparator, evalAlternatingHyperSeparator, evalByrdParamHyperSeparator, evalAlternatingParamHyperSeparator, evalByrdParamSeparator, evalArrayParens
                 , initiateSubExpr
                 , modifyEnv
                 , setDigitCombineMode, setExplicitlyCombined, resetWithNewTokens, setTokenShape, finalSimplifyAndVerify, evalApplyHO, evalSpecificApplyHO, evalApplyHOImpl
                 , throwLutuError, sigmaEval, simplifyEval, isPositiveValue, atFinalToken, getCoreUsage, getIdentifier
                 )

import Control.Monad (when)
import Control.Monad.Except (tryError)
import Data.List (intercalate)
import Data.Char (toUpper, toLower, isAlpha, isUpper)
import qualified Data.Map as M
import qualified Data.Set as S

-- line-length saver
tLE :: String -> Eval a
tLE = throwLutuError

--------------------------------------------------------------------------------
-- The Lexer: Tokenization
--------------------------------------------------------------------------------
-- CV, C, CVV, CC.  goX / gOX handled as atomic tokens
tokenize :: String -> [String]
tokenize = impl False '0'
  where
    impl :: Bool -> Char -> String -> [String]
    impl _ _ [] = []

    -- Variable-related 3 -letter morphemes
    impl _ lc (c1:c2:c3:rest)
      | isVarCons c1 || (isVarCons lc && isAltCons c1), isVarVowel c2, isNextVarChar c3, isNonExprStartingCons c3, canStartMorpheme rest || canStartMorpheme (c3:rest) = 
        if canStartMorpheme (rest)
          then [[c1,c2,c3]] ++ impl (isVowel c3) c1 rest
          else [[c1,c2]] ++ impl (isVowel c2) c1 (c3:rest)


    -- CVVVV (specifically for 5-letter xy and hy morphemes: xyauy, hyuai, etc.)
    impl _ _ (c1:c2:c3:c4:c5:rest)
      | (toLower c1 == 'x' || toLower c1 == 'h') && c2 == 'y' && isVowel c3 && isVowel c4 && isVowel c5 =
        [ [c1,c2,c3,c4,c5] ] ++ impl (isVowel c5) c1 rest

    -- CVVV (specifically for legion / dimensional separator / xy / hy 4-letter morphemes: ly*, dy*, xy*, hy*)
    impl _ _ (c1:c2:c3:c4:rest)
      | (toLower c1 == 'l' || toLower c1 == 'd' || toLower c1 == 'x' || toLower c1 == 'h') && c2 == 'y' && isVowel c3 && isVowel c4 =
        [ [c1,c2,c3,c4] ] ++ impl (isVowel c4) c1 rest

    -- CVV
    impl _ _ (c1:c2:c3:rest)
      | isConsonant c1 && isVowel c2 && isVowel c3 =
        [ [c1,c2,c3] ] ++ impl (isVowel c3) c1 rest

    -- CV
    impl _ _ (c1:c2:rest)
--      | isNonExprStartingCons c1, isNonExprStartingCons c2, prevIsVowel, (null rest || canStartMorpheme rest) =  -- CC (these must be lowercase and cannot start a new subexpression)
--        [ [c1,c2] ] ++ impl (isVowel c2) c1 rest
      | isConsonant c1 && isVowel c2 = -- CV
        [ [c1,c2] ] ++ impl (isVowel c2) c1 rest

    -- C
    impl _ _ (c:rest)
      | isNonExprStartingCons c =
        [ [c] ] ++ impl (isVowel c) c rest

    impl _ _ rest = [rest] -- ZZZ: How to handle this?  error ("\nLogic Error: Invalid token sequence at point: " ++ show rest)

    canStartMorpheme (c:v:_)           | isConsonant c && isVowel v                 = True
    canStartMorpheme (c:v1:v2:_)       | isConsonant c && isVowel v1 && isVowel v2  = True
    canStartMorpheme (c:v1:v2:v3:_)    | isConsonant c && isVowel v1 && isVowel v2 && isVowel v3 = True
    canStartMorpheme (c:v1:v2:v3:v4:_) | isConsonant c && isVowel v1 && isVowel v2 && isVowel v3 && isVowel v4 = True
    canStartMorpheme (c1:c2:_)         | isNonExprStartingCons c1 && isNonExprStartingCons c2 = True
    canStartMorpheme [] = True
    canStartMorpheme _  = False

evalLutuExpr :: String -> Eval String
evalLutuExpr line = do
  let toks = tokenize line
  resetWithNewTokens toks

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
-- BE (reverse working sequence)
--------------------------------------------------------------------------------
evalBaseReversal :: [Value] -> Eval ()   
evalBaseReversal _ = do
  st <- getEnv id
  let currentBases = workingSeq st
  modifyEnv (\fr -> fr { workingSeq = reverse currentBases })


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
isReferralMorpheme s = elem s ["ra", "re", "ro", "ru", "r"]

evalMorphemeImpl :: String -> Eval ()
evalMorphemeImpl s = if isUpper then
                       case length s of
                         0 -> error "Logic error: evalMorphemeImpl was passed a null string"
                         1 -> tLE $ "Capitalized single character tokens: " ++ s ++ " are not allowed. Capitals indicate the beginning of a new subexpression and need form CV or CVV."
                         _ -> do 
                                newSubParams <- peelOffArity arNewSubExp
                                initiateSubExpr newSubParams
                                when (not $ isMorphemeValidToBeginSubExpr lowerC) (tLE $ "The morpheme was capitalized indicating a subexpr but it is not suitable to begin with this: " ++ s)
                                eMI True lowerC -- now handle the token in the lowercase state which has the semantic meaning
                     else
                       eMI False s
                     where fC      = head s
                           isUpper = fC == toUpper fC && isAlpha fC
                           lowerC  = (toLower fC):(tail s)

                           eMI :: Bool -> String -> Eval ()
                           eMI isSubExprStart m = do
                                     case m of
                                       -- First process the variables: goX / gOX and go/gO
                                       [ c1, v ]     | isVarCons c1, isVarVowel v -- Note this logic must be kept in sync with the "isMorphemeAVar" logic in LutuDefines.hs
                                                       -> evalVariables v ' '
                                       [ c1, v, c2 ] | isVarCons c1, isVarVowel v, isNextVarChar c2
                                                       -> evalVariables v c2
                                       [ c1, 'a' ]   | (c1 == 'c' || c1 == 'r') && not isSubExprStart -> do
                                                            lastMorpheme <- getActualLastMorpheme
                                                            vowelEnding  <- didLastMorphemeEndInVowel -- clean up this code
                                                            case lastMorpheme of
                                                              Just lm | vowelEnding && not (isMorphToGetLastVarSet lm) -> 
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

evalStructuralMorpheme :: String -> Eval ()
evalStructuralMorpheme s = do
  setExplicitlyCombined False
  def  <- lookupMorpheme s
  args <- peelOffArity (morphemeArity def)
  debugState $ "evalStructuralMorpheme = " ++ s ++ " -> args: " ++ (intercalate (", ") (map show args)) ++ " "
  morphemeEval def args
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
  [ ("be", MorphemeDef (arNoPull 2)  evalBaseReversal)
  , ("bo", MorphemeDef arNewSubExp   initiateSubExpr)
  -- , ("by", MorphemeDef (arAtLeast 4) evalBowersArray)
  , ("c",  MorphemeDef arApplyHO     (evalApplyHO False))
  , ("ca", MorphemeDef arApplyHO     (evalApplyHO False))
  , ("cA", MorphemeDef arApplyHO     (evalApplyHO True))
  , ("ce", MorphemeDef arSetVar      (setInternalIdentifier "Numeric Base" numericBaseVarName)) -- Set the base based on the default
  , ("ci", MorphemeDef arSetVar      (setInternalIdentifier "Default HO" defaultHOLevelVarName))
  , ("co", MorphemeDef arZero        (setDigitCombineMode True))
  , ("cU", MorphemeDef arZero        setNumericBaseToDefault)
  , ("do", MorphemeDef arZero        (setDigitCombineMode False))
  , ("fi", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoDiv)) -- Note: "f" is handled either as a zero or division depending on context in processValue
  , ("fO", MorphemeDef arSetVar      (setInternalIdentifier "Poly Coeff HO" polyCoeffHOVarName)) -- coeff: mult by default
  , ("g",  MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoSub))
  , ("ga", MorphemeDef (arExact 1)   evalSigma)
  , ("gi", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoSub))
  , ("hE", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoLog))
  , ("hU", MorphemeDef arSpecAppHO   (evalSpecificApplyHO hoRoot))
  , ("hO", MorphemeDef arZero        concludeSubexpression)
  , ("hY", MorphemeDef arZero        concludeSeparatorSubexpression)
  , ("gY", MorphemeDef arZero        concludeAngleSeparatorSubexpression)
  , ("vY", MorphemeDef arZero        concludeAlternatingSubexpression)
  , ("je", MorphemeDef arFixedRange  (addFixedLengthRangeValue False True))
  , ("jE", MorphemeDef arFixedRange  (addFixedLengthRangeValue False False))
  , ("jo", MorphemeDef arRange       (addRangeValue False))
  , ("jO", MorphemeDef arRange       (addRangeValue False)) -- pre-calc morpheme
  , ("by", MorphemeDef (arAtLeast 3) evalBEAFArray)
  , ("jy", MorphemeDef (arAtLeast 0) evalGrahamArray)
  , ("mo", MorphemeDef (arExact 2)   evalMoreRepetition)
  , ("mO", MorphemeDef (arExact 2)   evalMoreRepetition)
   
  , ("k",  MorphemeDef (arNoPull 1)  (evalComma True)) -- ZZZ: consider concatenate logic
  , ("ko", MorphemeDef (arNoPull 1)  (evalComma False))
  , ("lO", MorphemeDef arZero        concludeSubexpression) -- pre-calc morpheme
  , ("po", MorphemeDef arZero        evalPolynomial)
  , ("r",  MorphemeDef arZero        (loadNonSimpleValue 1))
  , ("ra", MorphemeDef arZero        (loadNonSimpleValue 1))  
  , ("re", MorphemeDef arZero        (loadNonSimpleValue 3))
  , ("ro", MorphemeDef (arExact 1)   loadNthNonSimpleValue)
  , ("ru", MorphemeDef arZero        (loadNonSimpleValue 2))
  , ("sO", MorphemeDef arSetVar      (setInternalIdentifier "Poly Slot HO" polySlotHOVarName)) -- slot: exp by default
  , ("te", MorphemeDef arFixedRange  (addFixedLengthRangeValue True True))
  , ("tE", MorphemeDef arFixedRange  (addFixedLengthRangeValue True False))
  , ("to", MorphemeDef arRange       (addRangeValue True))
  , ("tO", MorphemeDef arRange       (addRangeValue True)) -- pre-calc morpheme
  , ("zO", MorphemeDef arSetVar     (setInternalIdentifier "Poly Terms HO" polyTermsHOVarName)) -- term: add by default
  ]
  ++ buildLegionFixedMorphemes "ly" True
  ++ buildLegionFixedMorphemes "dy" False
  ++ buildLegionParametricCountMorphemes "ny" True
  ++ buildLegionParametricCountMorphemes "ry" False
  ++ buildXyMorphemes
  ++ buildByrdSeparatorMorphemes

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
  when (null tokens) (tLE "In evalTokens, no expression / tokens were found.")
  let hd = head tokens
      fC = head hd
      isCap = isUpper fC && isAlpha fC
      lowerHd = (toLower fC) : tail hd
  when (not (isValidInitialToken hd || (isCap && isMorphemeValidToBeginSubExpr lowerHd)))
    (tLE $ "In evalTokens, the first token '" ++ hd ++ "' was not valid. Here is the valid set for initial tokens (mostly digits and powers):\n\t" 
                ++ (intercalate ", " $ S.toList validInitialPhonemeSet) ++ "\n")

  let isXTok tok = take 2 (map toLower tok) == "xy"
      isLegionTok tok = let t = map toLower tok in take 2 t == "ly" || take 2 t == "ny"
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
      adjTokens = adjustTokensForAlternation tokens
      hasX = any isXTok adjTokens
      hasLegn = any isLegionTok adjTokens
  when (hasX && not hasLegn) $
    tLE "Any expression containing a legion variable 'X' ('xy*') morpheme must have a legion operator morpheme: ly* or ny*."

  debugState "Eval Tokens Before"
  mapM_ evalMorpheme tokens 
  debugState "Eval Tokens After"
  rV <- finalizeAllFrames
  finalSimplifyAndVerify rV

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
evalBEAFArray rawArgs = do
  let isDimSep (VLegn False _ _) = True
      isDimSep (VSep _)          = True
      isDimSep (VHyperSep _ _)   = True
      isDimSep (VAngleSep _)     = True
      isDimSep _                 = False
      isLegnSep (VLegn False _ _) = True
      isLegnSep _                 = False
      isBirdSep (VHyperSep _ _)   = True
      isBirdSep (VAngleSep _)     = True
      isBirdSep (VSep lvls)       = not (any isDimSep lvls)
      isBirdSep _                 = False
      isLegnVal (VLegn {})        = True
      isLegnVal (VSep {})         = True
      isLegnVal (VHyperSep {})    = True
      isLegnVal (VAngleSep {})    = True
      isLegnVal _                 = False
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
      let sepIndices = [idx | (idx, v) <- zip [0..] args, isLegnVal v]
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

evalSigma :: [Value] -> Eval ()
evalSigma [arg] = do
  argSimplified <- simplifyEval arg
  res <- sigmaEval argSimplified
  resSimplified <- simplifyEval res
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

buildLegionParametricCountMorphemes :: String -> Bool -> [(String, MorphemeDef)]
buildLegionParametricCountMorphemes q isOp =
  let arParamCnt  = arApplyHO                           -- Arity 3 Nothing (ExactPull 1): arity of three or more
      arParamBoth = Arity 4 Nothing (ExactPull 2)       -- Arity 4 Nothing (ExactPull 2): arity of four or more
  in
  -- 1) (c)ny / (c)ry: level 1, count c (arity >= 3)
  [ (q, MorphemeDef arParamCnt (evalLegnParamCnt isOp (VInt 1)))
  -- 2) (c)nye / (c)rye: suboptimal vs ny/ry
  , (q ++ "e", MorphemeDef arParamCnt (\_ -> tLE ("Suboptimal: use '" ++ q ++ "' instead of '" ++ q ++ "e'.")))
  -- 3) (c)ny<v> / (c)ry<v>: level 2-10, count c (arity >= 3)
  ] ++ [ (q ++ [v], MorphemeDef arParamCnt (evalLegnParamCnt isOp (VInt lvl))) | (v, lvl) <- filter (\(_, l) -> l >= 2) legionLevelVowels ]
  -- 4) (n)(c)nyY / (n)(c)ryY: level n, count c (arity >= 4)
  ++ [ (q ++ "Y", MorphemeDef arParamBoth (evalLegnParamBoth isOp)) ]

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

evalLegnParamCnt :: Bool -> Value -> [Value] -> Eval ()
evalLegnParamCnt isOp lvl [cnt] = do
  cntSimp <- simplifyEval cnt
  validateLegnParam "count" cntSimp
  when (isInteger cntSimp && getIntegerValue cntSimp <= 10) $
    let optMorph = if isOp then "ly" else "dy"
    in throwLutuError $ "Sub-optimal: Instead use the " ++ optMorph ++ " morphemes be used with the appropriate vowel suffix instead."
  applyLegionOp isOp lvl cntSimp
evalLegnParamCnt _ _ _ = throwLutuError "evalLegnParamCnt requires exactly 1 parameter."

evalLegnParamBoth :: Bool -> [Value] -> Eval ()
evalLegnParamBoth isOp [lvl, cnt] = do
  lvlSimp <- simplifyEval lvl
  cntSimp <- simplifyEval cnt
  validateLegnParam "level" lvlSimp
  validateLegnParam "count" cntSimp
  when (isInteger cntSimp && getIntegerValue cntSimp <= 10) $
    let optMorph = if isOp then "ly" else "dy"
    in throwLutuError $ "Sub-optimal: Instead use the " ++ optMorph ++ " morphemes be used with the appropriate vowel suffix instead."
  applyLegionOp isOp lvlSimp cntSimp
evalLegnParamBoth _ _ = throwLutuError "evalLegnParamBoth requires exactly 2 parameters."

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
  -- 7) Chris Bird Hyperseparators:
  -- 7a) Backslash (\, \\, ...) using gY base: gYe = \, gYu = \\, gYa = \\\, ...
  ++ [ ("gY" ++ [v], MorphemeDef arZero (evalHyperSeparator '\\' cnt))
     | (v, cnt) <- legionLevelVowels
     ]
  -- 7b) Forward slash (/, //, ...) using hY base: hYe = /, hYu = //, hYa = ///, ...
  ++ [ ("hY" ++ [v], MorphemeDef arZero (evalHyperSeparator '/' cnt))
     | (v, cnt) <- legionLevelVowels
     ]
  -- 7c) Alternating consonant vY* for hyperseparators (after 'g' or 'h'):
  ++ [ ("vY" ++ [v], MorphemeDef arZero (evalAlternatingHyperSeparator cnt))
     | (v, cnt) <- legionLevelVowels
     ]
  -- 7d) Parametric hyperseparators for arbitrary count > 10:
  -- Base CVV forms: gYy (\), hYy (/), and alternating vYy
  ++ [ ("gYy", MorphemeDef arZero (evalByrdParamHyperSeparator '\\'))
     , ("hYy", MorphemeDef arZero (evalByrdParamHyperSeparator '/'))
     , ("vYy", MorphemeDef arZero evalAlternatingParamHyperSeparator)
     , ("gYY", MorphemeDef arZero (\_ -> tLE "Suboptimal: consecutive vowels are disallowed; use 'gYy' instead of 'gYY'."))
     , ("hYY", MorphemeDef arZero (\_ -> tLE "Suboptimal: consecutive vowels are disallowed; use 'hYy' instead of 'hYY'."))
     , ("vYY", MorphemeDef arZero (\_ -> tLE "Suboptimal: consecutive vowels are disallowed; use 'vYy' instead of 'vYY'."))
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

evalXyParam3 :: [Value] -> Eval ()
evalXyParam3 [h, e, c] = do
  hSimp <- simplifyEval h
  eSimp <- simplifyEval e
  cSimp <- simplifyEval c
  validateXyParam "ho-level" hSimp
  validateXyParam "hyper-exponent" eSimp
  validateXyParam "coefficient" cSimp
  pushVal $ makeXTerm hSimp eSimp cSimp
  where
    pushVal val = modifyEnv $ \fr -> fr { workingSeq = workingSeq fr ++ [val], workingSeqCount = workingSeqCount fr + 1 }
evalXyParam3 _ = throwLutuError "evalXyParam3 requires exactly 3 parameters."

validateXyParam :: String -> Value -> Eval ()
validateXyParam name val = do
  pos <- isPositiveValue val
  if pos
    then pure ()
    else throwLutuError $ "The " ++ name ++ " parameter for xy morphemes must be > 0."

evalPolynomial :: [Value] -> Eval ()
evalPolynomial _ = do
  st <- getEnv id
  let terms = workingSeq st
  when (length terms < 2) $
    throwLutuError "A polynomial expression ('po') requires at least 2 terms."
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
      polyVal = case nonZeroTerms of
                  []  -> VInt 0
                  [t] -> t
                  ts  -> VHO ts pt

  modifyEnv $ \fr -> fr { workingSeq      = [polyVal]
                        , workingSeqCount = 1
                        , nonSimpleValues = nonSimpleValues fr ++ [polyVal]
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
                else if elem (take 2 m) ["ly", "dy", "ny", "ry", "by", "jy", "hy"] || m == "hY" || m == "vY" then "legion"
                else if elem m ["ga", "gO", "to", "te", "ha", "ra", "re", "ro", "ru", "rO", "ce", "ci", "fO", "sO", "zO"] then "var"
                else "op"
          desc = case m of
            "xy" -> "Formal Variable X (Shift-Click to open X Studio)"
            "x"  -> "Truncated Formal Variable X"
            "po" -> "Base-X Polynomial Builder (number of arguments: ≥ 2 digits)"
            "ly" -> "Legion Operator & (number of arguments: 2, level 1)"
            "dy" -> "Dimensional Separator (number of arguments: 2)"
            "ny" -> "Legion Count Operator (number of arguments: ≥ 3)"
            "ry" -> "Dimensional Count Operator (number of arguments: ≥ 3)"
            "by" -> "BEAF Array Function (number of arguments: variable)"
            "jy" -> "Graham Array Function (number of arguments: 4)"
            "ga" -> "Sigma / Summation (number of arguments: 1)"
            "gO" -> "Retrieve Last Variable Set"
            "to" -> "Range Open (number of arguments: 1 to 3)"
            "te" -> "Fixed Range Close (number of arguments: 3)"
            "ha" -> "Bowers / BAN Dimensional Separator (1) (number of arguments: 0)"
            "hu" -> "Bowers / BAN Dimensional Separator (2) (number of arguments: 0)"
            "he" -> "Bowers / BAN Dimensional Separator (3) (number of arguments: 0)"
            "hi" -> "Bowers / BAN Dimensional Separator (4) (number of arguments: 0)"
            "ho" -> "Bowers / BAN Dimensional Separator (n) (number of arguments: 1)"
            "hy" -> "Bowers / BAN Array Marker / Parens (number of arguments: 0)"
            "hY" -> "Conclude Subexpression as Bird Separator (number of arguments: 0)"
            "vY" -> "Conclude Subexpression as Bird Separator (alternating v) (number of arguments: 0)"
            "ra" -> "Reference 1st Earlier Figure (number of arguments: 0)"
            "re" -> "Reference 3rd Earlier Figure (number of arguments: 0)"
            "ro" -> "Reference Nth Figure (number of arguments: 1)"
            "ru" -> "Reference 2nd Earlier Figure (number of arguments: 0)"
            "rO" -> "Reference Previous Result"
            "be" -> "Base Reversal (number of arguments: 2)"
            "bo" -> "Open Subexpression (number of arguments: 0)"
            "c"  -> "Hyperoperation Combiner (number of arguments: 2)"
            "ca" -> "Apply Hyperoperation (number of arguments: 2)"
            "cA" -> "Apply Hyperoperation (number of arguments: 2)"
            "ce" -> "Set Numeric Base (number of arguments: 1)"
            "ci" -> "Set Default Hyperoperation Level (number of arguments: 1)"
            "co" -> "Digit Combine Mode ON (number of arguments: 0)"
            "do" -> "Digit Combine Mode OFF (number of arguments: 0)"
            "cU" -> "Reset Numeric Base to Default (number of arguments: 0)"
            "fi" -> "Specific HO: Division (number of arguments: 2)"
            "fO" -> "Set Poly Coeff HO (number of arguments: 1)"
            "g"  -> "Specific HO: Subtraction (number of arguments: 2)"
            "gi" -> "Specific HO: Subtraction (number of arguments: 2)"
            "hE" -> "Specific HO: Logarithm (number of arguments: 2)"
            "hU" -> "Specific HO: Root (number of arguments: 2)"
            "hO" -> "Conclude Subexpression (number of arguments: 0)"
            "je" -> "Fixed Range (number of arguments: 3)"
            "jE" -> "Fixed Range (number of arguments: 3)"
            "jo" -> "Geometric Range (number of arguments: 1 to 3)"
            "jO" -> "Range (number of arguments: 1 to 3)"
            "k"  -> "Comma Delimiter (number of arguments: 1)"
            "ko" -> "Comma Delimiter (number of arguments: 1)"
            "lO" -> "Conclude Subexpression (number of arguments: 0)"
            "mo" -> "More / Repetition List (number of arguments: 2)"
            "mO" -> "More / Repetition List (pre-calc) (number of arguments: 2)"
            "no" -> "Evaluate Pending Expression (number of arguments: 0)"
            "nO" -> "Evaluate Multi Frame (number of arguments: 0)"
            "sO" -> "Set Poly Slot HO (number of arguments: 1)"
            "tE" -> "Fixed Range Close (number of arguments: 3)"
            "tO" -> "Range Open (number of arguments: 1 to 3)"
            "zO" -> "Set Poly Terms HO (number of arguments: 1)"
            _    -> "Structural Morpheme: " ++ m
          arity = case m of
            "jy" -> 4; "je" -> 3; "jE" -> 3; "te" -> 3; "tE" -> 3
            "ny" -> 3; "ry" -> 3
            _ | take 2 m == "ny" || take 2 m == "ry" -> 3
            "be" -> 2; "c" -> 2; "ca" -> 2; "cA" -> 2; "fi" -> 2; "g" -> 2; "gi" -> 2; "hE" -> 2; "hU" -> 2
            "by" -> 2; "ly" -> 2; "dy" -> 2; "po" -> 2; "jo" -> 2; "jO" -> 2; "to" -> 2; "tO" -> 2; "mo" -> 2; "mO" -> 2
            _ | take 2 m == "ly" || take 2 m == "dy" || take 2 m == "hy" -> 2
            "ga" -> 1; "ce" -> 1; "ci" -> 1; "fO" -> 1; "k" -> 1; "ko" -> 1; "ro" -> 1; "sO" -> 1; "zO" -> 1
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



