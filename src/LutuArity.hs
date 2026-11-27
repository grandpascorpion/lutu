module LutuArity ( Arity(..), PeelType(..)
                 , arZero, arExact, arAtLeast, arNoPull, arBetween, arNewSubExp, arSetVar, arLoadVar, arApplyHO, arSetVarSave, arSpecAppHO
                 , peelOffArity )
where

import LutuDefines ( NumericCombineMode(..)
                   , RangeDef(..)
                   , Value(..)
                   , numericBaseVarName
                   , polyTermsHOVarName
                   , polySlotHOVarName
                   , polyCoeffHOVarName
                   )
import LutuSimplify ( buildNumberFromDigits )
import LutuState ( Eval                
                 , EvalFrame(..)
                 , debugState                                    
                 , getEnv, getEvalUBPowerOf10, getIdentifier, getCoreUsage
                 , liftResult
                 , modifyEnv
                 , throwLutuError
                 , unpackSeqRanges
                 )

import Data.List (intercalate)
import Control.Monad (when)

data PeelType = DoNotPull | MatchPull | ExactPull Int | NoPullRet Int | CappedPull deriving (Eq, Show) -- use this for ca / c -- ZZZ
data Arity = Arity { minA :: Int, maxA :: Maybe Int, peelOffType :: PeelType } deriving (Eq, Show)

peelOffArity :: Arity -> Eval [Value]
peelOffArity ar = do
  st0 <- getEnv id
  let rawWs = workingSeq st0
      hasUnpackable = any (\v -> case v of VChain {} -> True; VList {} -> True; VRng {} -> True; _ -> False) rawWs
  when hasUnpackable $ do
    pendings0 <- possiblePendingEntries (peelOffType ar)
    when (pendings0 + length rawWs < minA ar) $ do
      let pendingIsAddOrMult = case (coeffPowerDgtPairs st0, combineDigits st0) of
            ([], [1]) -> True
            ([], [2]) -> True
            _         -> False
          defStart = if pendingIsAddOrMult then VInt 1 else VInt 2
          unpackForArity =
            if ar == arApplyHO
              then concatMap (\v -> case v of
                     VRng rd | rngStart rd == Nothing, rngHyperOp rd == Nothing ->
                       unpackSeqRanges [VRng (rd { rngStart = Just defStart })]
                     _ -> unpackSeqRanges [v]) rawWs
              else unpackSeqRanges rawWs
      modifyEnv $ \fr -> fr { workingSeq = unpackForArity, workingSeqCount = length unpackForArity }
  st <- getEnv id -- read the state once
  --  Front load the numbers. Say you need 3 and the digits spelled lampavdamval (85442558).  Split it into: 8544, 25 and 58
  --  Say you need two and the digits spell balbalma -> 8989, 5. What about zeroes?  balvalfam: fam doesn't make sense. So, a split into two would be bal, valfam -> 98, 8805
  let seqVals = workingSeq st
      seqCt   = workingSeqCount st -- this can be less than workingSeqCount length when there are commas
      seqLen  = length seqVals
      minReq  = minA ar
      maxReq  = maxA ar
      aPC     = addlPosArgs st

  -- Compute the possible pending parameters
  possiblePendings <- possiblePendingEntries (peelOffType ar)
  let totalPossible = possiblePendings + seqLen
  when (totalPossible < minReq) $ 
    throwLutuError $ "Parsing violation in peelOffArity: Expected at least " 
                      ++ show minReq ++ " entries in the sequence but there were " ++ show totalPossible
                      ++ " = " ++ show possiblePendings ++ " + " ++ show seqLen ++ " = possPend + seqLen" -- arity sanity check
                      ++ if totalPossible + aPC >= minReq then ("\nThere may be hope though, potential split candidates count was " ++ show aPC) else ""

  let partitionCount = case () of 
                          _ | possiblePendings < 2   -> possiblePendings
                            | totalPossible > minReq -> case maxReq of
                                                          Nothing -> if (seqLen == 0)
                                                                     then minReq -- totalPossible -- lajnampatpac bug
                                                                     else max (minReq - seqLen) 1  -- Fixes: lajanampatpac bug.  This was possiblePendings
                                                          _       -> max (minReq - seqLen) 1
                            | otherwise              -> minReq - seqLen 
      usage          = getCoreUsage st

  pt <- getIdentifier polyTermsHOVarName usage
  ps <- getIdentifier polySlotHOVarName usage
  pc <- getIdentifier polyCoeffHOVarName usage
  nb <- getIdentifier numericBaseVarName usage
  upb <- getEvalUBPowerOf10
  newValues <- liftResult $
    if partitionCount < 2 
    then
      if partitionCount == 0 && null (coeffPowerDgtPairs st) && null (combineDigits st)
      then Right []
      else sequence [ buildNumberFromDigits upb (coeffPowerDgtPairs st) (combineDigits st) nb (pt, ps, pc) ]
    else
      do
        parts <- valuePartition (combineDigits st) partitionCount
        -- ZZZ: Fix this: debugState $ "Peel Off Arity 1A with parts: " ++ (intercalate (": ") $ map (show . liftIO) parts)
        traverse (\nd -> buildNumberFromDigits upb [] nd nb (pt, ps, pc)) parts

  debugState $ "Peel Off Arity, Pt1: partCt = " ++ show partitionCount ++ ", possPend = " ++ show possiblePendings ++ ", totalPoss = " ++ show totalPossible
           ++ ", seqLen: " ++ show seqLen ++ ", nvLen = " ++ show (length newValues) ++ ", newVals = [" ++ (intercalate ", " (map show newValues)) ++ "] "

  let updatedSeq     = seqVals ++ newValues
      adjSeqCount    = seqCt + length newValues

  -- commit updated sequence to state and clear the pending values
  modifyEnv $ \fr -> fr { workingSeq         = updatedSeq
                        , workingSeqCount    = adjSeqCount
                        , nonSimpleValues    = nonSimpleValues fr ++ newValues
                        , combineDigits      = []
                        , coeffPowerDgtPairs = []
                        }
  debugState $ "Peel Off Arity, Pt2 with updatedSeq: [" ++ (intercalate ", " (map show updatedSeq)) ++ "] "

  case peelOffType ar of
    MatchPull   -> do
                     let takeN = case maxA ar of
                                   Just mx -> mx
                                   Nothing ->
                                     if seqCt < seqLen && adjSeqCount >= minReq
                                       then adjSeqCount
                                       else length updatedSeq
                         n     = min takeN (length updatedSeq)
                     pull n updatedSeq

    CappedPull  -> do
                     let takeN = case maxA ar of
                                   Just mx -> mx
                                   Nothing -> length updatedSeq
                         n     = min takeN adjSeqCount
                     pull n updatedSeq

    ExactPull n -> do           -- ZZZ add in check that there are that many entries or that the pull <= n.  Put it in the constructor
                     pull n updatedSeq 

    NoPullRet n -> do
                     pure $ take n $ reverse updatedSeq 

    DoNotPull   -> pure []
  where pull n uS = do
                      let (rest, args) = splitAt (length uS - n) uS
                          (lR, lA)     = (length rest, length args)
                      modifyEnv $ \fr -> fr { workingSeq = rest, workingSeqCount = lR }
                      debugState $ "Peel Off Arity of n = " ++ show n ++ " with args length = " ++ show lA ++ " and rest length = " ++ show lR
                      pure args

chunk :: [Integer] -> [[Integer]]  -- split into pairs and then combine if there are any leading zeroes
chunk digits = reverse $ cm [[]] $ ch digits
               where ch []            = []
                     ch [x]           = [[x]]
                     ch (x:y:rest)    = [x,y] : ch rest

                     cm [[]]   (d:ds) = cm [d] ds
                     cm []     (d:ds) = cm [d] ds
                     cm (r:rs) (d:ds) = if head d == 0
                                          then cm ((r ++ d):rs) ds  -- combine if there's a leading zero
                                          else cm (d:r:rs) ds
                     cm ans    []     = ans

possiblePendingEntries :: PeelType -> Eval Int
possiblePendingEntries pType = do
  st <- getEnv id
  let cd      = combineDigits st
      ncm     = numericCombineMode st
      seqVals = workingSeq st
      seqLen  = length seqVals
      seqCt   = workingSeqCount st
      ct      = case coeffPowerDgtPairs st of
                  (_:_) -> 1
                  []    -> if null cd then 0 else length $ chunk cd

      isVList (VList _) = True
      isVList _         = False

  case () of
    _ | ncm == TruncDigitExpd    -> pure 1
      | seqCt > seqLen           -> error "Local error: sequence ct > length of seqVals in state"
      | seqCt == seqLen          -> pure ct
      | seqCt == 0 && all isVList seqVals -> pure (min 1 ct)
      | seqCt == 0 && pType == DoNotPull && null cd -> pure 0
      | (seqLen + length cd) < 2 -> throwLutuError $ "In possiblePendingEntries, an unnecessary comma morpheme (-k or -ko) was used. For brevity's sake, it should have been omitted"
      -- above this should factor in whether there are additional tokens or not
      | otherwise               -> pure $ min 1 ct -- a comma operator was used so we have at most 1 pending entry

valuePartition :: [Integer] -> Int -> Either String [[Integer]]
valuePartition xs n | n == 1           = Right [xs]
                    | n <= length chs  = Right $ sp' n [[]] chs
                    | otherwise = Left $ "Logic error: The number n = " ++ show n ++ " pieces requested of " ++ show xs ++ " was greater than the max possible: " ++ (intercalate (", ") (map show chs))
  where
    chs        = chunk xs
    sp' n' r c = if n' == 1
                 then
                   if null r then [concat c] else r ++ [concat c]
                 else
                   sp' (n' - 1) r' (tail c)
                 where
                  r' = if (null $ head r) then [head c] else (r ++ [head c])

arZero :: Arity
arZero = Arity 0 (Just 0) DoNotPull

arExact :: Int -> Arity
arExact n = Arity n (Just n) MatchPull

arAtLeast :: Int -> Arity
arAtLeast n = Arity n Nothing MatchPull

arNoPull :: Int -> Arity
arNoPull n = Arity n (Just n) DoNotPull

arNoPullRet :: Int -> Arity
arNoPullRet n = Arity n (Just n) (NoPullRet n)

arBetween :: Int -> Int -> Arity
arBetween lo hi = Arity lo (Just hi) CappedPull

arNewSubExp, arSetVar, arSetVarSave, arLoadVar, arApplyHO, arSpecAppHO :: Arity

arNewSubExp  = arZero
arSetVar     = arExact 1
arSetVarSave = arNoPullRet 1
arLoadVar    = arZero
arApplyHO    = Arity 3 Nothing (ExactPull 1) -- at least 3 but pull only one
arSpecAppHO  = Arity 2 Nothing (ExactPull 0)

