{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE LambdaCase #-}

module LutuSimplify (simplify, simplifyEval, buildNumberFromDigits, greatestPowerLE, compareValues, isPositiveValue, computeSigma, sigmaEval, ubs, addHOLevel, valueMod, valueLowerBoundCap) where

import LutuRevEng ( {- ZZZ Can't use any of these? shouldEvalExp, maxSafeExponent, getPerfectPowers, -} canonicalFactorization)
import LutuStateCore ( Eval, getEvalUBPowerOf10, liftResult, getCachedCompare, saveCachedCompare, isCompareInStack, pushCompareStack, popCompareStack )

import LutuDefines ( ArrayNotationType(..), CoeffPowerPair, GeometricShape(..), HOTrio, RawPowerTerm, Result, Value(..)
                   , RangeKind(..), RangeDef(..), rangeTerminalEnd, rangeToValues
                   , getIntegerValue, hoMod, hoLog, hoRoot, hoDiv, hoSub, hoAdd, hoMult, hoExp, hoTet, hoPent, i0, i1, i2, i3, i4, isExpOrHigher, showHO, defaultNumericBase
                   , isHyperExpr, isXExpr, isEllipsis, getHyperOp, getHyperList, isRealHyperOp, isInteger, isZero, {- ZZZ m nEvalPower, -} maxDigitBuildingPower) --, showDebugList)

import Control.Monad (foldM, when)
import Data.Foldable (foldlM)
import Data.List (partition, foldl', sortBy)
import Data.Maybe (isJust)
import Data.Ord (comparing)
import qualified Data.Map.Strict as M
-- import Debug.Trace -- ZZZ

-------------------------------------------------------------------------------
-- Simplification entry point
--------------------------------------------------------------------------------
simplify :: Int -> Value -> Result Value
simplify = canonicalize

simplifyEval :: Value -> Eval Value
simplifyEval val = do
  ub <- getEvalUBPowerOf10
  liftResult (simplify ub val)

normalizeHO :: Value -> Value
normalizeHO (VHO xs h) = VHO fxs h
                         where fxs = flattenByHO h xs 
normalizeHO v          = v  

flattenByHO :: Value -> [Value] -> [Value]
flattenByHO ho xs
  | ho == hoAdd || ho == hoMult = concatMap goAll xs
  | otherwise                   = goRight xs
  where
    goAll (VHO ys h) | h == ho = flattenByHO ho ys
    goAll v                    = [v]
    goRight []                 = []
    goRight [VHO ys h] | h == ho = flattenByHO ho ys
    goRight [v]                = [v]
    goRight (v:vs)             = v : goRight vs

allEqual :: Eq a => [a] -> Bool
allEqual [] = True
allEqual (x:xs) = all (== x) xs

--------------------------------------------------------------------------------
-- Example and utilities
--------------------------------------------------------------------------------
buildNumberFromDigits :: Int -> [RawPowerTerm] -> [Integer] -> Value -> HOTrio -> Result Value
buildNumberFromDigits upb rawPowerTerms digits nB ph =
  if length digits == 1 && null rawPowerTerms
  then Right (VInt $ head digits)
  else 
    do
      when (not $ isValidPoly rawPowerTerms digits slotHO) (Left "Invalid polynomial passed to buildNumberFromDigits. The powers must be descending + coefficients can't overlap")
      when (not (null digits) && head digits == 0 && length digits > 1)         (Left "Leading zeros are not allowed in digit construction")
  
      let digitCPPs = makeCPPsFromDigits digits -- For example:  "mantan" -> [(5, 3), (6,2), (3,1), (6,0)]
          upb'      = if null (powerTerms upb rawPowerTerms nB ph) || nB == defaultNumericBase -- open this up? ZZZ
                      then min maxDigitBuildingPower upb
                      else upb
      collapse ((powerTerms upb' rawPowerTerms nB ph) ++ digitCPPs) upb' nB ph 
  where (_, slotHO, _) = ph

makeCPPsFromDigits :: [Integer] -> [CoeffPowerPair]
makeCPPsFromDigits coeffs =          
  case dropWhile (== 0) coeffs of    
    [] -> [(VInt 0, VInt 0)]       
    cs -> zipWith (\c e -> (VInt c, VInt e)) cs powers
          where powers = [deg, deg-1 .. 0]
                deg    = fromIntegral (length cs - 1)

powerTerms :: Int -> [RawPowerTerm] -> Value -> HOTrio -> [CoeffPowerPair]
powerTerms upb rpt nB ph = map powerTerm rpt
                           where powerTerm (coeffs, pwrs) = (collapse' coeffs, collapse' pwrs) -- collapseOld both the coefficient and the power
                                 collapse' vs             = case collapse (makeCPPsFromDigits vs) upb nB ph of
                                                               Right r -> r
                                                               Left _  -> error $ "\nNot a Logic Error but not yet supported: Inner collapseOld failed for " ++ show vs

collapse :: [CoeffPowerPair] -> Int -> Value -> HOTrio -> Result Value
collapse cpps upb nB ph = case collapsed of
                            Right v -> normalizeHO <$> simplify upb v
                            v       -> v
                          where collapsed                  = flatten $ collapseImpl upb cpps nB ph

collapseImpl :: Int -> [CoeffPowerPair] -> Value -> HOTrio -> Value
collapseImpl upb cpps nB ph =
  case () of
    _ | termsHO == slotHO, slotHO == coeffHO -> VHO (concat $ map makeHyperList $ map (\x -> getHyperList x) $ getHyperList $  unoptimized) termsHO 
      | coeffHO == slotHO                    -> VHO (map makeHyperOp $ map (\x -> getHyperList x) $ getHyperList $  unoptimized) termsHO
      | termsHO == coeffHO                   -> let {
                                                  he            = VHO (concat $ map makeBaseExpPair $ map getHyperList $ getHyperList unoptimized) termsHO;
                                                  expHE'        = simplify upb (VHO exps hoAdd);  -- This is the monadic action
                                                  (bs, nobs)    = partition fst $ map tag $ getHyperList he; 
                                                  (exps, mpcds) = (map snd bs, map snd nobs);
                                                  tag v         = case v of
                                                                    VHO (x:e:_) _ | x == nB -> (True, e)
                                                                    _                       -> (False, v)
                                                } in
                                                    if termsHO == hoMult && slotHO == hoExp                                                    
                                                    then
                                                      case expHE' of
                                                        Right expValue -> case simplify upb (VHO [nB, expValue] hoExp) of 
                                                                            Right expHO -> VHO (expHO : mpcds) termsHO
                                                                            _           -> he
                                                        _              -> he 
                                                    else he 
      | otherwise                            -> unoptimized

  where unoptimized                = VHO (map makeHO $ filter (\(b,_) -> not (isZero b)) cpps) termsHO
        makeHO (x, y)
          | slotHO == hoExp, y == VInt 0 = x
          | slotHO == hoExp, coeffHO == hoMult, x == VInt 1 = VHO [nB, y] slotHO
          | otherwise = VHO [x, VHO [nB, y] slotHO] coeffHO
        (termsHO, slotHO, coeffHO) = ph
        makeHyperList xs           = if length xs == 2
                                     then ((head xs):getHyperList (last xs))
                                     else error $ "Logic error: collapseImpl: Expected list of length 2 but was passed: " ++ show xs      
        makeBaseExpPair xs         = if length xs == 2
                                     then xs
                                     else error $ "Logic error: collapseImpl: Expected list of length 2 but was passed: " ++ show xs
        makeHyperOp xs             = if length xs == 2
                                     then VHO ((head xs):getHyperList (last xs)) coeffHO
                                     else error $ "Logic error: collapseImpl: Expected list of length 2 but was passed: " ++ show xs     

flatten :: Value -> Result Value
flatten x = case v of
              Right he@(VHO xs h) -> p xs []
                                     where p (q:qs) vs = case flatten q of
                                                           Right f      -> p qs (f:vs)
                                                           err@(Left _) -> err
                                           p []     vs = if he == v'
                                                         then v
                                                         else flatten' v'
                                                         where v' = VHO (reverse vs) h
              _                   -> v
            where v = flatten' x

flatten' :: Value -> Result Value
flatten' v = case v of
               VHO xs h -> case rxs of
                             (e:b:front) -> case (e, b) of
                                              (VInt 2, VInt 2)              -> if null front
                                                                               then Right i4
                                                                               else flatten $ VHO (reverse (i4:front)) h
                                              (VInt 0, VInt 0) | h == hoAdd -> if null front
                                                                               then Right i0
                                                                               else if length front == 1
                                                                                    then Right (head front)
                                                                                    else flatten' $ VHO (reverse front) h
                                                               | h == hoMult -> Right (VInt 0)
                                                               | otherwise   -> Left $ "0 " ++ showHO h ++ " 0 is undefined"
                                              (VInt 0, _)      | h == hoAdd  -> if null front
                                                                               then Right i0
                                                                               else flatten' $ VHO (reverse (b:front)) h
                                                               | h == hoMult -> Right (VInt 0)
                                                               | otherwise   -> if null front
                                                                                then Right i1
                                                                                else if length front == 1
                                                                                     then Right (head front)
                                                                                     else flatten' $ VHO (reverse front) h                                                                               
                                              (_,     VInt 0) | h == hoAdd  -> if null front
                                                                                then flatten' e
                                                                                else flatten' $ VHO (reverse (e:front)) h
                                                               | h == hoMult -> Right i0
                                                               | otherwise   -> if null front
                                                                                then Right i0
                                                                                else if length front == 1
                                                                                     then Right i1
                                                                                     else if length front == 2
                                                                                          then flatten' (last front)
                                                                                     else flatten' $ VHO (reverse (i0:front)) h
                                              (VInt 1, _)      | h == hoAdd  -> flattenStrip v
                                                               | otherwise   -> flatten' $ VHO (reverse (b:front)) h
                                              (_,      VInt 1) | h == hoAdd  -> flattenStrip v
                                                               | h == hoMult -> flatten' $ VHO (reverse (e:front)) h
                                                               | otherwise   -> flatten' $ VHO (reverse front) h
                                              _                              -> Right $ VHO xs h
                             (a:_)       -> Right a
                             _           -> Right i1
                           where rxs = reverse xs
               _        -> Right v 
             where flattenStrip he@(VHO xs h) | h /= i1 = sI'
                                                          where 
                                                            sI                   = stripImpl xs []
                                                            sI'                  = if length sI == 1
                                                                                    then flatten (head sI) 
                                                                                    else if length sI < length xs
                                                                                         then flatten (VHO sI h)
                                                                                         else Right he 
                                                            stripImpl :: [Value] -> [Value] -> [Value]
                                                            stripImpl (m:ms) xsn = if v == i1
                                                                                   then reverse xsn
                                                                                   else stripImpl ms (m:xsn)
                                                            stripImpl _      xsn = reverse xsn 
                   flattenStrip expr                    = Right expr

---------------------------------------------------------------------------------------------------
-- Verify polynomial is well-formed, descending exponents and no coefficients overlap the exponents
---------------------------------------------------------------------------------------------------
isValidPoly :: [RawPowerTerm] -> [Integer] -> Value -> Bool
isValidPoly rpts dgts slotHO = if null rpts
                               then True
                               else ard (tail ces) (snd $ head ces) -- ZZZ: Fix intial case
                               where
                                 expFlag = slotHO == hoExp
                                 digitsToInt = foldl' (\acc digit -> acc * 10 + digit) 0
                                 dL = fromIntegral $ length dgts 
                                 ces :: [ ([Integer], Integer) ]
                                 ces = map (\(cs, xs) -> (cs, digitsToInt xs)) rpts
                                 ard :: [ ([Integer], Integer) ] -> Integer -> Bool
                                 ard r p = case r of
                                             ((cs, e):rs) -> if e > p || (expFlag && (fromIntegral $ length cs) + e > p)
                                                             then False -- ZZZ error $ "Show: " ++ show e ++ ", " ++ show p ++ ", " ++ show (length cs)
                                                             else if null rs
                                                                  then dL <= e
                                                                  else ard rs e
                                             _            -> dL <= p


greatestPowerLE :: Integer -> Integer -> Integer -> Integer -> Integer
greatestPowerLE b x y z = go 0 b
                          where limit  = y ^ z
                                go k p | p * x <= limit = go (k + 1) (p * x)
                                       | otherwise      = k

---------------------------------------------------------------------------------------------------
-- Canonical HyperOperation Factorization
---------------------------------------------------------------------------------------------------
cFact0, cFact1 :: [(Value, Value)]
cFact0 = [(i0, i1)]
cFact1 = []

-- | Canonical HyperOperation Factorization for Lutu Values.
--
-- Signature: canonicalHOFactorization :: Int -> Value -> Result [(Value, Value)]
--
canonicalHOFactorization :: Int -> Value -> Result [(Value, Value)]
canonicalHOFactorization ub val = case val of
  VInt n
    | n < 0     -> Left "Only non-negative integral values supported"
    | n == 0    -> Right cFact0
    | n == 1    -> Right cFact1
    | otherwise -> Right $ cleanAndSort [ (VInt p, VInt (fromIntegral e)) | (p, e) <- canonicalFactorization n ]

  VArNo xs arrType -> case () of
    _ | hasConsecutiveZeros xs -> Left "Two consecutive zeros in an array notation expression are undefined."
      | null xs -> Right cFact1
      | length xs >= 2, xs !! 1 == i1 ->
          canonicalHOFactorization ub (head xs)
      | not (null xs), last xs == i1 ->
          let xs' = reverse $ dropWhile (== i1) (reverse xs)
          in case xs' of
               []   -> Right cFact1
               [a]  -> canonicalHOFactorization ub a
               _    -> canonicalHOFactorization ub (VArNo xs' arrType)
      | length xs == 1 -> canonicalHOFactorization ub (head xs)
      | isZero (head xs) -> Right cFact0
      | isZero (last xs) -> Right cFact1
      | not (any isSeparatorVal xs), head xs == i1 ->
          Right cFact1
      | xs == [i2, i2] -> canonicalHOFactorization ub (VInt 4)
      | Just n <- evalSmallBirdArray ub xs ->
          canonicalHOFactorization ub (VInt n)
      | otherwise -> Right [(VArNo xs arrType, VInt 1)]

  VLegn isOp lvl cnt -> Right [(VLegn isOp lvl cnt, VInt 1)]

  VHO rawXs h ->
    let -- First simplify sub-terms at every level
        xsSimplified = map (collapseVHO ub) rawXs
        -- Flatten nested VHO sub-expressions sharing the same hyperoperation level h (for h >= hoAdd)
        xs = if h >= hoAdd then flattenByHO h xsSimplified else xsSimplified
        vSimplified = if length xs == 1 then head xs else VHO xs h
    in case () of
      -- Legion and Dimensional Separator rules
      _ | VLegn _ _ _ <- h -> case () of
            _ | hasConsecutiveZeros xs ->
                  Left "0 & 0 is undefined in legion expressions (two consecutive zeros are undefined)."
              | isZero (last xs) ->
                  Right cFact0
              | isZero (head xs) ->
                  let afterV = drop 2 xs
                  in case afterV of
                       []  -> Right cFact1
                       [q] -> canonicalHOFactorization ub q
                       qs  -> canonicalHOFactorization ub (VHO qs h)
              | head xs == i1 ->
                  case tail xs of
                    []  -> Right cFact1
                    [v] -> canonicalHOFactorization ub v
                    vs  -> canonicalHOFactorization ub (VHO vs h)
              | last xs == i1 ->
                  Right cFact1
              | otherwise ->
                  Right [(VHO xs h, VInt 1)]

        -- Level increment: VHO [b, VHO [b, e] (h+1)] h => VHO [b, e+1] (h+1) for h >= hoAdd
        | Just simplified <- checkHOLevelIncrement ub h xs ->
            canonicalHOFactorization ub simplified

        -- Collapsing vector of equal terms: VHO [x, x, x...] h (len >= 3) => VHO [x, len] (h+1)
        | isInteger h, length xs >= 3, allEqual xs, isRealHyperOp h ->
            let hNext = addHOLevel h 1
                lenV  = VInt (fromIntegral $ length xs)
            in canonicalHOFactorization ub (VHO [head xs, lenV] hNext)

        -- Expanding degree 2 at higher level: VHO [x, 2] (h+1) => VHO [x, x] h
        | isInteger h, length xs == 2, last xs == i2, getIntegerValue h > 1 ->
            let hPrev = addHOLevel h (-1)
                hx    = head xs
            in canonicalHOFactorization ub (VHO [hx, hx] hPrev)

        -- Power of a power: (a^b)^c => a^(b*c) when b*c collapses/simplifies
        | h == hoExp, length xs == 2, VHO [a, b] h' <- head xs, h' == hoExp ->
            case tail xs of
              [c] -> case multExp ub b c of
                       VHO _ hm | hm == hoMult -> Right [(VHO [a, b] hoExp, c)]
                       bTimesC                 -> canonicalHOFactorization ub (VHO [a, bTimesC] hoExp)
              _   -> factorExpExpr ub (head xs) (tail xs)

        -- Division by zero check
        | h == hoDiv, any isZero (tail xs) ->
            Left "Dividing by zero is not permitted"

        -- Division by 1 in denominator: a / 1 / 1 => a
        | h == hoDiv, any (== i1) (tail xs) ->
            let den' = filter (/= i1) (tail xs)
                xs'  = head xs : den'
            in if length xs' == 1
               then canonicalHOFactorization ub (head xs')
               else canonicalHOFactorization ub (VHO xs' hoDiv)

        -- Multiplication containing zero
        | h == hoMult, any isZero xs ->
            Right cFact0

        -- Addition filtering zeros
        | h == hoAdd, any isZero xs ->
            let nonZeroes = filter (not . isZero) xs
                xs' = if null nonZeroes then [i0] else nonZeroes
            in if length xs' == 1
               then canonicalHOFactorization ub (head xs')
               else canonicalHOFactorization ub (VHO xs' h)

        -- Subtraction filtering non-leading zeros: a - 0 - 0 => a
        | h == hoSub, length xs > 1, any (== i0) (tail xs) ->
            let sub' = filter (/= i0) (tail xs)
                xs'  = head xs : sub'
            in if length xs' == 1
               then canonicalHOFactorization ub (head xs')
               else canonicalHOFactorization ub (VHO xs' hoSub)

        -- Modulo by zero check
        | h == hoMod, any isZero (tail xs) ->
            Left "Modulo by zero is undefined"

        -- Negative modulus check
        | h == hoMod, any (\x -> isInteger x && getIntegerValue x < 0) (tail xs) ->
            Left "Negative modulus is not permitted"

        -- Modular reduction for hoMod
        | h == hoMod, length xs >= 2 ->
            let modStep a mV
                  | mV == i0 = Left "Modulo by zero is undefined"
                  | isInteger mV, let mI = getIntegerValue mV, mI > 0 =
                      case valueMod a mI of
                        Just r  -> Right (VInt r)
                        Nothing -> Right (VHO [a, mV] hoMod)
                  | isInteger mV = Left "Negative modulus is not permitted"
                  | otherwise = Right (VHO [a, mV] hoMod)
            in do
              res <- foldlM modStep (head xs) (tail xs)
              if res == VHO xs hoMod
                then Right [(vSimplified, VInt 1)]
                else canonicalHOFactorization ub res

        -- End match optimizations
        | h /= hoSub, h /= hoAdd, h /= hoMod, endMatch xs [i1] ->
            if length xs == 1
            then canonicalHOFactorization ub i1
            else canonicalHOFactorization ub $ VHO (reverse $ drop 1 $ reverse xs) h

        | h >= hoAdd, endMatch xs [i2, i2] ->
            if length xs == 2
            then canonicalHOFactorization ub (VInt 4)
            else canonicalHOFactorization ub $ VHO (init (init xs) ++ [i4]) h

        | h == hoTet, endMatch xs [i2, i4] ->
            if length xs == 2
            then Right [(i2, VInt 16)]
            else canonicalHOFactorization ub $ VHO (reverse ((VInt 65536):(drop 2 $ reverse xs))) h

        -- Consecutive zeros check for h >= hoExp
        | isExpOrHigher h, hasConsecutiveZeros xs ->
            Left ("0 " ++ showHO h ++ " 0 is undefined where h is a hyperOperation >= exponentiation")

        -- Rule for i1 in towers (h >= hoExp): [3, 5, 1, 8, 9] => [3, 5]
        | isExpOrHigher h, Just oneIdx <- findFirstValueIndex (== i1) xs ->
            if oneIdx == 0
            then Right cFact1
            else let truncated = take oneIdx xs
                 in if length truncated == 1
                    then canonicalHOFactorization ub (head truncated)
                    else canonicalHOFactorization ub (VHO truncated h)

        -- Rule 5: 0 ^ x = 0 (for h >= hoExp when 1st element is 0)
        | isExpOrHigher h, isZero (head xs) ->
            Right cFact0

        -- Rule 6: b ^ 0 = 1 (for h >= hoExp when 2nd element is 0)
        | isExpOrHigher h, length xs >= 2, isZero (xs !! 1) ->
            Right cFact1

        -- Rule 7: Zero occurring at 3rd position or later (0-indexed >= 2)
        | isExpOrHigher h, Just zeroIdx <- findFirstValueIndex isZero xs, zeroIdx >= 2 ->
            let truncated = take (zeroIdx - 1) xs
            in if length truncated == 1
               then canonicalHOFactorization ub (head truncated)
               else canonicalHOFactorization ub (VHO truncated h)

        -- Power tower simplification for h == hoExp
        | h == hoExp ->
            let towerSimplified = simplifyPowerTower ub xs
            in case towerSimplified of
                 VHO [b, e] hExp | hExp == hoExp ->
                   factorExpExpr ub b [e]
                 VHO (_:_) hExp | hExp == hoExp ->
                   Right [(towerSimplified, VInt 1)]
                 VInt n -> canonicalHOFactorization ub (VInt n)
                 v      -> Right [(v, VInt 1)]

        | h == hoMult -> do
            listOfFactors <- mapM (canonicalHOFactorization ub) xs
            combineFactorLists ub (concat listOfFactors)

        | h == hoDiv -> do
            numFactors <- canonicalHOFactorization ub (head xs)
            denFactorsList <- mapM (canonicalHOFactorization ub) (tail xs)
            let denFactors = concat denFactorsList
            case subtractFactorLists ub numFactors denFactors of
              Right factors -> Right factors
              Left _        -> Left "Non-multiple / fractional quotient found in division"

        | h == hoRoot -> case tail xs of
            [] -> Left "Root operation requires at least two operands"
            ts -> do
              let baseVal = head xs
                  denVal  = if length ts == 1 then head ts else VHO ts hoMult
              if isHyperExpr baseVal && getHyperOp baseVal >= VInt 5
              then Right [(VHO (baseVal : ts) hoRoot, VInt 1)]
              else do
                numFactors <- if isHyperExpr baseVal && getHyperOp baseVal == hoTet
                              then case getHyperList baseVal of
                                     [b, e] -> factorExpExpr ub b [collapseVHO ub (VHO [b, subExp ub e i1] hoTet)]
                                     _      -> canonicalHOFactorization ub baseVal
                              else canonicalHOFactorization ub baseVal
                denFactors <- canonicalHOFactorization ub denVal
                let divideFactorExp (p, e) = do
                      eFactors <- canonicalHOFactorization ub e
                      case subtractFactorLists ub eFactors denFactors of
                        Right newEFactors -> Right (p, reconstructValue ub newEFactors)
                        Left _            -> Left "Non-integral / irrational root result in Lutu"
                rootFactors <- mapM divideFactorExp numFactors
                Right (cleanAndSort rootFactors)

        | h == hoLog -> case tail xs of
            [] -> Left "Logarithm operation requires at least two operands"
            ts -> do
              res <- foldlM (evalSingleLog ub) (head xs) ts
              if res == VHO xs hoLog
              then Right [(VHO xs hoLog, VInt 1)]
              else canonicalHOFactorization ub res

        | h == hoAdd || h == hoSub -> do
            let (intTerms, nonIntTerms) = partition isInteger xs
            if h == hoAdd && not (null intTerms) && length intTerms >= 2
            then do
              let sumVal = sum (map getIntegerValue intTerms)
                  xs' = if sumVal == 0 && not (null nonIntTerms)
                        then nonIntTerms
                        else nonIntTerms ++ [VInt sumVal]
              if length xs' == 1
              then canonicalHOFactorization ub (head xs')
              else canonicalHOFactorization ub (VHO xs' h)
            else if all isInteger xs
            then do
              let nums = map getIntegerValue xs
                  resVal = if h == hoAdd
                           then sum nums
                           else foldl1 (-) nums
              if resVal < 0
              then Left "Non-positive result in addition/subtraction"
              else canonicalHOFactorization ub (VInt resVal)
            else if h == hoSub
                 then case xs of
                        (a:b:_) ->
                          if a < b
                          then Left "Negative subtraction result is not allowed in Lutu"
                          else if a == b
                          then Right cFact0
                          else if any isXExpr xs
                               then do
                                 validateDescendingXTerms xs
                                 Right [(vSimplified, VInt 1)]
                               else Right [(vSimplified, VInt 1)]
                        _ -> Right [(vSimplified, VInt 1)]
                      else if any isXExpr xs
                      then do
                        validateDescendingXTerms xs
                        Right [(vSimplified, VInt 1)]
                      else Right [(vSimplified, VInt 1)]

        | isExpOrHigher h ->
            case xs of
              [b, e] | h > hoExp ->
                case e of
                  VInt 1 -> canonicalHOFactorization ub b
                  VInt 2 -> canonicalHOFactorization ub (VHO [b, b] (addHOLevel h (-1)))
                  _      -> case (b, e, h) of
                              (VInt bVal, VInt eVal, VInt hVal)
                                | Just res <- evalSmallHyperOp ub bVal eVal hVal ->
                                    canonicalHOFactorization ub (VInt res)
                              _ -> Right [(vSimplified, VInt 1)]
              _ | isInteger h, h > hoExp, length xs >= 3, last xs == i2 ->
                let hPrev       = addHOLevel h (-1)
                    front       = init (init xs)
                    hx          = last (init xs)
                    demotedTail = collapseVHO ub (VHO [hx, hx] hPrev)
                in canonicalHOFactorization ub (VHO (front ++ [demotedTail]) h)
              _ | VInt hVal <- h, h > hoExp, length xs >= 3
                , VInt bVal <- last (init xs), VInt eVal <- last xs
                , Just res <- evalSmallHyperOp ub bVal eVal hVal ->
                let front = init (init xs)
                in canonicalHOFactorization ub (VHO (front ++ [VInt res]) h)
              _ -> Right [(vSimplified, VInt 1)]

        | otherwise ->
            Right [(vSimplified, VInt 1)]

  VRng rd ->
    let mb = rngStart rd
        e = rngEnd rd
        step = rngStep rd
        ml = rngTermCount rd
        apFlag = rngKind rd == ArithmeticRange
        mh = rngHyperOp rd
    in case (mb, mh) of
      -- 1) Repetition Range (from 'mo')
      (Just b, Just (h, _, _)) | (step == i0 || isZero step), Just n <- ml ->
        canonicalHOFactorization ub (VHO [b, n] (addHOLevel h 1))
      (Just b, Nothing) | (step == i0 || isZero step), Just n <- ml ->
        canonicalHOFactorization ub (VHO [b, n] hoTet)

      -- 2) Arithmetic Progression Sum under hoAdd
      (Just b, Just (h, _, _)) | h == hoAdd, apFlag ->
        case (b, e, step) of
          (VInt bVal, VInt eVal, VInt sVal)
            | sVal >= 1, bVal <= eVal ->
                let remVal = (eVal - bVal) `mod` sVal
                    e'Val = eVal - remVal
                    k = (e'Val - bVal) `div` sVal + 1
                    s = (k * (bVal + e'Val)) `div` 2
                    ubLim = 10 ^ (min 14 ub)
                in if s <= ubLim
                   then canonicalHOFactorization ub (VInt s)
                   else Right [(val, VInt 1)]
            | sVal >= 1, bVal > eVal ->
                let remVal = (bVal - eVal) `mod` sVal
                    e'Val = eVal + remVal
                    k = (bVal - e'Val) `div` sVal + 1
                    s = (k * (bVal + e'Val)) `div` 2
                    ubLim = 10 ^ (min 14 ub)
                in if s <= ubLim
                   then canonicalHOFactorization ub (VInt s)
                   else Right [(val, VInt 1)]
          -- Symbolic Arithmetic Sum (e.g. g63 to g64, or large bounds)
          _ ->
            let e' = rangeTerminalEnd rd
                count = VHO [VHO [VHO [e', b] hoSub, step] hoDiv, i1] hoAdd
                sumTerms = VHO [b, e'] hoAdd
                closedForm = VHO [VHO [count, sumTerms] hoMult, i2] hoDiv
            in Right [(closedForm, VInt 1)]

      -- 3) Factorial / Falling Factorial product under hoMult
      (Just b, Just (h, _, _)) | h == hoMult, apFlag, step == i1 ->
        case (b, e) of
          (VInt 1, VInt eVal)
            | eVal >= 1 && eVal <= 14 ->
                let p = product [1..eVal]
                    ubLim = 10 ^ (min 14 ub)
                in if p <= ubLim
                   then canonicalHOFactorization ub (VInt p)
                   else Right [(val, VInt 1)]
          (VInt bVal, VInt eVal)
            | bVal > 1, eVal >= bVal, eVal <= 14 ->
                let p = product [bVal..eVal]
                    ubLim = 10 ^ (min 14 ub)
                in if p <= ubLim
                   then canonicalHOFactorization ub (VInt p)
                   else Right [(val, VInt 1)]
          _ | b == i1 -> Right [(val, VInt 1)]
            | otherwise ->
                let eFact = VRng (RangeDef (Just i1) e i1 Nothing ArithmeticRange (Just (hoMult, [], True)))
                    bMinus1 = case b of
                      VInt bVal -> VInt (bVal - 1)
                      _         -> VHO [b, i1] hoSub
                    bFact = VRng (RangeDef (Just i1) bMinus1 i1 Nothing ArithmeticRange (Just (hoMult, [], True)))
                    quotExpr = VHO [eFact, bFact] hoDiv
                in Right [(quotExpr, VInt 1)]

      -- 4) Power Towers under hoExp
      (Just b, Just (h, _, _)) | h == hoExp ->
        if step == i0 || isZero step
        then case ml of
               Just n  -> canonicalHOFactorization ub (VHO [b, n] hoTet)
               Nothing -> Right [(val, VInt 1)]
        else Right [(val, VInt 1)]

      _ -> Right [(val, VInt 1)]

  VChain bs hs
    | [h] <- hs, h >= hoExp, not (any isEllipsis bs) ->
        let bsSimplified = map (collapseVHO ub) bs
        in case findFirstValueIndex (== i1) bsSimplified of
             Just 0 -> Right cFact1
             Just 1 -> canonicalHOFactorization ub (head bsSimplified)
             Just k ->
               let truncated = take k bsSimplified
               in if length truncated >= 7
                  then Right [(VChain truncated [h], VInt 1)]
                  else canonicalHOFactorization ub (VHO truncated h)
             Nothing ->
               if length bsSimplified >= 7
               then Right [(VChain bsSimplified [h], VInt 1)]
               else canonicalHOFactorization ub (VHO bsSimplified h)
    | otherwise ->
        let bsSimplified = map (\b -> if isEllipsis b then b else collapseVHO ub b) bs
        in Right [(VChain bsSimplified hs, VInt 1)]

  VWeakHO xs h ->
    let xsSimp = map (collapseVHO ub) xs
        hSimp  = collapseVHO ub h
    in case hSimp of
         VInt hv | hv <= 4 ->
           Left $ "Weak HO ('wO') is only defined for HO > 4, got HO = " ++ show hv ++ "."
         VInt hv | all isInteger xsSimp && not (null xsSimp) ->
           let lim = (10 :: Integer) ^ (fromIntegral (max 1 ub) :: Integer)
               ints = map getIntegerValue xsSimp
               foldWeak _ [a] = Just a
               foldWeak curLim (a:b:rest) = do
                 ab <- evalWeakHOBinary curLim hv a b
                 foldWeak curLim (ab : rest)
               foldWeak _ [] = Nothing
           in case foldWeak lim ints of
                Just res | res <= lim -> canonicalHOFactorization ub (VInt res)
                _ -> Right [(VWeakHO xsSimp hSimp, VInt 1)]
         _ -> Right [(VWeakHO xsSimp hSimp, VInt 1)]

  _ ->
    Right [(val, VInt 1)]

evalBoundedPowInt :: Integer -> Integer -> Integer -> Maybe Integer
evalBoundedPowInt _ _ 0 = Just 1
evalBoundedPowInt _ 1 _ = Just 1
evalBoundedPowInt lim a 1 = if abs a <= lim then Just a else Nothing
evalBoundedPowInt lim 0 b = if b > 0 && 0 <= lim then Just 0 else Nothing
evalBoundedPowInt lim a b
  | b < 0 = Nothing
  | abs a >= 2 && fromIntegral b * log (fromIntegral (abs a) :: Double) > log (fromIntegral lim :: Double) + 0.1 = Nothing
  | otherwise =
      let res = a ^ b
      in if abs res <= lim then Just res else Nothing

evalWeakHOBinary :: Integer -> Integer -> Integer -> Integer -> Maybe Integer
evalWeakHOBinary lim h a b
  | h == 3 = evalBoundedPowInt lim a b
  | h < 3  = Nothing
  | b < 0  = Nothing
  | b == 0 = if 1 <= lim then Just 1 else Nothing
  | b == 1 = if abs a <= lim then Just a else Nothing
  | a == 1 = if 1 <= lim then Just 1 else Nothing
  | a == 0 = if 1 <= lim then Just 1 else Nothing
  | h == 4 = do
      -- Weak tetration collapses to left-associative (((a^a)^a)...) = a^(a^(b-1))
      e <- evalBoundedPowInt lim a (b - 1)
      evalBoundedPowInt lim a e
  | otherwise = go (b - 1) a
  where
    go 0 acc = if abs acc <= lim then Just acc else Nothing
    go remCopies acc = do
      nextAcc <- evalWeakHOBinary lim (h - 1) acc a
      go (remCopies - 1) nextAcc

evalSmallBirdArray :: Int -> [Value] -> Maybe Integer
evalSmallBirdArray ub xs = case xs of
  [VInt a, VInt b]
    | a > 0, b >= 0 ->
        evalSafeExp ub a b

  [VInt a, VInt b, VInt c]
    | a > 0, b > 0, c > 0 ->
        evalHyperOpArray ub a b c

  [VInt a, VInt b, VSep [VInt 1], VInt 2]
    | a > 0, b > 0 ->
        evalHyperOpArray ub a b 2

  [VInt 2, VInt 2, VSep _, VInt 2] ->
      Just 4

  [VInt 2, VInt 2, VHyperSep _ _ _, VInt 2] ->
      Just 4

  [VInt 2, VInt 2, VAngleSep _, VInt 2] ->
      Just 4

  [VInt 2, VInt 2, VCircleSep _ _, VInt 2] ->
      Just 4

  [VInt 2, VInt 2, VGeometricSep _ _ _, VInt 2] ->
      Just 4

  [VInt 2, VInt 2, VBANOp _ _ _, VInt 2] ->
      Just 4

  (VInt a : VInt 1 : _) | a > 0 ->
      Just a

  _ -> Nothing

evalSafeExp :: Int -> Integer -> Integer -> Maybe Integer
evalSafeExp _ _ 0 = Just 1
evalSafeExp _ 1 _ = Just 1
evalSafeExp _ a 1 = Just a
evalSafeExp ub a b
  | b < 0     = Nothing
  | b > 100   = Nothing
  | fromIntegral b * log (fromIntegral a :: Double) > log (fromIntegral ubLim * 10 :: Double) = Nothing
  | otherwise =
      let res = a ^ b
      in if res <= ubLim then Just res else Nothing
  where ubLim = 10 ^ (min 14 (max 6 ub))

evalHyperOpArray :: Int -> Integer -> Integer -> Integer -> Maybe Integer
evalHyperOpArray ub a b 1 = evalSafeExp ub a b
evalHyperOpArray _ a 1 _  = Just a
evalHyperOpArray ub a b 2 =
  case b of
    2 -> evalSafeExp ub a a
    3 -> do
      tower2 <- evalSafeExp ub a a
      evalSafeExp ub a tower2
    4 | a == 2 ->
      let ubLim = (10 :: Integer) ^ (min 14 (max 6 ub))
      in if (65536 :: Integer) <= ubLim then Just 65536 else Nothing
    _ -> Nothing
evalHyperOpArray ub a b 3 =
  case b of
    2 -> evalHyperOpArray ub a a 2
    _ -> Nothing
evalHyperOpArray ub 2 2 _ =
  let ubLim = (10 :: Integer) ^ (min 14 (max 6 ub))
  in if (4 :: Integer) <= ubLim then Just 4 else Nothing
evalHyperOpArray _ _ _ _ = Nothing

evalSmallHyperOp :: Int -> Integer -> Integer -> Integer -> Maybe Integer
evalSmallHyperOp ub a b h
  | h < 3 || a < 0 || b < 0 = Nothing
  | h == 3    = if canEvalPower ub a b then Just (a ^ b) else Nothing
  | a == 0    = Just 0
  | a == 1    = Just 1
  | b == 0    = Just 1
  | b == 1    = Just a
  | b == 2    = evalSmallHyperOp ub a a (h - 1)
  | b <= 10   = do
      inner <- evalSmallHyperOp ub a (b - 1) h
      evalSmallHyperOp ub a inner (h - 1)
  | otherwise = Nothing

endMatch :: [Value] -> [Value] -> Bool
endMatch xs ts = if length xs < length ts
                 then False
                 else take (length ts) (reverse xs) == reverse ts

--------------------------------------------------------------------------------
-- Helpers for Canonical HO Factorization
--------------------------------------------------------------------------------
addHOLevel :: Value -> Int -> Value
addHOLevel (VInt n) k = VInt (n + fromIntegral k)
addHOLevel h k
  | k >= 0    = addExp 0 h (VInt (fromIntegral k))
  | otherwise = subExp 0 h (VInt (fromIntegral (-k)))

-- Match VHO [b, ..., b, VHO [b, e] (h+1)] h => VHO [b, e+k] (h+1)
checkHOLevelIncrement :: Int -> Value -> [Value] -> Maybe Value
checkHOLevelIncrement ub h xs
  | isInteger h, length xs >= 2 =
      let hNext = addHOLevel h 1
      in case reverse xs of
           (VHO [b', e] h' : rest)
             | h' == hNext && not (null rest) && all (== b') rest ->
                 let k = fromIntegral (length rest)
                     ePlusK = addExp ub e (VInt k)
                 in Just (VHO [b', ePlusK] hNext)
           _ -> Nothing
checkHOLevelIncrement _ _ _ = Nothing

hasConsecutiveZeros :: [Value] -> Bool
hasConsecutiveZeros (x:y:zs) = (isZero x && isZero y) || hasConsecutiveZeros (y:zs)
hasConsecutiveZeros _        = False

findFirstValueIndex :: (Value -> Bool) -> [Value] -> Maybe Int
findFirstValueIndex predicate xs = go xs 0
  where
    go [] _ = Nothing
    go (y:ys) i
      | predicate y = Just i
      | otherwise   = go ys (i + 1)

getPrimePower :: Integer -> Maybe (Integer, Integer)
getPrimePower n
  | n <= 1    = Nothing
  | otherwise =
      case canonicalFactorization n of
        [(p, e)] -> Just (p, fromIntegral e)
        _        -> Nothing

simplifyPowerTower :: Int -> [Value] -> Value
simplifyPowerTower _ [] = VInt 1
simplifyPowerTower _ [x] = x
simplifyPowerTower ub xs = foldr1 (combineExpStep ub) xs

combineExpStep :: Int -> Value -> Value -> Value
combineExpStep ub base expVal = case (base, expVal) of
  (_, VInt 0) -> VInt 1
  (VInt 0, _) -> VInt 0
  (VInt 1, _) -> VInt 1
  (b, VInt 1) -> b
  (VInt bVal, VInt eVal)
    | canEvalPower ub bVal eVal -> VInt (bVal ^ eVal)
    | Just (p, k) <- getPrimePower bVal, k > 1 ->
        let kTimesE = k * eVal
        in case getPrimePower kTimesE of
             Just (p2, k2) | not (canEvalPower ub p2 k2) ->
               normalizeHO (VHO [VInt p, VInt p2, VInt k2] hoExp)
             _ -> normalizeHO (VHO [VInt p, VInt kTimesE] hoExp)
    | otherwise -> normalizeHO (VHO [VInt bVal, VInt eVal] hoExp)
  (VHO [a, b] h1, _)
    | h1 == hoExp ->
        case multExp ub b expVal of
          VHO _ hm | hm == hoMult -> normalizeHO (VHO (base : flattenTower expVal) hoExp)
          bTimesE                 -> combineExpStep ub a bTimesE
  (VInt bVal, expT)
    | Just (p, k) <- getPrimePower bVal ->
        let (pE, restE) = case expT of
                            VHO (VInt pBase : rest) hExp | hExp == hoExp -> (pBase, rest)
                            _ -> (0, [])
        in if pE > 0 && isPrimePowerOf k pE
           then
             let m = getPowerExp k pE
                 eRest = case restE of
                           [r] -> r
                           rs  -> normalizeHO (VHO rs hoExp)
                 newRest = addOffsetToExp ub eRest m
             in normalizeHO (VHO [VInt p, VInt pE, newRest] hoExp)
           else if k == 1
                then normalizeHO (VHO (VInt p : flattenTower expT) hoExp)
                else normalizeHO (VHO (VInt bVal : flattenTower expT) hoExp)
  _ -> normalizeHO (VHO (base : flattenTower expVal) hoExp)
  where
    isPrimePowerOf n baseP
      | n <= 1    = False
      | otherwise = case canonicalFactorization n of
                      [(p, _)] -> p == baseP
                      _        -> False

    getPowerExp n baseP =
      case canonicalFactorization n of
        [(p, e)] | p == baseP -> fromIntegral e
        _                     -> 0

    flattenTower (VHO es h) | h == hoExp = es
    flattenTower v                       = [v]

    addOffsetToExp ubLim eVal m
      | VInt eV <- eVal = VInt (eV + m)
      | VHO [VInt bSub, VInt eSub] hSub <- eVal, hSub == hoExp =
          if canEvalPower ubLim bSub eSub
          then VInt (bSub ^ eSub + m)
          else VHO [eVal, VInt m] hoAdd
      | otherwise = VHO [eVal, VInt m] hoAdd

canEvalPower :: Int -> Integer -> Integer -> Bool
canEvalPower ub b e
  | b <= 0 || e < 0  = False
  | b == 1 || e == 0  = True
  | otherwise =
      let logB   = logBase 10.0 (fromIntegral b :: Double)
          logVal = (fromIntegral e :: Double) * logB
      in logVal <= fromIntegral ub

factorExpExpr :: Int -> Value -> [Value] -> Result [(Value, Value)]
factorExpExpr ub b es = case es of
  [VInt 1] -> canonicalHOFactorization ub b
  _ -> do
    let expVal = case es of
                   [e] -> e
                   _   -> VHO es hoExp
    case (b, expVal) of
      (VInt n, e) | not (isInteger e) ->
        Right [(VInt n, e)]
      _ -> do
        baseFactors <- canonicalHOFactorization ub b
        Right $ cleanAndSort [ (p, multExp ub e expVal) | (p, e) <- baseFactors ]

-- Collapse a non-trivial VHO expression using canonicalize if possible
collapseVHO :: Int -> Value -> Value
collapseVHO ub expr@(VHO _ _) =
  case canonicalize ub expr of
    Right res -> res
    Left _    -> expr
collapseVHO _ v = v

-- Remove explicit 1 bases and 0 exponents, then sort ascending by base (Ord Value)
cleanAndSort :: [(Value, Value)] -> [(Value, Value)]
cleanAndSort factors =
  let valid = filter (\(b, e) -> b /= VInt 1 && e /= VInt 0) factors
  in sortBy (comparing fst) valid

-- Multiply exponent values
multExp :: Int -> Value -> Value -> Value
multExp ub (VInt a) (VInt b) =
  let prod = a * b
      limit = 10 ^ (fromIntegral ub :: Integer)
  in if prod <= limit then VInt prod else VHO [VInt a, VInt b] hoMult
multExp _ (VInt 1) e2 = e2
multExp _ e1 (VInt 1) = e1
multExp _ (VInt 0) _  = VInt 0
multExp _ _ (VInt 0)  = VInt 0
multExp _ e1 e2       = VHO [e1, e2] hoMult

-- Add exponent values
addExp :: Int -> Value -> Value -> Value
addExp _ (VInt a) (VInt b) = VInt (a + b)
addExp _ (VInt 0) e2       = e2
addExp _ e1 (VInt 0)       = e1
addExp _ e1 e2             = VHO [e1, e2] hoAdd

-- Subtract exponent values
subExp :: Int -> Value -> Value -> Value
subExp _ (VInt a) (VInt b) = VInt (a - b)
subExp _ e1 (VInt 0)       = e1
subExp _ e1 e2             = VHO [e1, e2] hoSub

-- Combine factor lists by adding exponents of matching bases
combineFactorLists :: Int -> [(Value, Value)] -> Result [(Value, Value)]
combineFactorLists ub factors =
  let addFactor m (b, e) = M.insertWith (addExp ub) b e m
      grouped = foldl' addFactor M.empty factors
      resList = M.toList grouped
  in Right (cleanAndSort resList)

-- Subtract denominator factor exponents from numerator factor exponents
subtractFactorLists :: Int -> [(Value, Value)] -> [(Value, Value)] -> Result [(Value, Value)]
subtractFactorLists ub num den =
  let numMap = foldl' (\m (b, e) -> M.insertWith (addExp ub) b e m) M.empty num
      subDen m (b, eDen) =
        case M.lookup b m of
          Just eNum -> M.insert b (subExp ub eNum eDen) m
          Nothing   -> M.insert b (subExp ub (VInt 0) eDen) m
      resMap = foldl' subDen numMap den
      hasNegativeExp = any isNegativeExp (M.elems resMap)
  in if hasNegativeExp
     then Left "Bad quotient"
     else Right (cleanAndSort (M.toList resMap))
  where
    isNegativeExp (VInt e)                     = e < 0
    isNegativeExp (VHO [a, b] h) | h == hoSub  = a < b
    isNegativeExp (VHO xs h)     | h == hoMult = any isNegativeExp xs
    isNegativeExp (VHO xs h)     | h == hoAdd  = all isNegativeExp xs
    isNegativeExp _                            = False

-- Reconstruct a Value from a factor list
reconstructValue :: Int -> [(Value, Value)] -> Value
reconstructValue ub factors
  | null factors = VInt 1
  | length factors == 1, fst (head factors) == i1 = snd (head factors)
  | otherwise =
      let limit = 10 ^ (fromIntegral ub :: Integer)
          (evalTerms, symTerms) = partitionFactors ub factors limit
          (coeff, remInts)     = combineIntCoeffs limit evalTerms
          coeffTerm = if coeff == 1 && not (null symTerms && null remInts)
                      then []
                      else [VInt coeff]
          allTerms  = coeffTerm ++ map VInt remInts ++ symTerms
      in normalizeHO $ case allTerms of
           []  -> VInt 1
           [t] -> t
           ts  -> VHO ts hoMult

compareXTerms :: Value -> Value -> Ordering
compareXTerms t1 t2 =
  let (c1, p1) = extractXTerm t1
      (c2, p2) = extractXTerm t2
  in compare p1 p2 <> compare c1 c2
  where
    extractXTerm VX                                         = (VInt 1, VInt 1)
    extractXTerm (VHO [c, VX] h)         | h == hoMult      = (c, VInt 1)
    extractXTerm (VHO [VX, e] h)         | h == hoExp       = (VInt 1, e)
    extractXTerm (VHO [c, VHO [VX, e] hExp] hMult)
      | hMult == hoMult, hExp == hoExp                      = (c, e)
    extractXTerm v                                          = (v, VInt 0)

validateDescendingXTerms :: [Value] -> Result ()
validateDescendingXTerms [] = Right ()
validateDescendingXTerms [_] = Right ()
validateDescendingXTerms (t1:t2:rest) =
  if compareXTerms t1 t2 == GT
  then validateDescendingXTerms (t2:rest)
  else Left "Invalid polynomial/sum in 'X'. The terms must be in strictly descending order."

partitionFactors :: Int -> [(Value, Value)] -> Integer -> ([Integer], [Value])
partitionFactors _ [] _ = ([], [])
partitionFactors ub ((b, e):fs) limit =
  let (evals, syms) = partitionFactors ub fs limit
      eFolded       = foldExponent ub b e
  in case (b, e) of
       (VInt bVal, VInt eVal) ->
         case safePow bVal eVal limit of
           Just p  -> (p : evals, syms)
           Nothing -> (evals, normalizeHO (VHO [b, eFolded] hoExp) : syms)
       (VX, VInt 1) -> (evals, VX : syms)
       (VX, _)      -> (evals, normalizeHO (VHO [VX, eFolded] hoExp) : syms)
       (bVal, VInt 1) -> (evals, bVal : syms)
       (bVal, _)      -> (evals, normalizeHO (VHO [bVal, eFolded] hoExp) : syms)

foldExponent :: Int -> Value -> Value -> Value
foldExponent _ b (VInt eVal)
  | VInt bVal <- b, bVal >= 2 =
      case getPowerK bVal eVal of
        Just k | k == bVal -> VHO [b, VInt 3] hoTet
        _                  -> VInt eVal
foldExponent ub b (VHO [b', e] h)
  | b == b', h == hoExp =
      case foldExponent ub b e of
        VInt k | VInt bVal <- b, k == bVal -> VHO [b, VInt 3] hoTet
        VHO [b'', e'] h' | b == b'', h' == hoTet -> VHO [b, addExp ub e' i1] hoTet
        e' -> VHO [b, e'] hoExp
foldExponent _ _ e = e

getPowerK :: Integer -> Integer -> Maybe Integer
getPowerK b n | b <= 1 || n <= 1 = Nothing
              | otherwise        = go n 0
  where
    go x k | x == 1         = Just k
           | x `mod` b == 0 = go (x `div` b) (k + 1)
           | otherwise      = Nothing

combineIntCoeffs :: Integer -> [Integer] -> (Integer, [Integer])
combineIntCoeffs limit ints = go 1 [] ints
  where
    go acc rems [] = (acc, reverse rems)
    go acc rems (x:xs) =
      case safeMul acc x limit of
        Just acc' -> go acc' rems xs
        Nothing   -> go acc (x:rems) xs

safeMul :: Integer -> Integer -> Integer -> Maybe Integer
safeMul a b limit =
  let p = a * b
  in if p <= limit then Just p else Nothing

safePow :: Integer -> Integer -> Integer -> Maybe Integer
safePow _ 0 _     = Just 1
safePow 0 _ _     = Just 0
safePow 1 _ _     = Just 1
safePow b e limit
  | e < 0     = Nothing
  | otherwise = go 1 b e
  where
    go acc _ 0 = Just acc
    go acc base ex
      | ex `mod` 2 == 1 =
          let acc' = acc * base
          in if acc' > limit then Nothing else go acc' base (ex - 1)
      | otherwise =
          let base' = base * base
          in if base' > limit && ex > 1 then Nothing else go acc base' (ex `div` 2)

------------------------------------------------------------------
-- Exponent Recombining for canonicalize
------------------------------------------------------------------
recombineExponents :: Int -> [(Value, Value)] -> [(Value, Value)]
recombineExponents ub factors =
  if null factors || length factors == 1
  then factors
  else
    let intExps = [ eVal | (_, VInt eVal) <- factors ]
    in if length intExps == length factors && not (null intExps)
       then
         let g = foldl1 gcd intExps
             limit = 10 ^ (fromIntegral ub :: Integer)
         in if g > 1
            then
              let mBases = mapM (\case
                                  (VInt b, VInt e) -> safePow b (e `div` g) limit
                                  _                -> Nothing
                               ) factors
              in case mBases of
                   Just bases ->
                     let bTotal = product bases
                     in cleanAndSort [(VInt bTotal, VInt g)]
                   Nothing -> sweepExponents ub factors
            else sweepExponents ub factors
       else sweepExponents ub factors

extractPowersOf10 :: [(Value, Value)] -> ([(Value, Value)], Maybe (Value, Value))
extractPowersOf10 factors =
  let mExp2 = lookup (VInt 2) [ (b, e) | (b, VInt e) <- factors ]
      mExp5 = lookup (VInt 5) [ (b, e) | (b, VInt e) <- factors ]
  in case (mExp2, mExp5) of
       (Just e2, Just e5) | e2 > 0, e5 > 0 ->
         let k = min e2 e5
             rem2 = if e2 > k then [(VInt 2, VInt (e2 - k))] else []
             rem5 = if e5 > k then [(VInt 5, VInt (e5 - k))] else []
             other = filter (\(b, _) -> b /= VInt 2 && b /= VInt 5) factors
         in (other ++ rem2 ++ rem5, Just (VInt 10, VInt k))
       _ -> (factors, Nothing)

sweepExponents :: Int -> [(Value, Value)] -> [(Value, Value)]
sweepExponents ub factors =
  let (nonTenFactors, mTenFactor) = extractPowersOf10 factors
      limit = 10 ^ (fromIntegral ub :: Integer)
      intFactors = sortBy (comparing fst) [ (b, eVal) | (b, VInt eVal) <- nonTenFactors, eVal > 0 ]
      otherFactors = [ (b, e) | (b, e) <- nonTenFactors, not (isInteger e) || getIntegerValue e <= 0 ]
      combined = if length intFactors < 2
                 then [ (b, VInt e) | (b, e) <- intFactors ]
                 else sweepImpl limit intFactors
      tenList = case mTenFactor of
                  Just tf -> [tf]
                  Nothing -> []
  in cleanAndSort (combined ++ otherFactors) ++ tenList

sweepImpl :: Integer -> [(Value, Integer)] -> [(Value, Value)]
sweepImpl limit factors =
  let active = filter (\(_, e) -> e > 0) factors
  in if length active < 2
     then [ (b, VInt e) | (b, e) <- active ]
     else
       let minE = minimum [ e | (_, e) <- active ]
           (matching, rest) = partition (\(_, e) -> e >= minE) active
           (validPrefix, remainingBases) = getValidPrefix limit matching
       in if length validPrefix >= 2
          then
            let bCombined = VInt (product [ bv | (VInt bv, _) <- validPrefix ])
                combinedTerm = (bCombined, VInt minE)
                remMatching = [ (b, e - minE) | (b, e) <- validPrefix, e - minE > 0 ] ++ remainingBases
            in combinedTerm : sweepImpl limit (remMatching ++ rest)
          else
            let (firstB, firstE) = head matching
                firstRem = if firstE > minE then [(firstB, firstE - minE)] else []
                remainingMatching = tail matching
            in (firstB, VInt minE) : sweepImpl limit (firstRem ++ remainingMatching ++ rest)

getValidPrefix :: Integer -> [(Value, Integer)] -> ([(Value, Integer)], [(Value, Integer)])
getValidPrefix limit pairs = go 1 [] pairs
  where
    go _ acc [] = (reverse acc, [])
    go pAcc acc ((b, e):ps) =
      case b of
        VInt bv ->
          let pNext = pAcc * bv
          in if pNext <= limit
             then go pNext ((b, e):acc) ps
             else (reverse acc, (b, e):ps)
        _ -> (reverse acc, (b, e):ps)

canonicalize :: Int -> Value -> Result Value
canonicalize u v = case canonicalHOFactorization u v of
                     Right cs -> Right $ normalizeHO $ reconstructValue u (recombineExponents u cs)
                     Left e   -> Left e

-------------------------------------
--  Roots and Logarithms
-------------------------------------
evalSingleLog :: Int -> Value -> Value -> Result Value
evalSingleLog ub val b
  | val == b = Right (VInt 1)
  | otherwise = case val of
  v | isInteger v, isInteger b ->  
        let aVal = getIntegerValue v 
            bVal = getIntegerValue b 
        in if aVal <= 0 || bVal <= 1 
           then Left "Only positive integral logarithms with base > 1 are allowed"
           else case getExactLog bVal aVal of
                  Just k  -> Right (VInt k)
                  Nothing -> Left "Only integral logarithms are allowed"

  VHO [b', e] h | h == hoExp, b == b' ->
        Right e
                        
  VHO [b', e] h | h == hoTet, b == b' ->  
        case subExp ub e i1 of 
          VInt 1 -> Right b'
          e'     -> Right (VHO [b', e'] hoTet)

  VHO [b1, r] h1 | h1 == hoTet, VHO [b2, q] h2 <- b, h2 == hoTet, b1 == b2, q < r ->
        let rMinus2 = subExp ub r i2
            qMinus2 = subExp ub q i2
            tetR    = foldExponent ub b1 (VHO [b1, rMinus2] hoTet)
            tetQ    = foldExponent ub b1 (VHO [b1, qMinus2] hoTet)
            diff    = subExp ub tetR tetQ
        in Right (VHO [b1, diff] hoExp)
        
  VHO [b', e] h | h == hoPent, b == b' ->
        let innerTet = foldExponent ub b' (VHO [b', subExp ub e i1] hoPent)
        in case innerTet of 
             VInt k -> case subExp ub (VInt k) i1 of
                         VInt 1 -> Right b'
                         k'     -> Right (VHO [b', k'] hoTet)
             VHO [b'', e'] h' | h' == hoTet -> Right (VHO [b'', subExp ub e' i1] hoTet)
             _ -> Right (VHO [b', subExp ub innerTet i1] hoTet)

  VHO terms h | h == hoMult ->
        case mapM (\t -> evalSingleLog ub t b) terms of
          Right logTerms -> Right (collapseVHO ub (VHO logTerms hoAdd))
          Left err       -> Left err

  VHO [b', _] _ | isInteger b, isInteger b' ->
        let aVal = getIntegerValue b'
            bVal = getIntegerValue b
        in case getExactLog bVal aVal of
             Just _  -> Right (VHO [val, b] hoLog)
             Nothing -> Left "Only integral logarithms are allowed"

  _ -> Right (VHO [val, b] hoLog)

getExactLog :: Integer -> Integer -> Maybe Integer
getExactLog b a
  | a <= 0 || b <= 1 = Nothing
  | a == 1           = Just 0
  | otherwise        = go a 0
  where go 1 acc = Just acc
        go n acc = if n `mod` b == 0 then go (n `div` b) (acc + 1) else Nothing

--------------------------------------------------------------------------------
-- Modular Arithmetic Engine (used by xi and range terminal-end refinement)
--------------------------------------------------------------------------------
powMod :: Integer -> Integer -> Integer -> Integer
powMod _ _ 1 = 0
powMod base expVal m = go (base `mod` m) expVal 1
  where
    go _ 0 acc = acc
    go b e acc
      | even e    = go ((b * b) `mod` m) (e `div` 2) acc
      | otherwise = go ((b * b) `mod` m) (e `div` 2) ((acc * b) `mod` m)

extGcd :: Integer -> Integer -> (Integer, Integer, Integer)
extGcd a 0 = (a, 1, 0)
extGcd a b =
  let (g, x1, y1) = extGcd b (a `mod` b)
  in (g, y1, x1 - (a `div` b) * y1)

crtPairs :: [(Integer, Integer)] -> Maybe Integer
crtPairs [] = Just 0
crtPairs ((r0, m0):rest) = fmap fst $ foldM step (r0 `mod` m0, m0) rest
  where
    step (r1, m1) (r2, m2) =
      let (g, inv, _) = extGcd m1 m2
      in if g /= 1
           then Nothing
           else let diff = (r2 - r1) `mod` m2
                    k    = (diff * inv) `mod` m2
                    m'   = m1 * m2
                in Just ((r1 + m1 * k) `mod` m', m')

-- | Conservative lower bound on an integer-valued expression, capped at 'cap'.
valueLowerBoundCap :: Integer -> Value -> Maybe Integer
valueLowerBoundCap cap val = case val of
  VInt n | n >= 0 -> Just (min cap n)
  VHO [x] _       -> valueLowerBoundCap cap x
  VHO xs h
    | h == hoAdd -> do
        lbs <- mapM (valueLowerBoundCap cap) xs
        Just (min cap (sum lbs))
    | h == hoMult -> do
        lbs <- mapM (valueLowerBoundCap cap) xs
        if 0 `elem` lbs then Just 0 else Just (min cap (product lbs))
    | h >= hoExp, (b:es) <- xs, not (null es) -> do
        lbB <- valueLowerBoundCap cap b
        lbEs <- mapM (valueLowerBoundCap cap) es
        if all (>= 1) lbEs
          then if h > hoExp && lbB >= 2 && any (>= 2) lbEs
                 then Just cap
                 else if lbB == 0 then Just 0
                 else if lbB == 1 then Just 1
                 else if head lbEs >= 1 then Just (min cap (safePowCap cap lbB (head lbEs)))
                 else Just lbB
          else if h == hoExp && es == [i0]
                 then Just (min cap 1)
                 else Nothing
  VRng rd
    | Just (h, _, _) <- rngHyperOp rd
    , Just b <- rngStart rd
    , h >= hoMult
    , isRangePositiveBounds rd ->
        valueLowerBoundCap cap b
  VChain bs hs
    | all (\h -> isInteger h && h >= hoMult) hs
    , not (null bs) -> do
        lbs <- mapM (valueLowerBoundCap cap) (filter (\t -> case t of VEll _ -> False; _ -> True) bs)
        if all (>= 1) lbs then Just (head lbs) else Nothing
  _ -> Nothing
  where
    safePowCap lim b e
      | e <= 0    = 1
      | b <= 1    = b
      | otherwise = go b e 1
      where
        go _ 0 acc = acc
        go p n acc
          | p >= lim && n > 0 = lim
          | odd n && acc * p >= lim = lim
          | otherwise =
              let acc' = if odd n then min lim (acc * p) else acc
                  n'   = n `div` 2
              in if n' == 0 then acc'
                 else go (min lim (p * p)) n' acc'

isRangePositiveBounds :: RangeDef -> Bool
isRangePositiveBounds rd = case (rngStart rd, rngEnd rd, rngStep rd) of
  (Just (VInt b), VInt e, VInt s) -> b >= 1 && e >= 1 && s >= 1
  (Just b, VInt e, VInt s)        -> e >= 1 && s >= 1 && valueLowerBoundCap 1 b >= Just 1
  _                               -> False

-- | Compute (val mod m) for m > 0 cleanly across concrete integers, towers, tetration, and ranges.
valueMod :: Value -> Integer -> Maybe Integer
valueMod val m
  | m <= 0 = Nothing
  | otherwise = case val of
      VInt n | n >= 0 -> Just (n `mod` m)
      VInt _          -> Nothing
      _ | m == 1 -> if isJust (valueLowerBoundCap 0 val) then Just 0 else Nothing
      VHO [x] _ -> valueMod x m
      VHO xs h
        | h == hoAdd -> do
            rs <- mapM (`valueMod` m) xs
            Just (sum rs `mod` m)
        | h == hoSub, not (null xs) -> do
            rs <- mapM (`valueMod` m) xs
            Just (foldl1 (\a b -> (a - b) `mod` m) rs)
        | h == hoMult ->
            let step acc x
                  | acc == 0 && isJust (valueLowerBoundCap 0 x) = Just 0
                  | otherwise = do
                      rx <- valueMod x m
                      Just ((acc * rx) `mod` m)
            in foldM step 1 xs
        | h == hoMod, [a, VInt m'] <- xs, m' > 0, m' `mod` m == 0 ->
            valueMod a m
        | h == hoExp, (b:es) <- xs, not (null es) ->
            let eVal = if length es == 1 then head es else VHO es hoExp
            in expModValue m b eVal
        | isInteger h, h >= hoTet, (b:rest) <- xs, not (null rest) ->
            let hPrev = addHOLevel h (-1)
                eVal  = if length rest == 1 then head rest else VHO rest h
            in do
              bm <- valueMod b m
              case () of
                _ | bm == 0, all (\t -> valueLowerBoundCap 1 t >= Just 1) rest -> Just 0
                  | bm == 1, all (\t -> valueLowerBoundCap 0 t >= Just 0) rest -> Just (1 `mod` m)
                  | eVal == i1 -> Just bm
                  | eVal == i2 -> valueMod (VHO [b, b] hPrev) m
                  | h == hoTet, VInt k <- eVal, k >= 3, m <= 1000000000 ->
                      expModValue m b (VHO [b, VInt (k - 1)] hoTet)
                  | otherwise -> Nothing
      VRng rd -> case rngHyperOp rd of
        Just (h, _, _)
          | h >= hoExp, Just b <- rngStart rd, isRangePositiveBounds rd -> do
              bm <- valueMod b m
              if bm == 0 then Just 0
              else if bm == 1 then Just (1 `mod` m)
              else case (h == hoExp, rngKind rd, b, rngEnd rd, rngStep rd) of
                (True, ArithmeticRange, VInt bI, VInt eI, VInt sI) | sI >= 1 ->
                  let nextB = if bI <= eI then bI + sI else bI - sI
                      hasMore = if bI <= eI then nextB <= eI else nextB >= eI
                  in if not hasMore
                     then Just (bI `mod` m)
                     else expModValue m (VInt bI) (VRng (rd { rngStart = Just (VInt nextB) }))
                _ -> Nothing
          | h == hoMult, rngKind rd == ArithmeticRange, rngStep rd == i1
          , Just (VInt bI) <- rngStart rd, VInt eI <- rngEnd rd, bI >= 0, eI >= 0 ->
              let lo = min bI eI
                  hi = max bI eI
              in if hi - lo + 1 >= m
                   then Just 0
                   else if hi - lo <= 5000
                        then Just (foldl' (\acc v -> (acc * v) `mod` m) (1 `mod` m) [lo .. hi])
                        else Nothing
          | h == hoAdd, rngKind rd == ArithmeticRange
          , Just (VInt bI) <- rngStart rd, VInt eI <- rngEnd rd, VInt sI <- rngStep rd, sI >= 1 ->
              let e' = if bI <= eI then eI - ((eI - bI) `mod` sI) else eI + ((bI - eI) `mod` sI)
                  k  = abs (e' - bI) `div` sI + 1
                  s  = (k * (bI + e')) `div` 2
              in Just (s `mod` m)
          | h == hoAdd -> do
              terms <- rangeToValues 5000 rd
              rs <- mapM (`valueMod` m) terms
              Just (sum rs `mod` m)
          | h == hoMult -> do
              terms <- rangeToValues 5000 rd
              rs <- mapM (`valueMod` m) terms
              Just (foldl' (\acc r -> (acc * r) `mod` m) (1 `mod` m) rs)
        _ -> Nothing
      VChain bs (h:hs)
        | not (any (\v -> case v of VEll _ -> True; _ -> False) bs)
        , null hs || all (== h) hs ->
            valueMod (VHO bs h) m
        | isInteger h, h >= hoExp
        , null hs || all (== h) hs
        , not (null bs)
        , all (\t -> case t of VEll _ -> True; _ -> valueLowerBoundCap 1 t >= Just 1) bs -> do
            bm <- valueMod (head bs) m
            if bm == 0 then Just 0
            else if bm == 1 then Just (1 `mod` m)
            else Nothing
      _ -> Nothing

expModValue :: Integer -> Value -> Value -> Maybe Integer
expModValue m b eVal
  | m == 1 = if isJust (valueLowerBoundCap 0 b) && isJust (valueLowerBoundCap 0 eVal) then Just 0 else Nothing
  | otherwise = do
      bm <- valueMod b m
      case () of
        _ | bm == 0, valueLowerBoundCap 1 eVal >= Just 1 -> Just 0
          | bm == 0, eVal == i0 -> Just (1 `mod` m)
          | bm == 1, valueLowerBoundCap 0 eVal >= Just 0 -> Just 1
          | VInt e <- eVal, e >= 0 -> Just (powMod bm e m)
          | m <= 1000000000, valueLowerBoundCap 0 eVal >= Just 0 -> do
              let pf = canonicalFactorization m
                  primePowerRem (p, k) =
                    let pk = p ^ k
                    in if bm `mod` p == 0
                         then case eVal of
                                VInt e | e >= 0 -> Just (powMod bm e pk, pk)
                                _ | valueLowerBoundCap (toInteger k) eVal >= Just (toInteger k) -> Just (0, pk)
                                  | otherwise -> Nothing
                         else do
                           let phiPK = p ^ (k - 1) * (p - 1)
                           eRed <- valueMod eVal phiPK
                           Just (powMod bm eRed pk, pk)
              pairs <- mapM primePowerRem pf
              crtPairs pairs
          | otherwise -> Nothing

--------------------------------------------------------------------------------
-- Stateful, Memoized, Non-Looping Mathematical Comparison Engine
--------------------------------------------------------------------------------
compareValues :: Value -> Value -> Eval Ordering
compareValues v1 v2
  | v1 == v2  = pure EQ
  | otherwise = do
      mCached <- getCachedCompare v1 v2
      case mCached of
        Just ord -> pure ord
        Nothing  -> do
          inStack <- isCompareInStack v1 v2
          if inStack
            then pure (compare v1 v2)
            else do
              pushCompareStack v1 v2
              res <- computeCompareValues v1 v2
              popCompareStack v1 v2
              saveCachedCompare v1 v2 res
              pure res

isPositiveValue :: Value -> Eval Bool
isPositiveValue val = do
  ord <- compareValues val (VInt 0)
  pure (ord == GT)

computeCompareValues :: Value -> Value -> Eval Ordering
computeCompareValues v1 v2 = do
  let (v1', v2') = cancelCommonTerms v1 v2
  if v1' /= v1 || v2' /= v2
    then compareValues v1' v2'
    else case (v1, v2) of
      (VInt n1, VInt n2) -> pure (compare n1 n2)

      (VInt n, VHO _ _) | n <= 0 -> pure LT
      (VHO _ _, VInt n) | n <= 0 -> pure GT

      (VSig vA, VSig vB)                   -> compareValues vA vB
      (VSig vA, other)                     -> do
        let lowerBound = VHO [vA, i1] hoAdd
            upperBound = getSigmaUpperBound vA
        cL <- compareValues other lowerBound
        case cL of
          LT -> pure GT
          _  -> do
            cU <- compareValues other upperBound
            case cU of
              GT -> pure LT
              _  -> compareValues vA other
      (other, VSig vB)                     -> do
        ord <- computeCompareValues (VSig vB) other
        pure (case ord of GT -> LT; LT -> GT; EQ -> EQ)

      (VFuncIter b1 i1', VFuncIter b2 i2') -> do
        resI <- compareValues i1' i2'
        if resI /= EQ then pure resI else compareValues b1 b2
      (VFuncIter _ _, _)                   -> pure GT
      (_, VFuncIter _ _)                   -> pure LT

      (VPrimeSeq o1 c1, VPrimeSeq o2 c2)    -> pure (compare c1 c2 <> compare o1 o2)
      (VPrimeSeq _ _, _)                   -> pure GT
      (_, VPrimeSeq _ _)                   -> pure LT

      (VDivSeq f1 o1 c1, VDivSeq f2 o2 c2) -> pure (compare c1 c2 <> compare f1 f2 <> compare o1 o2)
      (VDivSeq _ _ _, _)                   -> pure GT
      (_, VDivSeq _ _ _)                   -> pure LT

      (VWeakHO xs1 h1, VWeakHO xs2 h2)     -> do
        resH <- compareValues h1 h2
        if resH /= EQ then pure resH else pure (compare xs1 xs2)
      (VWeakHO _ _, _)                     -> pure GT
      (_, VWeakHO _ _)                     -> pure LT

      (VFGHIter f1 b1 c1, VFGHIter f2 b2 c2) -> do
        resF <- compareValues f1 f2
        if resF /= EQ then pure resF else do
          resC <- compareValues c1 c2
          if resC /= EQ then pure resC else compareValues b1 b2
      (VFGHIter _ _ _, _)                  -> pure GT
      (_, VFGHIter _ _ _)                  -> pure LT

      (VFGH f1 b1, VFGH f2 b2) -> do
        resF <- compareValues f1 f2
        if resF /= EQ then pure resF else compareValues b1 b2
      (VFGH _ _, _)                        -> pure GT
      (_, VFGH _ _)                        -> pure LT

      (VFactIter b1 c1, VFactIter b2 c2) -> do
        resC <- compareValues c1 c2
        if resC /= EQ then pure resC else compareValues b1 b2
      (VFactIter _ _, _)                   -> pure GT
      (_, VFactIter _ _)                   -> pure LT
      (VOrdinal o1, VOrdinal o2)           -> pure (compare o1 o2)
      (VOrdinal _, _)                      -> pure GT
      (_, VOrdinal _)                      -> pure LT

      (VArNo xs1 t1, VArNo xs2 t2)
        | (t1 == BEAF || t1 == BAN) && (t2 == BEAF || t2 == BAN) -> compareBEAFArrays xs1 xs2
        | t1 == Graham && t2 == Graham                           -> compareGrahamArrays xs1 xs2
        | t1 == Graham                                           -> pure LT
        | t2 == Graham                                           -> pure GT
      (VArNo _ _, _)                       -> pure GT
      (_, VArNo _ _)                       -> pure LT

      _ | isSeparatorVal v1 && isSeparatorVal v2 -> compareSeparators v1 v2
      (VBANOp _ _ _, _)                    -> pure GT
      (_, VBANOp _ _ _)                    -> pure LT
      (VGeometricSep _ _ _, _)             -> pure GT
      (_, VGeometricSep _ _ _)             -> pure LT
      (VCircleSep _ _, _)                  -> pure GT
      (_, VCircleSep _ _)                  -> pure LT
      (VAngleSep _, _)                     -> pure GT
      (_, VAngleSep _)                     -> pure LT
      (VSep _, _)                          -> pure GT
      (_, VSep _)                          -> pure LT

      (VLegn op1 l1 cnt1, VLegn op2 l2 cnt2) -> pure (compare op1 op2 <> compare l1 l2 <> compare cnt1 cnt2)
      (VLegn _ _ _, _)                     -> pure GT
      (_, VLegn _ _ _)                     -> pure LT

      (VX, VX)                             -> pure EQ
      (VX, VInt _)                         -> pure GT
      (VInt _, VX)                         -> pure LT

      (VHO [b1, n1] h1, VHO [b2, n2] h2) -> do
        mThresh <- checkHyperOpThreshold h1 h2 b1 n1 b2 n2
        case mThresh of
          Just ord -> pure ord
          Nothing  -> compareVHO (VHO [b1, n1] h1) (VHO [b2, n2] h2)

      (VHO xs1 h1, VHO xs2 h2)             -> compareVHO (VHO xs1 h1) (VHO xs2 h2)
      (VHO _ _, VInt _)                    -> pure GT
      (VInt _, VHO _ _)                    -> pure LT

      (VRng _, VRng _) -> pure (compare v1 v2)
      (VRng _, VInt _) -> pure GT
      (VInt _, VRng _) -> pure LT
      (VChain _ _, VChain _ _) -> pure (compare v1 v2)
      (VChain _ _, _)          -> pure GT
      (_, VChain _ _)          -> pure LT
      (VList _, VList _) -> pure (compare v1 v2)
      (VList _, _)       -> pure GT
      (_, VList _)       -> pure LT

      _                                   -> pure (compare v1 v2)

cancelCommonTerms :: Value -> Value -> (Value, Value)
cancelCommonTerms (VHO terms1 h1) (VHO terms2 h2)
  | h1 == hoAdd, h2 == hoAdd =
      let (rem1, rem2) = stripCommonElements terms1 terms2
      in (wrapHO rem1 hoAdd, wrapHO rem2 hoAdd)
  | h1 == hoMult, h2 == hoMult =
      let (rem1, rem2) = stripCommonElements terms1 terms2
      in (wrapHO rem1 hoMult, wrapHO rem2 hoMult)
  where
    stripCommonElements xs ys =
      let common = [x | x <- xs, x `elem` ys]
          removeFirst _ [] = []
          removeFirst e (t:ts) = if e == t then ts else t : removeFirst e ts
          xs' = foldr removeFirst xs common
          ys' = foldr removeFirst ys common
      in (xs', ys')
    wrapHO [] _  = VInt 0
    wrapHO [t] _ = t
    wrapHO ts h  = VHO ts h
cancelCommonTerms v1 v2 = (v1, v2)

checkHyperOpThreshold :: Value -> Value -> Value -> Value -> Value -> Value -> Eval (Maybe Ordering)
checkHyperOpThreshold (VInt h1) (VInt h2) b1 n1 b2 n2
  | h1 == h2, h1 >= 3 = do
      cN <- compareValues n2 (VHO [n1, i1] hoAdd)
      case cN of
        EQ -> do
          let threshold = computeHyperOpBase (h1 - 1) b2 b2
          cT <- compareValues b1 threshold
          case cT of
            GT -> pure (Just GT)
            EQ -> pure (Just GT)
            LT -> pure (Just LT)
        _ -> pure Nothing
  | otherwise = pure Nothing
checkHyperOpThreshold _ _ _ _ _ _ = pure Nothing

computeHyperOpBase :: Integer -> Value -> Value -> Value
computeHyperOpBase 2 b1 b2 = VHO [b1, b2] hoMult
computeHyperOpBase 3 b1 b2 = VHO [b1, b2] hoExp
computeHyperOpBase 4 b1 b2 = VHO [b1, b2] hoTet
computeHyperOpBase 5 b1 b2 = VHO [b1, b2] hoPent
computeHyperOpBase _ b1 _  = b1

compareBEAFArrays :: [Value] -> [Value] -> Eval Ordering
compareBEAFArrays xs ys = do
  let sepsX = [v | v <- xs, isSeparatorVal v]
      sepsY = [v | v <- ys, isSeparatorVal v]
  case (sepsX, sepsY) of
    ([], []) ->
      case compare (length xs) (length ys) of
        EQ  -> compareListRightToLeft (reverse xs) (reverse ys)
        ord -> pure ord
    ([], _:_) -> pure LT
    (_:_, []) -> pure GT
    _ -> do
      maxSepX <- findMaxSeparator sepsX
      maxSepY <- findMaxSeparator sepsY
      cSep <- compareSeparators maxSepX maxSepY
      case cSep of
        EQ  -> case compare (length xs) (length ys) of
                 EQ  -> compareListRightToLeft (reverse xs) (reverse ys)
                 ord -> pure ord
        ord -> pure ord

isSeparatorVal :: Value -> Bool
isSeparatorVal (VSep _)                = True
isSeparatorVal (VLegn False _ _)       = True
isSeparatorVal (VHyperSep _ _ _)       = True
isSeparatorVal (VAngleSep _)           = True
isSeparatorVal (VCircleSep _ _)        = True
isSeparatorVal (VGeometricSep _ _ _)   = True
isSeparatorVal (VBANOp _ _ _)          = True
isSeparatorVal _                       = False

findMaxSeparator :: [Value] -> Eval Value
findMaxSeparator []     = error "findMaxSeparator: empty list"
findMaxSeparator [s]    = pure s
findMaxSeparator (s:ss) = do
  maxRest <- findMaxSeparator ss
  ord <- compareSeparators s maxRest
  pure $ if ord == GT then s else maxRest

splitOnSegmentSep :: [Value] -> [[Value]]
splitOnSegmentSep [] = [[]]
splitOnSegmentSep xs =
  case break (== VSegmentSep) xs of
    (seg, [])     -> [seg]
    (seg, _:rest) -> seg : splitOnSegmentSep rest

effectiveInner :: Integer -> [Value] -> [Value]
effectiveInner c []   = [VInt c]
effectiveInner _ lvls = lvls

compareSegmentedInner :: [Value] -> [Value] -> Eval Ordering
compareSegmentedInner in1 in2 = do
  let segs1 = splitOnSegmentSep in1
      segs2 = splitOnSegmentSep in2
  case compare (length segs1) (length segs2) of
    EQ  -> compareSegList segs1 segs2
    ord -> pure ord
  where
    compareSegList [] [] = pure EQ
    compareSegList (x:xs) (y:ys) = do
      c <- compareSingleSeg x y
      case c of
        EQ  -> compareSegList xs ys
        ord -> pure ord
    compareSegList _ _ = pure EQ
    compareSingleSeg [VArNo inner1 BAN] [VArNo inner2 BAN] = compareBEAFArrays inner1 inner2
    compareSingleSeg s1 s2 = compareBEAFArrays s1 s2

compareSeparators :: Value -> Value -> Eval Ordering
compareSeparators s1 s2
  | s1 == s2  = pure EQ
  | otherwise = case (s1, s2) of
      -- 00. Generalized VBANOp (level >= 11) dominates geometric separators, circle, angle, etc.
      (VBANOp l1 c1 in1, VBANOp l2 c2 in2) ->
        case compare l1 l2 of
          EQ  -> compareSegmentedInner (effectiveInner c1 in1) (effectiveInner c2 in2)
          ord -> pure ord
      (VBANOp _ _ _, _)              -> pure GT
      (_, VBANOp _ _ _)              -> pure LT

      -- 0. Geometric separators dominate circle, angle-bracketed, hyperseparators, nested arrays and flat separators
      (VGeometricSep sh1 c1 in1, VGeometricSep sh2 c2 in2) ->
        case compare sh1 sh2 of
          EQ  -> compareSegmentedInner (effectiveInner c1 in1) (effectiveInner c2 in2)
          ord -> pure ord
      (VGeometricSep sh1 c1 in1, VCircleSep c2 in2) ->
        case compare sh1 CircleShape of
          EQ  -> compareSegmentedInner (effectiveInner c1 in1) (effectiveInner c2 in2)
          ord -> pure ord
      (VCircleSep c1 in1, VGeometricSep sh2 c2 in2) ->
        case compare CircleShape sh2 of
          EQ  -> compareSegmentedInner (effectiveInner c1 in1) (effectiveInner c2 in2)
          ord -> pure ord
      (VGeometricSep _ _ _, _)       -> pure GT
      (_, VGeometricSep _ _ _)       -> pure LT

      -- 0a. Circle separators dominate angle-bracketed, hyperseparators, nested arrays and flat separators
      (VCircleSep c1 in1, VCircleSep c2 in2) ->
        compareSegmentedInner (effectiveInner c1 in1) (effectiveInner c2 in2)
      (VCircleSep _ _, _)            -> pure GT
      (_, VCircleSep _ _)            -> pure LT

      -- 0b. Hyperseparators and Angle-bracketed separators dominate standard nested arrays and flat separators
      (VHyperSep c1 n1 in1, VHyperSep c2 n2 in2) ->
        if c1 == c2 then compareSegmentedInner (effectiveInner n1 in1) (effectiveInner n2 in2)
        else if c1 == '\\' && c2 == '/' then pure LT
        else pure GT
      (VHyperSep _ _ _, VAngleSep _) -> pure LT
      (VAngleSep _, VHyperSep _ _ _) -> pure GT
      (VAngleSep lvls1, VAngleSep lvls2) ->
        compareSegmentedInner lvls1 lvls2
      (VHyperSep _ _ _, _)           -> pure GT
      (_, VHyperSep _ _ _)           -> pure LT
      (VAngleSep _, _)               -> pure GT
      (_, VAngleSep _)               -> pure LT

      -- 1. Nested array separator [A] vs Nested array separator [B]
      (VSep [VArNo inner1 BAN], VSep [VArNo inner2 BAN]) ->
        compareBEAFArrays inner1 inner2

      -- 2. Nested array separator [A] dominates ANY flat dimensional separator or BEAF Legn
      (VSep [VArNo _ BAN], _) -> pure GT
      (_, VSep [VArNo _ BAN]) -> pure LT

      -- 3. BEAF Nested trimensional separator ((100) 1) dominates flat dimensional separators
      (VSep lvls1, VSep lvls2)
        | any isSeparatorVal lvls1, not (any isSeparatorVal lvls2) -> pure GT
        | not (any isSeparatorVal lvls1), any isSeparatorVal lvls2 -> pure LT
        | any isSeparatorVal lvls1, any isSeparatorVal lvls2       ->
            compareListRightToLeft (reverse lvls1) (reverse lvls2)

      -- 4. Flat Bird separators vs flat Bird separators (s1, ...) vs (t1, ...)
      (VSep lvls1, VSep lvls2) ->
        case compare (length lvls1) (length lvls2) of
          EQ  -> compareListRightToLeft (reverse lvls1) (reverse lvls2)
          ord -> pure ord

      -- 5. BEAF Legn separator vs VSep
      (VLegn False l1 c1, VSep [VInt l2]) ->
        pure (compare l1 (VInt l2) <> compare c1 (VInt 1))
      (VSep [VInt l1], VLegn False l2 c2) ->
        pure (compare (VInt l1) l2 <> compare (VInt 1) c2)
      (VLegn False _ _, VSep _) ->
        pure LT
      (VSep _, VLegn False _ _) ->
        pure GT

      (VLegn False l1 c1, VLegn False l2 c2) ->
        pure (compare l1 l2 <> compare c1 c2)

      _ -> pure (compare s1 s2)

compareGrahamArrays :: [Value] -> [Value] -> Eval Ordering
compareGrahamArrays xs ys = case (xs, ys) of
  ([b1, e1, a1, x1], [b2, e2, a2, x2]) -> do
    cX <- compareValues x1 x2
    case cX of
      EQ -> do
        cA <- compareValues a1 a2
        case cA of
          EQ -> do
            cE <- compareValues e1 e2
            case cE of
              EQ  -> compareValues b1 b2
              ord -> pure ord
          ord -> pure ord
      ord -> pure ord
  _ -> pure (compare (length xs) (length ys) <> compare xs ys)

compareListRightToLeft :: [Value] -> [Value] -> Eval Ordering
compareListRightToLeft [] [] = pure EQ
compareListRightToLeft [] _  = pure LT
compareListRightToLeft _  [] = pure GT
compareListRightToLeft (x:xs) (y:ys) = do
  c <- compareValues x y
  case c of
    EQ  -> compareListRightToLeft xs ys
    ord -> pure ord

compareVHO :: Value -> Value -> Eval Ordering
compareVHO (VHO xs1 h1) (VHO xs2 h2) = case (h1, h2) of
  (VInt lvl1, VInt lvl2)
    | lvl1 /= lvl2 ->
        if lvl1 > lvl2 then pure GT else pure LT
    | lvl1 == 3, length xs1 == 2, length xs2 == 2 ->
        compareExponents (head xs1) (last xs1) (head xs2) (last xs2)
    | otherwise ->
        case compare (length xs1) (length xs2) of
          EQ  -> compareListRightToLeft (reverse xs1) (reverse xs2)
          ord -> pure ord
  _ -> pure (compare h1 h2 <> compare (length xs1) (length xs2) <> compare xs1 xs2)
compareVHO v1 v2 = pure (compare v1 v2)

compareExponents :: Value -> Value -> Value -> Value -> Eval Ordering
compareExponents b1 e1 b2 e2 = case (b1, b2) of
  (VInt base1, VInt base2) | base1 > 1, base2 > 1 -> do
    let log1 = logBase10 base1
        log2 = logBase10 base2
    cE <- compareValues e1 e2
    case cE of
      EQ -> pure (compare log1 log2)
      _  -> case compare log1 log2 of
              EQ  -> pure cE
              ord -> if cE == ord then pure cE else pure (compare ((fromIntegral base1 :: Double) ** (1.0 :: Double)) ((fromIntegral base2 :: Double) ** (1.0 :: Double)))
  _ -> compareListRightToLeft [e1, b1] [e2, b2]

logBase10 :: Integer -> Double
logBase10 n = logBase 10 (fromIntegral n :: Double)

--------------------------------------------------------------------------------
-- Sum of Divisors Function (Sigma / σ) Upper Bound (ubs) & Implementation
--------------------------------------------------------------------------------
ubs :: Value -> Value
ubs v = case v of
  VHO xs h
    | h >= i3 ->
        let b = case xs of (firstElem:_) -> firstElem; [] -> VInt 2
        in VHO [b, v] hoMult
    | h == i2 ->
        let subUbs = map ubs xs
        in case subUbs of
             []  -> VInt 1
             [x] -> x
             _   -> VHO subUbs hoMult
    | h == i1 ->
        let subUbs = map ubs xs
            lenVal = VInt (fromIntegral (length xs))
            maxVal = case subUbs of
                       []  -> VInt 0
                       [x] -> x
                       _   -> maximum subUbs
        in VHO [lenVal, maxVal] hoMult
    | otherwise ->
        let b = case xs of (firstElem:_) -> firstElem; [] -> VInt 2
        in VHO [b, v] hoMult

  VInt n
    | n <= 0    -> VInt 0
    | n == 1    -> VInt 1
    | otherwise ->
        let factors = canonicalFactorization n
            sig = product [ (p ^ (e + 1) - 1) `div` (p - 1) | (p, e) <- factors ]
        in VInt sig

  VRng rd ->
    let e = rngEnd rd
        ml = rngTermCount rd
        mHO = rngHyperOp rd
        l = case ml of
              Just len -> len
              Nothing  -> case mHO of
                            Just (_, tl, _) | not (null tl) -> VInt (fromIntegral (length tl))
                            _                               -> VInt 2
        maxElem = case mHO of
                    Just (_, tl, _) | not (null tl) -> maximum tl
                    _                               -> e
        h = case mHO of
              Just (hVal, _, _) -> hVal
              Nothing           -> hoMult
        nextH = addHOLevel h 1
    in VHO [maxElem, l] nextH

  VList xs ->
    VHO [maximum xs, VInt (fromIntegral (length xs))] hoMult

  VArNo xs arrType ->
    let v' = VArNo xs arrType
    in VHO [VHO [v', VHO [v', VInt 2] hoAdd] hoMult, VInt 8] hoDiv

  VSig vInner ->
    ubs vInner

  VLegn _ _ _ ->
    v

  VSep _ ->
    v

  VHyperSep _ _ _ ->
    v

  VAngleSep _ ->
    v

  VCircleSep _ _ ->
    v

  VGeometricSep _ _ _ ->
    v

  VBANOp _ _ _ ->
    v

  VSegmentSep ->
    v

  VEll _ ->
    v

  VOrdinal _ ->
    v

  VFGH _ _ ->
    v

  VFGHIter _ _ _ ->
    v

  VFactIter _ _ ->
    v

  VFuncIter _ _ ->
    v

  VDivSeq _ _ _ ->
    v

  VPrimeSeq _ _ ->
    v

  VWeakHO _ _ ->
    v

  VChain _ _ ->
    v

  VX ->
    VX

getSigmaUpperBound :: Value -> Value
getSigmaUpperBound = ubs

sigmaEval :: Value -> Eval Value
sigmaEval val = do
  ub <- getEvalUBPowerOf10
  liftResult (computeSigma ub val)

factorizeForSigma :: Int -> Value -> Result [(Value, Value)]
factorizeForSigma ub val = case val of
  VHO [b, e] h
    | h == hoTet, e > i2 -> do
        bFactors <- canonicalHOFactorization ub b
        let eMinus1 = subExp ub e i1
            tetPower = VHO [b, eMinus1] hoTet
            scaleFactor (p, k) = (p, multExp ub k tetPower)
        Right (map scaleFactor bFactors)
    | h == hoPent, e > i2 -> do
        bFactors <- canonicalHOFactorization ub b
        let eMinus1 = subExp ub e i1
            pentPower = VHO [b, eMinus1] hoPent
            pentMinus1 = subExp ub pentPower i1
            tetPower = VHO [b, pentMinus1] hoTet
            scaleFactor (p, k) = (p, multExp ub k tetPower)
        Right (map scaleFactor bFactors)
  VHO xs h | h == hoMult -> do
    subFactors <- mapM (factorizeForSigma ub) xs
    combineFactorLists ub (concat subFactors)
  _ -> canonicalHOFactorization ub val

computeSigma :: Int -> Value -> Result Value
computeSigma ub val = case val of
  VInt n
    | n < 0     -> Left "Sigma (sum of divisors) is only defined for non-negative integers."
    | n == 0    -> Right (VInt 0)
    | n == 1    -> Right (VInt 1)
  _ -> do
    case factorizeForSigma ub val of
      Left _ -> Right (VSig val)
      Right factors | null factors -> Right (VInt 1)
      Right [(baseVal, VInt 1)] | not (isInteger baseVal) -> Right (VSig val)
      Right factors -> do
        let processFactor (p, e) = case (p, e) of
              (VInt pVal, VInt eVal)
                | pVal <= 1 -> (VInt 1, 1 :: Integer)
                | pVal == 2, eVal >= 1 ->
                    let expTerm = if eVal + 1 <= fromIntegral maxDigitBuildingPower && eVal + 1 <= 30
                                  then VInt (2 ^ (eVal + 1) - 1)
                                  else VHO [VHO [VInt 2, VInt (eVal + 1)] hoExp, VInt 1] hoSub
                    in (expTerm, 1 :: Integer)
                | otherwise ->
                    let pMinus1 = pVal - 1
                        ePlus1 = eVal + 1
                    in if ePlus1 <= 20 && pVal ^ ePlus1 < (10 :: Integer) ^ (12 :: Integer)
                       then (VInt (pVal ^ ePlus1 - 1), pMinus1)
                       else (VHO [VHO [VInt pVal, VInt ePlus1] hoExp, VInt 1] hoSub, pMinus1)
              (VInt pVal, generalE)
                | pVal <= 1 -> (VInt 1, 1 :: Integer)
                | pVal == 2 ->
                    let ePlus1 = addExp ub generalE i1
                        numTerm = VHO [VHO [VInt 2, ePlus1] hoExp, VInt 1] hoSub
                    in (numTerm, 1 :: Integer)
                | otherwise ->
                    let pMinus1 = pVal - 1
                        ePlus1 = addExp ub generalE i1
                        numTerm = VHO [VHO [VInt pVal, ePlus1] hoExp, VInt 1] hoSub
                    in (numTerm, pMinus1)
              (baseP, generalE) ->
                let numTerm = VHO [VHO [baseP, addExp ub generalE i1] hoExp, VInt 1] hoSub
                in (numTerm, 1 :: Integer)

            processed = map processFactor factors
            rawNums = map fst processed
            denoms = map snd processed
            totalDenom = product denoms

            (intNums, symNums) = partition isInteger rawNums
            intConst = product [getIntegerValue v | v <- intNums]
            g = gcd intConst totalDenom
            intConst' = intConst `div` g
            finalDenom = totalDenom `div` g

            finalNumTerms = (if intConst' > 1 || (null symNums && intConst' >= 1) then [VInt intConst'] else []) ++ symNums
            finalNum = case finalNumTerms of
              []  -> VInt 1
              [t] -> t
              ts  -> VHO ts hoMult

            resultVal = if finalDenom == 1
                        then finalNum
                        else VHO [finalNum, VInt finalDenom] hoDiv

        Right resultVal
