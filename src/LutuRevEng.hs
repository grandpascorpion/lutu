{-# LANGUAGE MagicHash #-}

module LutuRevEng ( convertValueToLutuExpr, convertValueToLutuExprWithin, shouldEvalExp, maxSafeExponent, isIntegerPow10, getPerfectPowers, canonicalFactorization, isPrime ) where

import Data.Bits
import Data.List (sort)
import Data.Maybe (isJust)
import Data.Char (toUpper, isLower, toLower, isUpper)
import qualified GHC.Integer.Logarithms as L
import GHC.Exts (Int(I#))
import qualified Data.Map as M
import qualified Data.Set as S

import LutuDefines ( ArrayNotationType(..), GeometricShape(..), Value(..), shapeLevelChar
                   , Ordinal(..)
                   , altCons, asIsVowel, hoConnVowel, powAsIsVowel, digitChars, powerChars, isConsonant, isVowel, isCVC, refCons
                   , convertToDigits
                   , getIntegerValue, isInteger, hoExp, hoMult, legionLevelVowels
                   , minEvalPower, maxDigitBuildingPower, validInitialPhonemeSet )

type PairMaybes = (Maybe String, Maybe Value)

-- Now, we may returned as optimized value as well
convertValueToLutuExpr :: Value -> PairMaybes
convertValueToLutuExpr v = convertValueToLutuExprImpl Nothing v True

-- | Reverse-engineer a Value only if the resulting Lutu expression fits within @maxLen@ characters.
convertValueToLutuExprWithin :: Int -> Value -> PairMaybes
convertValueToLutuExprWithin maxLen v =
  case convertValueToLutuExprImpl (Just maxLen) v True of
    res@(Just s, _) | length s <= maxLen -> res
    _                                    -> (Nothing, Nothing)

convertValueToLutuExprImpl :: Maybe Int -> Value -> Bool -> PairMaybes
convertValueToLutuExprImpl mBudget v perfFlag = 
  case v of
    VInt i                                                     -> if i == 0
                                                                  then (Just "fa", Nothing)
                                                                  else case (candCrit i 1 && perfFlag, findBestCand i 1) of
                                                                         (True, b@(Just _, _)) -> b
                                                                         _                     -> (Just $ fst $ convertInt False '0' False i, Nothing)
    VX                                                         -> (Just "xy", Nothing)
    VHO [VX, VInt 2] h | h == hoExp                            -> (Just "xyau", Nothing)
    VHO [VInt c, VX] h | h == hoMult, c >= 2, c <= 10          ->
      case lookup c [ (val, ch) | (ch, val) <- legionLevelVowels ] of
        Just ch -> (Just ("xy" ++ [ch]), Nothing)
        Nothing -> (Nothing, Nothing)
    -- For the time being, comment out any optimizations for legion level morphemes:
    VHO vs (VLegn isOp (VInt 1) (VInt 1))                      -> formatVLegn vs isOp (VInt 1) (VInt 1)
    VHO vs (VLegn isOp lvl cnt)                                -> formatVLegn vs isOp lvl cnt
    VSep lvls                                                  -> formatVSep lvls
    VHyperSep c count lvls                                     -> formatVHyperSep c count lvls
    VAngleSep lvls                                             -> formatVAngleSep lvls
    VCircleSep c lvls                                          -> formatVCircleSep c lvls
    VGeometricSep shp c lvls                                   -> formatVGeometricSep shp c lvls
    VSegmentSep                                                -> (Just "cya", Nothing)
    VBANOp lvl count lvls                                      -> formatVBANOp lvl count lvls
    VOrdinal ord                                               -> formatOrdinal ord
    VFGH idx base                                              -> formatVFGH idx base
    VLegn isOp lvl cnt                                         -> formatVLegnToken isOp lvl cnt
    VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham              -> (Just "jy", Nothing)
    VArNo vs arrType                                           -> formatVArNo vs arrType
    VList xs                                                   -> formatVList mBudget xs
    VHO vs ho | not (null vs), all isInteger vs, isInteger ho  -> formatVHO mBudget (map getIntegerValue vs) ho perfFlag -- different logic if it is a 10
    _                                                          -> (Nothing, Nothing)

formatVList :: Maybe Int -> [Value] -> PairMaybes
formatVList mBudget xs
  | length xs >= 3, all isInteger xs =
      let ints  = map getIntegerValue xs
          diffs = zipWith (-) (tail ints) ints
          step  = head diffs
      in if step /= 0 && all (== step) diffs
           then
             let s = head ints
                 e = last ints
                 params = if abs step == 1
                            then [VInt s, VInt e]
                            else [VInt s, VInt e, VInt (abs step)]
             in case formatTermsWithKo params of
                  Just terms ->
                    let str = joinMorphemes (terms ++ ["to", "ne"])
                        withinBudget = case mBudget of
                                         Just b  -> length str < b
                                         Nothing -> True
                    in if withinBudget
                         then (Just str, Nothing)
                         else (Nothing, Nothing)
                  Nothing -> (Nothing, Nothing)
           else (Nothing, Nothing)
  | otherwise = (Nothing, Nothing)

formatVArNo :: [Value] -> ArrayNotationType -> PairMaybes
formatVArNo vs Graham =
  case formatTermsWithKo vs of
    Just terms -> let str = joinMorphemes (terms ++ ["jy"])
                  in (Just str, Nothing)
    Nothing    -> (Nothing, Nothing)
formatVArNo vs BEAF
  | length vs >= 4, length vs <= 9, all (== head vs) vs =
      let a = head vs
          n = fromIntegral (length vs) :: Integer
      in if a == VInt n
           then case convertValueToLutuExpr a of
                  (Just aStr, _) -> (Just (joinMorphemes [aStr, "r", "my"]), Nothing)
                  _              -> (Nothing, Nothing)
           else case formatTermsWithKo [a, VInt n] of
                  Just terms -> (Just (joinMorphemes (terms ++ ["my"])), Nothing)
                  Nothing    -> (Nothing, Nothing)
formatVArNo [a, cnt, VSep [VInt 1], VInt 2] BAN
  | a == cnt
  , not (isInteger cnt && getIntegerValue cnt < 4) =
      case convertValueToLutuExpr a of
        (Just aStr, _) -> (Just (joinMorphemes [aStr, "r", "my"]), Nothing)
        _              -> (Nothing, Nothing)
formatVArNo vs _ =
  let isDimSep (VLegn False _ _)     = True
      isDimSep (VSep _)              = True
      isDimSep (VHyperSep _ _ _)     = True
      isDimSep (VAngleSep _)         = True
      isDimSep (VCircleSep _ _)      = True
      isDimSep (VGeometricSep _ _ _) = True
      isDimSep (VBANOp _ _ _)        = True
      isDimSep _                     = False
      hasSep = any isDimSep vs
      vsTrimmed = case reverse vs of
                    (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                    _                                       -> vs
      suffix = if hasSep then [] else ["by"]
  in case formatArrayTerms vsTrimmed of
       Just terms -> let str = joinMorphemes (terms ++ suffix)
                     in (Just str, Nothing)
       Nothing    -> (Nothing, Nothing)

canCapitalizeFirst :: String -> Bool
canCapitalizeFirst t =
  length t >= 2 && isLower (head t) && (S.member t validInitialPhonemeSet || t == "jy")

capitalizeFirst :: String -> String
capitalizeFirst (c:cs) = toUpper c : cs
capitalizeFirst []     = []

levelToVowel :: Integer -> Maybe Char
levelToVowel n = lookup n [ (val, ch) | (ch, val) <- legionLevelVowels ]

formatVSep :: [Value] -> PairMaybes
formatVSep [VInt 1] = (Just "hy", Nothing)
formatVSep [VInt l]
  | l >= 2 && l <= 10 =
      case levelToVowel l of
        Just v  -> (Just ("hy" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
formatVSep [VInt l1, VInt l2]
  | l1 >= 1 && l1 <= 10 && l2 >= 2 && l2 <= 10 =
      case (levelToVowel l1, levelToVowel l2) of
        (Just v1, Just v2) ->
          let v2' = if v1 == v2 then 'y' else v2
          in (Just ("hy" ++ [v1, v2']), Nothing)
        _ -> (Nothing, Nothing)
formatVSep [VInt l1, VInt l2, VInt l3]
  | l1 >= 1 && l1 <= 10 && l2 >= 1 && l2 <= 10 && l3 >= 2 && l3 <= 10 =
      case (levelToVowel l1, levelToVowel l2, levelToVowel l3) of
        (Just v1, Just v2, Just v3) ->
          let s = if v1 == v2 && v2 == v3 then [v1, 'y', v3]
                  else if v1 == v2        then [v1, 'y', v3]
                  else if v2 == v3        then [v1, v2, 'y']
                  else                         [v1, v2, v3]
          in (Just ("hy" ++ s), Nothing)
        _ -> (Nothing, Nothing)
formatVSep [VArNo inner _] =
  let isDimSep (VLegn False _ _)     = True
      isDimSep (VSep _)              = True
      isDimSep (VHyperSep _ _ _)     = True
      isDimSep (VAngleSep _)         = True
      isDimSep (VCircleSep _ _)      = True
      isDimSep (VGeometricSep _ _ _) = True
      isDimSep (VBANOp _ _ _)        = True
      isDimSep _                     = False
      innerTrimmed = case reverse inner of
                       (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                       _                                       -> inner
  in case formatArrayTerms innerTrimmed of
    Just terms ->
      let termsCap = case terms of
                       (t:ts) | canCapitalizeFirst t -> capitalizeFirst t : ts
                       _                             -> "bo" : terms
      in (Just (joinMorphemes (termsCap ++ ["hY"])), Nothing)
    Nothing    -> (Nothing, Nothing)
formatVSep [param] =
  case convertValueToLutuExpr param of
    (Just pStr, _) -> (Just (joinMorphemes [pStr, "hyY"]), Nothing)
    _              -> (Nothing, Nothing)
formatVSep params
  | length params >= 2 =
      case formatArrayTerms params of
        Just pTerms ->
          let pTermsCap = case pTerms of
                            (t:ts) | canCapitalizeFirst t -> capitalizeFirst t : ts
                            _                             -> "bo" : pTerms
          in (Just (joinMorphemes (pTermsCap ++ ["hY"])), Nothing)
        Nothing -> (Nothing, Nothing)
formatVSep _ = (Nothing, Nothing)

formatVHyperSep :: Char -> Integer -> [Value] -> PairMaybes
formatVHyperSep '\\' 1 [] = (Just "cy", Nothing)
formatVHyperSep '\\' c []
  | c >= 2 && c <= 10 =
      case levelToVowel c of
        Just v  -> (Just ("cye" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
  | c > 10 =
      case convertValueToLutuExpr (VInt c) of
        (Just s, _) -> (Just (joinMorphemes [s, "cyeY"]), Nothing)
        _           -> (Nothing, Nothing)
formatVHyperSep '/' 1 [] = (Just "cyu", Nothing)
formatVHyperSep '/' 2 [] = (Just "cyuy", Nothing)
formatVHyperSep '/' c []
  | c >= 3 && c <= 10 =
      case levelToVowel c of
        Just v  -> (Just ("cyu" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
  | c > 10 =
      case convertValueToLutuExpr (VInt c) of
        (Just s, _) -> (Just (joinMorphemes [s, "cyuY"]), Nothing)
        _           -> (Nothing, Nothing)
formatVHyperSep c 1 [VArNo inner _] | c == '\\' || c == '/' =
  let closer = if c == '\\' then "cyeY" else "cyuY"
      isDimSep (VLegn False _ _)     = True
      isDimSep (VSep _)              = True
      isDimSep (VHyperSep _ _ _)     = True
      isDimSep (VAngleSep _)         = True
      isDimSep (VCircleSep _ _)      = True
      isDimSep (VGeometricSep _ _ _) = True
      isDimSep (VBANOp _ _ _)        = True
      isDimSep _                     = False
      innerTrimmed = case reverse inner of
                       (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                       _                                       -> inner
  in case formatArrayTerms innerTrimmed of
       Just terms ->
         let termsCap = case terms of
                          (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                          _                                 -> "bo" : terms
         in (Just (joinMorphemes (termsCap ++ [closer])), Nothing)
       Nothing -> (Nothing, Nothing)
formatVHyperSep c 1 innerLvls | (c == '\\' || c == '/') && not (null innerLvls) =
  let closer = if c == '\\' then "cyeY" else "cyuY"
  in case formatArrayTerms innerLvls of
       Just terms ->
         let termsCap = case terms of
                          (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                          _                                 -> "bo" : terms
         in (Just (joinMorphemes (termsCap ++ [closer])), Nothing)
       Nothing -> (Nothing, Nothing)
formatVHyperSep _ _ _ = (Nothing, Nothing)

formatVAngleSep :: [Value] -> PairMaybes
formatVAngleSep [VArNo inner _] =
  let isDimSep (VLegn False _ _)     = True
      isDimSep (VSep _)              = True
      isDimSep (VHyperSep _ _ _)     = True
      isDimSep (VAngleSep _)         = True
      isDimSep (VCircleSep _ _)      = True
      isDimSep (VGeometricSep _ _ _) = True
      isDimSep (VBANOp _ _ _)        = True
      isDimSep _                     = False
      innerTrimmed = case reverse inner of
                       (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                       _                                       -> inner
  in case formatArrayTerms innerTrimmed of
       Just terms ->
         let termsCap = case terms of
                          (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                          _                                 -> "bo" : terms
         in (Just (joinMorphemes (termsCap ++ ["cyaY"])), Nothing)
       Nothing -> (Nothing, Nothing)
formatVAngleSep lvls =
  case formatArrayTerms lvls of
    Just terms ->
      let termsCap = case terms of
                       (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                       _                                 -> "bo" : terms
      in (Just (joinMorphemes (termsCap ++ ["cyaY"])), Nothing)
    Nothing -> (Nothing, Nothing)

formatVBANOp :: Integer -> Integer -> [Value] -> PairMaybes
formatVBANOp lvl 1 []
  | lvl > 10 =
      case convertValueToLutuExpr (VInt lvl) of
        (Just s, _) -> (Just (joinMorphemes [s, "cyY"]), Nothing)
        _           -> (Nothing, Nothing)
formatVBANOp lvl count []
  | lvl > 10 && count >= 2 && count <= 10 =
      case (convertValueToLutuExpr (VInt lvl), levelToVowel count) of
        ((Just s, _), Just vc) -> (Just (joinMorphemes [s, "cy" ++ ['Y', vc]]), Nothing)
        _                      -> (Nothing, Nothing)
formatVBANOp _ _ _ = (Nothing, Nothing)

formatVGeometricSep :: GeometricShape -> Integer -> [Value] -> PairMaybes
formatVGeometricSep shape count lvls =
  let sv = shapeLevelChar shape
  in case (count, lvls) of
       (1, []) -> (Just ("cy" ++ [sv]), Nothing)
       (c, []) | c >= 2 && c <= 10 ->
         case levelToVowel c of
           Just cv ->
             let cv' = if cv == sv then 'y' else cv
             in (Just ("cy" ++ [sv, cv']), Nothing)
           Nothing -> (Nothing, Nothing)
       (c, []) | c > 10 ->
         case convertValueToLutuExpr (VInt c) of
           (Just s, _) -> (Just (joinMorphemes [s, "cy" ++ [sv, 'Y']]), Nothing)
           _           -> (Nothing, Nothing)
       (1, [VArNo inner _]) ->
         let isDimSep (VLegn False _ _)     = True
             isDimSep (VSep _)              = True
             isDimSep (VHyperSep _ _ _)     = True
             isDimSep (VAngleSep _)         = True
             isDimSep (VCircleSep _ _)      = True
             isDimSep (VGeometricSep _ _ _) = True
             isDimSep _                     = False
             innerTrimmed = case reverse inner of
                              (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                              _                                       -> inner
         in case formatArrayTerms innerTrimmed of
              Just terms ->
                let closer = "cy" ++ [sv]
                    termsCap = case terms of
                                 (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                                 _                                 -> "bo" : terms
                in (Just (joinMorphemes (termsCap ++ [closer])), Nothing)
              Nothing -> (Nothing, Nothing)
       (1, innerLvls) ->
         case formatArrayTerms innerLvls of
           Just terms ->
             let closer = "cy" ++ [sv]
                 termsCap = case terms of
                              (t1:rest) | canCapitalizeFirst t1 -> capitalizeFirst t1 : rest
                              _                                 -> "bo" : terms
             in (Just (joinMorphemes (termsCap ++ [closer])), Nothing)
           Nothing -> (Nothing, Nothing)
       _ -> (Nothing, Nothing)

formatVCircleSep :: Integer -> [Value] -> PairMaybes
formatVCircleSep c lvls = formatVGeometricSep CircleShape c lvls

formatVLegnToken :: Bool -> Value -> Value -> PairMaybes
formatVLegnToken True lvl cnt =
  case (lvl, cnt) of
    (VInt 1, VInt 1) -> (Just "ly", Nothing)
    (VInt l, VInt 1) | l >= 2 && l <= 10 ->
      case levelToVowel l of
        Just v  -> (Just ("ly" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
    (VInt 1, VInt c) | c >= 2 && c <= 10 ->
      case levelToVowel c of
        Just v2 -> (Just ("ly" ++ ['e', v2]), Nothing)
        Nothing -> (Nothing, Nothing)
    (VInt l, VInt c) | l >= 2 && l <= 10 && c >= 2 && c <= 10 ->
      case (levelToVowel l, levelToVowel c) of
        (Just v1, Just v2) ->
          let v2' = if v1 == v2 then 'y' else v2
          in (Just ("ly" ++ [v1, v2']), Nothing)
        _ -> (Nothing, Nothing)
    (lVal, VInt 1) ->
      case convertValueToLutuExpr lVal of
        (Just lStr, _) -> (Just (joinMorphemes [lStr, "lyY"]), Nothing)
        _              -> (Nothing, Nothing)
    (lVal, VInt c) | c >= 2 && c <= 10 ->
      case (convertValueToLutuExpr lVal, levelToVowel c) of
        ((Just lStr, _), Just vc) -> (Just (joinMorphemes [lStr, "ly" ++ ['Y', vc]]), Nothing)
        _                         -> (Nothing, Nothing)
    (VInt 1, cVal) ->
      case convertValueToLutuExpr cVal of
        (Just cStr, _) -> (Just (joinMorphemes [cStr, "ly"]), Nothing)
        _              -> (Nothing, Nothing)
    (VInt l, cVal) | l >= 2 && l <= 10 ->
      case (levelToVowel l, convertValueToLutuExpr cVal) of
        (Just vl, (Just cStr, _)) -> (Just (joinMorphemes [cStr, "ly" ++ [vl]]), Nothing)
        _                         -> (Nothing, Nothing)
    (lVal, cVal) ->
      case (convertValueToLutuExpr lVal, convertValueToLutuExpr cVal) of
        ((Just lStr, _), (Just cStr, _)) ->
          case formatTermsWithKo [lVal, cVal] of
            Just paramTerms -> (Just (joinMorphemes (paramTerms ++ ["lyY"])), Nothing)
            Nothing         -> (Just (joinMorphemes [lStr, cStr, "lyY"]), Nothing)
        _ -> (Nothing, Nothing)
formatVLegnToken False lvl cnt =
  case (lvl, cnt) of
    (VInt 1, VInt 1) -> (Just "cyu", Nothing)
    (VInt 1, VInt 2) -> (Just "cyuy", Nothing)
    (VInt 1, VInt c) | c >= 3 && c <= 10 ->
      case levelToVowel c of
        Just vc -> (Just ("cyu" ++ [vc]), Nothing)
        Nothing -> (Nothing, Nothing)
    (VInt 1, cVal) ->
      case convertValueToLutuExpr cVal of
        (Just cStr, _) -> (Just (joinMorphemes [cStr, "cyuY"]), Nothing)
        _              -> (Nothing, Nothing)
    (VInt 2, VInt 1) -> (Just "cy", Nothing)
    (VInt 2, VInt c) | c >= 2 && c <= 10 ->
      case levelToVowel c of
        Just vc -> (Just ("cye" ++ [vc]), Nothing)
        Nothing -> (Nothing, Nothing)
    (VInt 2, cVal) ->
      case convertValueToLutuExpr cVal of
        (Just cStr, _) -> (Just (joinMorphemes [cStr, "cyeY"]), Nothing)
        _              -> (Nothing, Nothing)
    (VInt 3, VInt 1) -> (Just "cya", Nothing)
    (VInt l, VInt 1) | l >= 4 && l <= 10 ->
      case levelToVowel l of
        Just vl -> (Just ("hy" ++ [vl]), Nothing)
        Nothing -> (Nothing, Nothing)
    _ -> (Nothing, Nothing)

-- Comment out optimizations for legion level morphemes before we can seriously address them
formatVLegn :: [Value] -> Bool -> Value -> Value -> PairMaybes
formatVLegn vs isOp lvl cnt =
  case (formatTermsWithKo vs, formatVLegnToken isOp lvl cnt) of
    (Just terms, (Just opMorph, _)) ->
      let str = joinMorphemes (terms ++ [opMorph])
      in (Just str, Nothing)
    _ -> (Nothing, Nothing)

formatOrdinal :: Ordinal -> PairMaybes
formatOrdinal OrdOmega = (Just "gy", Nothing)
formatOrdinal OrdEpsilon0 = (Just "py", Nothing)
formatOrdinal OrdZeta0 = (Just "zy", Nothing)
formatOrdinal OrdEta0 = (Just "ty", Nothing)
formatOrdinal OrdGamma0 = (Just "sy", Nothing)
formatOrdinal (OrdPoly base pairs) =
  case formatOrdinal base of
    (Just bStr, _) ->
      let vMap = [ (val, ch) | (ch, val) <- legionLevelVowels ] ++ [(0, 'Y')]
          valToV v = lookup v vMap
          vowels = case pairs of
            [(1, 1), (0, c0)] -> case valToV c0 of Just v -> [v]; Nothing -> ""
            [(1, c1)]         -> case valToV c1 of Just v -> [v, 'Y']; Nothing -> ""
            [(1, c1), (0, c0)]-> case (valToV c1, valToV c0) of (Just v1, Just v0) -> [v1, v0]; _ -> ""
            [(2, c2), (1, c1), (0, c0)] ->
              case (valToV c2, valToV c1, valToV c0) of
                (Just v2, Just v1, Just v0) -> [v2, v1, v0]
                _ -> ""
            _ -> ""
      in if not (null vowels)
         then (Just (bStr ++ vowels), Nothing)
         else (Nothing, Nothing)
    _ -> (Nothing, Nothing)
formatOrdinal (OrdPhi args) =
  let mStrs = mapM (fst . convertValueToLutuExpr . ordToVal) args
  in case mStrs of
       Just strs -> (Just (joinMorphemes strs ++ "fY"), Nothing)
       Nothing   -> (Nothing, Nothing)
  where
    ordToVal (OrdInt n) = VInt n
    ordToVal o          = VOrdinal o
formatOrdinal _ = (Nothing, Nothing)

formatVFGH :: Value -> Value -> PairMaybes
formatVFGH idx base =
  case (fst (convertValueToLutuExpr base), idx) of
    (Just bStr, VOrdinal ord) ->
      case formatOrdinal ord of
        (Just oStr, _) -> (Just (joinMorphemes [bStr, oStr]), Nothing)
        _              -> (Nothing, Nothing)
    (Just bStr, VInt 2) -> (Just (bStr ++ "fyu"), Nothing)
    (Just bStr, VInt n) ->
      case fst (convertValueToLutuExpr (VInt n)) of
        Just nStr ->
          let cV (a:b:xs) = a : toUpper b : xs
              cV s        = s
          in (Just (bStr ++ cV nStr ++ "fy"), Nothing)
        Nothing   -> (Nothing, Nothing)
    _ -> (Nothing, Nothing)

formatArrayTerms :: [Value] -> Maybe [String]
formatArrayTerms [] = Just []
formatArrayTerms [v] =
  case convertValueToLutuExpr v of
    (Just s, _) -> Just [s]
    _           -> Nothing
formatArrayTerms (v1:v2:rest) =
  let cV (a:b:xs) | isLower a && b == 'a' = a : toUpper b : xs
      cV s                                  = s
      endsInCons s = not (null s) && isConsonant (last s)
      isLargeSep (VSep _)              = True
      isLargeSep (VHyperSep _ _ _)     = True
      isLargeSep (VAngleSep _)         = True
      isLargeSep (VCircleSep _ _)      = True
      isLargeSep (VGeometricSep _ _ _) = True
      isLargeSep VSegmentSep           = True
      isLargeSep (VBANOp _ _ _)        = True
      isLargeSep (VLegn _ l c)         = not (isInteger l && getIntegerValue l <= 10 && isInteger c && getIntegerValue c <= 10)
      isLargeSep _                     = False
  in case convertValueToLutuExpr v1 of
       (Just s1, _) ->
         case formatArrayTerms (v2:rest) of
           Just (s2:restTerms) ->
             case (v1, v2) of
               (VInt _, VInt _) | endsInCons s1 -> Just (s1 : cV s2 : restTerms)
               (VInt i1, VInt i2) | abs i1 >= 10 || abs i2 >= 10 ->
                 if not (null s1) && isVowel (last s1)
                 then Just (s1 : s2 : restTerms)
                 else Just (s1 : "ko" : s2 : restTerms)
               (VInt _, sV) | isLargeSep sV ->
                 if endsInCons s1 then Just (s1 : cV s2 : restTerms) else Just (s1 : s2 : restTerms)
               _ -> Just (s1 : s2 : restTerms)
           Just [] -> Just [s1]
           Nothing -> Nothing
       _ -> Nothing

formatTermsWithKo :: [Value] -> Maybe [String]
formatTermsWithKo [] = Just []
formatTermsWithKo [v] = case convertValueToLutuExpr v of
                          (Just s, _) -> Just [s]
                          _           -> Nothing
formatTermsWithKo (v1:v2:rest) =
  case convertValueToLutuExpr v1 of
    (Just s1, _) ->
      let sep = if needsKo v1 v2 s1 then ["ko"] else []
      in case formatTermsWithKo (v2:rest) of
           Just restTerms -> Just (s1 : sep ++ restTerms)
           Nothing        -> Nothing
    _            -> Nothing
  where
    needsKo (VInt i1) (VInt i2) s1 =
      if not (null s1) && isVowel (last s1)
      then False
      else abs i1 >= 10 || abs i2 >= 10
    needsKo _         _         _  = False

splitMorphemes :: String -> [String]
splitMorphemes [] = []
splitMorphemes (c1:c2:c3:c4:c5:rest)
  | (toLower c1 `elem` "xhcv") && (c2 == 'y' || c2 == 'Y') && isVowel c3 && isVowel c4 && isVowel c5 =
      [c1,c2,c3,c4,c5] : splitMorphemes rest
splitMorphemes (c1:c2:c3:c4:rest)
  | (toLower c1 `elem` "lxhcv") && (c2 == 'y' || c2 == 'Y') && isVowel c3 && isVowel c4 =
      [c1,c2,c3,c4] : splitMorphemes rest
splitMorphemes (c1:c2:c3:rest)
  | isConsonant c1 && isVowel c2 && isVowel c3 =
      [c1,c2,c3] : splitMorphemes rest
  | isConsonant c1 && isVowel c2 && isConsonant c3 && not (canStartWithVowel rest) =
      [c1,c2,c3] : splitMorphemes rest
splitMorphemes (c1:c2:rest)
  | isConsonant c1 && isVowel c2 =
      [c1,c2] : splitMorphemes rest
splitMorphemes (c:rest) =
  [c] : splitMorphemes rest

canStartWithVowel :: String -> Bool
canStartWithVowel (v:_) = isVowel v
canStartWithVowel _     = False

borderConsBetween :: String -> String -> Char
borderConsBetween prevM nextM
  | null prevM = '0'
  | isCVC prevM && not (isCVC nextM) = last prevM
  | otherwise = head prevM

unAlternateMorphemes :: [String] -> [String]
unAlternateMorphemes = go Nothing
  where
    go _ [] = []
    go Nothing (m:ms) = m : go (Just m) ms
    go (Just prevActual) (m:ms)
      | not (null m), isConsonant (head m), toLower (head m) == altCons =
          let bC = borderConsBetween prevActual m
              c' = if isUpper (head m) then toUpper bC else toLower bC
              mUnAlt = c' : tail m
          in mUnAlt : go (Just m) ms
      | otherwise = m : go (Just m) ms

joinMorphemes :: [String] -> String
joinMorphemes xs =
  let flatRaw = concatMap (unAlternateMorphemes . splitMorphemes) xs
  in case flatRaw of
       []     -> ""
       (m:ms) -> m ++ go m ms
  where
    go _ [] = ""
    go prevM (m:ms)
      | not (null m), isConsonant (head m), toLower (head m) == toLower (borderConsBetween prevM m) =
          let c' = if isUpper (head m) then toUpper altCons else altCons
              m' = c' : tail m
          in m' ++ go m' ms
      | otherwise =
          m ++ go m ms

candCrit :: Integer -> Integer -> Bool
candCrit b e = if e == 1
               then b == 10 || b >= 100 
               else if e > 1
                    then if b >= 10 
                         then True
                         else case b of
                                2 -> e > 6
                                3 -> e > 4
                                4 -> e > 3
                                _ -> e > 2
                    else error $ "In candCrit, illegal exponent = " ++ show e ++ " encountered.  It must be > 0"

formatVHO :: Maybe Int -> [Integer] -> Value -> Bool -> PairMaybes
formatVHO mBudget ints ho pf = case () of
                       _ | ints == [3, 3], ho == VInt 6 -> (Just "sajy", Nothing)
                         | Just maxLen <- mBudget, not (null (drop maxLen ints)) -> (Nothing, Nothing)
                         | not (li >= 2 && pf)      -> aug ints pf
                         | not hI || hV < 3         -> (Nothing, Nothing)
                         | cC, li == 2, ho == hoExp -> best 
                         | cC, ho == hoExp          -> case bv of  
                                                         Just (VInt i)                             -> aug (is ++ [i]) True
                                                         Just (VHO xs h) | length xs == 2, h == ho -> aug (is ++ (map getIntegerValue xs)) True
                                                         _                                         -> aug ints False
                         | otherwise                -> aug ints False
                       where (li, intsR)  = (length ints, reverse ints)
                             (e, b, isR)  = (head intsR, head $ tail intsR, drop 2 intsR)
                             (is, cC)     = (reverse isR, candCrit b e)
                             best@(_, bv) = findBestCand b e
                             (hI, hV)     = (isInteger ho, getIntegerValue ho)
                             aug ints' vF = case intercom mBudget ints' '0' False hV of
                                              Just (s, _) -> (Just s, if vF then Just (VHO (map VInt ints') ho) else Nothing)
                                              Nothing     -> (Nothing, Nothing)

-- Move to LutuDefines? ZZZ
hyM :: String
hyM = "ca"

hyMCon :: Char
hyMCon = head hyM

consumeBudget :: Maybe Int -> Int -> Maybe (Maybe Int)
consumeBudget Nothing  _ = Just Nothing
consumeBudget (Just b) n =
  let rem' = b - n
  in if rem' < 0 then Nothing else Just (Just rem')

intercom :: Maybe Int -> [Integer] -> Char -> Bool -> Integer -> Maybe (String, Char)
intercom mBudget ints lCon' lEC' h =
  fst <$> icImpl mBudget ints lCon' lEC' [] -- "previous" was zero, is this ok?
  where expFl = h == 3
        gt2 = not (null (drop 2 ints))
        is2Dgts x = x > 10 && x < 100 -- 10 is a special case
        simFl = length ints == 2 && (is2Dgts $ last ints) && not expFl -- or length int > 2 and the middle entries are length 2 and the last has an even number of digits
        icImpl :: Maybe Int -> [Integer] -> Char -> Bool -> [Integer] -> Maybe ((String, Char), [Integer])
        icImpl mRem (x:y:ys) lCon lEC iL = case () of
                                         _ | expFl, x == 10, null ys ->
                                               let (s10, lcn10) = convertInt True lCon False y
                                               in do
                                                 _ <- consumeBudget mRem (length s10)
                                                 pure ((s10, lcn10), iL) -- format the last as a power of 10
                                           | expFl, null ys, let lenY = length (show y) in even lenY && lenY >= 4 ->
                                               let delim = if mEC then "ko" else "k"
                                                   (sY, lcnY) = convertInt False 'k' False y
                                                   resStr = s ++ delim ++ sY
                                               in do
                                                 _ <- consumeBudget mRem (length resStr)
                                                 pure ((resStr, lcnY), y:iLN)
                                           | otherwise ->
                                               let headStr = if not (isMidRef && length s == 2) && lEC && hS /= refCons && (gt2 || expFl)
                                                             then s'
                                                             else s
                                               in do
                                                 mRem' <- consumeBudget mRem (length headStr)
                                                 ((rest, nC), iLF) <- icImpl mRem' (y:ys) lcN mEC iLN -- ZZZ Obs: (if koCrit then kMCon else lcN) mEC iLN
                                                 pure ((headStr ++ rest, nC), iLF)
                                       where (isMidRef, (s, lcN), iLN) = convertIntPlusWithRef False False lCon False x iL
                                             (mEC, hS)                 = (isConsonant $ last s {- triggers capitalization -}, head s)
                                             s'                        = cV s
        icImpl mRem xs       lCon lEC iL = if null xs
                                      then error $ "Logic Error in convertValueToLutuExpr intercom function."
                                      else
                                        let (outPair, iOut) = case () of
                                              _ | expFl, mEC, is2D                         -> ((s',               midCon), iLN) -- only works for two digit numbers
                                                | lEC, expFl, hS /= refCons                -> ((s',               midCon), iLN)
                                                | lEC || lCon == refCons, expFl, mEC       -> ((uS,               midCon), iLN) -- need to create inner expression
                                                | lEC, not expFl, x < 10, h < 10           -> ((sHyp,             hylCon), iLF) -- panlYm-style optimization
                                                | lEC, not expFl, not mEC, h < 10, not isLastPow10 -> ((s' ++ [hylCon], hylCon), iLF) -- Fix for manmAntan = 56 ^^^^ 563
                                                | lEC, not expFl                           -> ((s' ++ hyS,        hylCon), iLF)
                                                -- | lEC, not expFl, not noKo                -> ((kM ++ sMT ++ hyS, hylCon), iLF) 
                                                | not expFl                                -> ((s ++ hyS,         hylCon), iLF)
                                                | otherwise                                -> ((s,                midCon), iLN)
                                        in do
                                          _ <- consumeBudget mRem (length (fst outPair))
                                          pure (outPair, iOut)
                                      where (x, hS)              = (head xs, head s)
                                            allow10Ref           = not expFl && h < 10
                                            (isLastRef, (s, midCon), iLN) = convertIntPlusWithRef allow10Ref False mlCon expFl x iL -- ZZZ? if last, only upper 'a' if h == hoExp
                                            sHyp                 = (midCon:hoConnVowel) ++ [hylCon]
                                            mlCon                = lCon -- if lEC && not expFl then kMCon else lCon -- ZZZ resolve this
                                            (mEC, s')            = (isConsonant $ last s, if isLastRef && length s == 2 then s else cV s)
                                            ((hyS, hylCon), iLF) = icfHO h ints midCon mEC (x:iL) simFl isLastRef
                                            uS                   = uV s
                                            is2D                 = is2Dgts x
                                            isLastPow10          = not isLastRef && isJust (isIntegerPow10 x)

        cV s@(a:b:xs)               = if simFl || b == 'u' then s else (a:(toUpper b):xs) -- capitalize the vowel; never capitalize 'u' (powAsIsVowel)
        cV s                        = error $ "Logic error in intercom function: cV.  String should have at least 2 chars: " ++ s
        uV (a:xs)                   = ((toUpper a):xs) -- capitalize the first char
        uV s                        = error $ "Logic error in intercom function: uV.  String should have at least 2 chars: " ++ s

-- Variable mnemonics/legend
-- *S   -> refers to a string rep
-- *EC  -> bool: does this value end in a consonant?
-- *M*  -> refers to a morpheme
-- m*   -> refers to middle / interMediate value
-- hy*  -> refers to a hyperoperation rep
-- *Con -> last consonant in rep
-- l*   -> previous value
-- i*   -> integers
-- *L*  -> list
-- *N   -> "new" or now
-- *F   -> future
-- h*   -> head

-- This could probably be simplified 
icfHO :: Integer -> [Integer] -> Char -> Bool -> [Integer] -> Bool -> Bool -> ((String, Char), [Integer])
icfHO h ints lCon lEC iL simFl lstIsRef = (case (h < 10, hyEC,  lstI < 10, lEC) of 
                                    (True,     _,     True,    _)     -> ([hylCon],             hylCon) -- m,        e.g. malam =        5 ^^^ 8   ZZZ Good
                                    (True,     _,     False,   True)  -> if length ints == 2 && not isLstPow10
                                                                         then (hyS ++ [hyMCon],  hyMCon) -- vac,      e.g. malamvac       5 ^^^ 85  Because of manlanvac
                                                                         else (hyS' ++ [hyMCon], hyMCon) -- nAc/vAc,  e.g. natbAnsAfmarujampAlnAc, mavalamvAc, malumvAc
                                    (True,     _,     False,   False) -> if isLstPow10
                                                                         then (hyS ++ [hyMCon],  hyMCon) -- mac,      e.g. samlumac (pow10 leaves PowerCombining)
                                                                         else ([hylCon],         hylCon) -- m,        e.g. malamvam:      5 ^^^ 855      ZZZ Good
 
                                    (False,    True,  True,    _)     -> (hyS ++ hyM,           hyMCon) -- manca,    e.g. malamanca:     5 (HO: 56) 8   ZZZ Good
                                    (False,    False, True,    _)     -> (hyS ++ [hyMCon],      hyMCon) -- manvac,   e.g. malamanvac:    5 (HO: 566) 8   ZZZ Good
                                    (False,    True,  False,   True)  -> (hyS' ++ hyM,          hyMCon) -- manca,    e.g. malAmvAnca:  5 (HO: 56) 85  ZZZ Good
                                    (False,    True,  False,   False) -> (hyS ++ hyM,           hyMCon) -- manca,    e.g. malamvamanca:  5 (HO: 56) 855 ZZZ Good
                                    (False,    False, False,   True)  -> (hyS' ++ [hyMCon],     hyMCon) -- manvac,   e.g. malamvAnvac: 5 (HO: 566) 85  ZZZ Good
                                    (False,    False, False,   False) -> (hyS ++ [hyMCon],      hyMCon) -- manca,    e.g. malamvamanvac: 5 (HO: 566) 855 ZZZ Good
                                 , iL')
                                 where lcForHO              = lCon -- ZZZ if lEC && not (h < 10 && length ints == 2) && not nK then kMCon else lCon
                                       ((hyS, hylCon), iL') = convertIntPlus False lcForHO False h iL
                                       (lstI, hyEC)         = (last ints, isConsonant $ last hyS)
                                       isLstPow10           = not lstIsRef && isJust (isIntegerPow10 lstI)
                                       hyS'                 = cV hyS
                                       cV s@(a:b:xs)        = if simFl || b == 'u' then s else (a:(toUpper b):xs) -- capitalize the vowel
                                       cV s                 = error $ "Logic error in intercom function: cV.  String should have at least 2 chars: " ++ s

convertIntPlus :: Bool -> Char -> Bool -> Integer -> [Integer] -> ((String, Char), [Integer])
convertIntPlus pFlg lc lCap n iL = let (_, res, iL') = convertIntPlusWithRef False pFlg lc lCap n iL
                                   in (res, iL')

convertIntPlusWithRef :: Bool -> Bool -> Char -> Bool -> Integer -> [Integer] -> (Bool, (String, Char), [Integer])
convertIntPlusWithRef allow10Ref pFlg lc lCap n iL = case () of
                                     _ | not pFlg, not (null iL), refIdx > 0, length crm > 0  -> (True, (crm, lcr), iL)
                                       | otherwise                                            -> (False, convertInt pFlg lc lCap n, (n:iL)) 
                                   where refIdx       = matchInt' allow10Ref n iL 1
                                         refMorpheme  = [refCons, case refIdx of -- expand this to be more general -- MOve this elsewhere
                                                                    1 -> 'a' -- don't add it
                                                                    2 -> 'u'
                                                                    3 -> 'e'
                                                                    _ -> 'o' -- 4 or greater requires a qualification -- ZZZ what about nested referrals (not really a consideration)
                                                        ]
                                         (crm, lcr)   = if refIdx < 4
                                                        then if lc == refCons
                                                             then ( ('v':tail refMorpheme), 'v') 
                                                             else ( refMorpheme,            head refMorpheme)
                                                        else ( if stringLengthOfNumber n < length refRep
                                                               then ""
                                                               else refRep    
                                                             , head refMorpheme)
                                                        where refRep = (fst $ convertInt pFlg lc lCap refIdx) ++ refMorpheme

stringLengthOfNumber :: Integer -> Int
stringLengthOfNumber x = if mod nd 2 == 0
                         then 2 + 3 * (div nd 2)
                         else 2 + 3 * (div (nd-1) 2)
                         where nd            = numDigits x 0
                               numDigits n c = if n < 10 
                                               then c
                                               else numDigits (div n 10) (c + 1)
                         
                                                                         
matchInt' :: Bool -> Integer -> [Integer] -> Integer -> Integer
matchInt' allow10Ref n (n':ns) refIdx = case () of
                              _ | n == 10 && allow10Ref && refIdx == 1 && n == n' -> refIdx
                                | n <= 10   -> 0
                                | n == n'   -> refIdx -- but don't use it <= 10 
                                | n /= n'   -> matchInt' allow10Ref n ns (refIdx + 1)
                                | otherwise -> matchInt' allow10Ref n ns refIdx
matchInt' _ _ _       _      = 0                                                  

-- I don't think I need to do the power of 10 check anymore which allow me to remove a lot of this code (good as it is) ZZZ
-- This is also works for a power of 10
convertInt :: Bool -> Char -> Bool -> Integer -> (String, Char)
convertInt pFlg lcon lCap n = case isIntegerPow10 n of
  Just p | p < 10, not pFlg -> let c = powChar p lcon in (c:powAsIsVowel, c)
  Just p | p < 10           -> let c = powChar p pCon in ((pCon:powAsIsVowel) ++ (c:powAsIsVowel), c)
  Just p                    -> let (r, fc) = convertInt True pCon lCap p in ((pCon:powAsIsVowel) ++ r, fc)
  _                         -> fmt dgls pFlg lcon 0
  where
    pCon             = powChar (1 :: Int) lcon
    dgls             = convertToDigits n
    fmt :: [Int] -> Bool -> Char -> Integer -> (String, Char)
    fmt []     _ c _ = ([], c)
    fmt (d:ds) p c i = let cons             = if dc == c then altCons else dc
                           dc               = if p then powerChars !! (d - 1) else digitChars !! d
                           (rest, lastCons) = fmt ds False cons (i + 1)
                       in ((cons:getVowelByIdx i) ++ rest, lastCons)
    powChar p lCon   = if c == lCon then altCons else c
                       where c = powerChars !! ((fromIntegral p) - 1)
    getVowelByIdx i  = case mod i 2 of
                         0 | pFlg, i == 0 -> powAsIsVowel
                           | otherwise    -> asIsVowel
                         _                -> ""

perfectPowerCutoff :: Integer
perfectPowerCutoff = 10 ^ minEvalPower 

isIntegerPow10 :: Integer -> Maybe Integer
isIntegerPow10 n = case () of
                     _ | n == 10                -> Just 1
                       | n > perfectPowerCutoff -> getPow10 n
                       | otherwise              -> case M.lookup n perfectPowers of
                                                     Just (b, e) | b == 10 -> Just e
                                                     _                     -> Nothing

getPow10 :: Integer -> Maybe Integer
getPow10 n = g' n 0
             where g' v c = case () of
                              _ | v == 1        -> Just c
                                | mod v 10 /= 0 -> Nothing
                                | otherwise     -> g' (div v 10) (c + 1)

findBestCand :: Integer -> Integer -> PairMaybes
findBestCand b e = if b < 100 && e == 1
                   then convHelp b e
                   else case length cands of
                          0 -> convHelp b e
                          _ -> findBestImpl cands (Nothing, Nothing)
                   where cands = genCands b e

findBestImpl :: [(Integer, Integer)] -> PairMaybes -> PairMaybes
findBestImpl ((b,e):cs) p@(mS, _) = if b == 10 
                                    then p' 
                                    else findBestImpl cs mp
                                    where p'@(n, _) = convHelp b e
                                          mp        = case (mS, n) of
                                                        (Nothing, Just _)  -> p'
                                                        (Just o', Just n') -> if length n' < length o' then p' else p
                                                        _                  -> p

findBestImpl _          p         = p 

genCands :: Integer -> Integer -> [(Integer, Integer)]
genCands b e = map (\pf -> (b' ^ pf, div e'' pf)) (takeWhile (\pf -> shouldEvalExpInts maxDigitBuildingPower b' pf) (generateFactors e''))
               -- ZZZ  map (\pf -> (b' ^ pf, div e'' pf)) (generateFactors e'')
               where (b', e') = head $ getPerfectPowers b -- ZZZ optimze this:
                     e''      = (e * fromIntegral e') :: Integer

convHelp :: Integer -> Integer -> PairMaybes
convHelp b e = if b == 10
               then (Just $ fst $ convertInt True '0' False e, Just expr)
               else if e == 1
                    then (Just $ fst $ convertInt False '0' False b, Just $ VInt b)
                    else (fst $ convertValueToLutuExprImpl Nothing expr False, Just expr)
               where expr = VHO [VInt b, VInt e] hoExp

perfectPowers :: M.Map Integer (Integer, Integer)
perfectPowers = createPerfectPowersMap perfectPowerCutoff

createPerfectPowersMap :: Integer -> M.Map Integer (Integer, Integer)
createPerfectPowersMap nSq = M.fromList $ concatMap genPowers [n, n-1..2]
                             where n              = floor (sqrt (fromIntegral nSq) :: Double) :: Integer
                                   genPowers :: Integer -> [(Integer, (Integer, Integer))] 
                                   genPowers base = let powers = takeWhile (<= n*n) $ iterate (* base) (base*base)
                                                        exponents :: [Integer]
                                                        exponents = [2..]
                                                    in zipWith (\power e -> (power, (base, e))) powers exponents

-- | Miller-Rabin probabilistic primality test
isPrime :: Integer -> Bool
isPrime n
  | n < 2     = False
  | n == 2    = True
  | n == 3    = True
  | even n    = False
  | otherwise =
      let (d, s) = decompose (n - 1) 0
          bases  = takeWhile (< n) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
      in all (millerRabinTest n d s) bases
  where
    decompose m s
      | even m    = decompose (m `div` 2) (s + 1)
      | otherwise = (m, s)

millerRabinTest :: Integer -> Integer -> Int -> Integer -> Bool
millerRabinTest n d s a =
  let x = powMod a d n
  in if x == 1 || x == n - 1
     then True
     else checkLoop (s - 1) (powMod x 2 n)
  where
    checkLoop 0 _ = False
    checkLoop r x
      | x == n - 1 = True
      | otherwise  = checkLoop (r - 1) (powMod x 2 n)

powMod :: Integer -> Integer -> Integer -> Integer
powMod b e m = go 1 (b `mod` m) e
  where
    go acc _ 0 = acc
    go acc base ex
      | odd ex    = go ((acc * base) `mod` m) ((base * base) `mod` m) (ex `div` 2)
      | otherwise = go acc ((base * base) `mod` m) (ex `div` 2)

canonicalFactorization :: Integer -> [(Integer, Int)]
canonicalFactorization x
  | x <= 1    = []
  | otherwise = M.toAscList $ factorMap x
  where
    -- Factor out small primes via 6k+/-1 trial division up to 1000, then Pollard's rho
    factorMap :: Integer -> M.Map Integer Int
    factorMap n0
      | isPrime n0 = M.singleton n0 1
      | otherwise  =
          let (c2, n1) = stripFactor n0 2
              (c3, n2) = stripFactor n1 3
              m0       = M.fromList $ [(2, c2) | c2 > 0] ++ [(3, c3) | c3 > 0]
          in if n2 > 1 && isPrime n2
             then M.insertWith (+) n2 1 m0
             else trialLoop n2 5 2 m0

    trialLoop :: Integer -> Integer -> Integer -> M.Map Integer Int -> M.Map Integer Int
    trialLoop 1 _ _ acc = acc
    trialLoop n d step acc
      | d * d > n   = M.insertWith (+) n 1 acc
      | d > 1000    = M.unionWith (+) acc (factorLarge n)
      | mod n d == 0 =
          let (cnt, newN) = stripFactor n d
              acc'        = M.insertWith (+) d cnt acc
          in if newN > 1 && isPrime newN
             then M.insertWith (+) newN 1 acc'
             else trialLoop newN (d + step) (6 - step) acc'
      | otherwise   = trialLoop n (d + step) (6 - step) acc

    factorLarge :: Integer -> M.Map Integer Int
    factorLarge 1 = M.empty
    factorLarge n
      | isPrime n = M.singleton n 1
      | otherwise =
          let f = pollardRho n
          in M.unionWith (+) (factorLarge f) (factorLarge (div n f))

    stripFactor :: Integer -> Integer -> (Int, Integer)
    stripFactor n d = go n 0
      where
        go v cnt
          | mod v d == 0 = go (div v d) (cnt + 1)
          | otherwise    = (cnt, v)

    pollardRho :: Integer -> Integer
    pollardRho rhoN
      | even rhoN = 2
      | otherwise = tryConst 1
      where
        tryConst c = loop 2 2 1 c
        loop rx ry 1 c =
          let rx' = (rx * rx + c) `mod` rhoN
              ry1 = (ry * ry + c) `mod` rhoN
              ry' = (ry1 * ry1 + c) `mod` rhoN
              rd' = gcd (abs (rx' - ry')) rhoN
          in loop rx' ry' rd' c
        loop _ _ rd c
          | rd == rhoN = tryConst (c + 1)
          | otherwise  = rd

-- Generate proper factors (excluding 1 and n itself)
generateFactors :: Integer -> [Integer]
generateFactors n | n <= 1    = []  
                  | otherwise = sort $ foldl multiplyFactors [1] (canonicalFactorization n)
                  where multiplyFactors acc (p, e) = [factor * (p ^ i) | i <- [0..e], factor <- acc]

{-
cartesianProductUniqueSimple :: (Num a, Ord a) => [a] -> [a] -> [a]
cartesianProductUniqueSimple xs ys = sort (nub [x * y | x <- xs, y <- ys]) 
-}

getPerfectPowers :: Integer -> [(Integer, Int)]
getPerfectPowers n | n == 1    = []
                   | n < 4     = [(n, 1)]
                   | otherwise = (reverse [ (r, k) | k <- [2 .. integerLog2 n] 
                                 , let r = integerKthRoot k
                                 , r > 1
                                 , r ^ k == n
                                 ]) ++ [(n, 1)] -- ZZZ: Optimize this
                                 where integerLog2 :: Integer -> Int
                                       integerLog2 x | x <= 0    = error "integerLog2: non-positive"
                                                     | otherwise = I# (L.integerLog2# x)

                                       -- floor(n^(1/k))
                                       integerKthRoot :: Int -> Integer
                                       integerKthRoot k | n < 2     = n
                                                        | otherwise = search 1 upper
                                                                      where upper = shiftL 1 (quot (integerLog2 n + k) k)
                                                                            search !lo !hi | lo > hi   = hi
                                                                                           | otherwise = let mid = quot (lo + hi) 2
                                                                                                             p   = mid ^ k
                                                                                                         in case compare p n of
                                                                                                               EQ -> mid
                                                                                                               LT -> search (mid + 1) hi
                                                                                                               GT -> search lo (mid - 1)

maxSafeExponent :: Int -> Integer
maxSafeExponent upb = floor ((fromIntegral upb / logBase 10.0 2.0) :: Double)

shouldEvalExpInts :: Int -> Integer -> Integer -> Bool                  
shouldEvalExpInts upb b e = shouldEvalExp upb (VInt b) (VInt e)
                                    
shouldEvalExp :: Int -> Value -> Value -> Bool                          
shouldEvalExp upb (VInt a) (VInt b) 
  | b > (maxSafeExponent upb) = False
  | otherwise                 = ((fromIntegral b * logBase 10.0 (fromIntegral a)) :: Double) <= fromIntegral upb
shouldEvalExp _ _ _           = False 
