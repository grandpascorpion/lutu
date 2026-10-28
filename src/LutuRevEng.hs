{-# LANGUAGE MagicHash #-}

module LutuRevEng ( convertValueToLutuExpr, shouldEvalExp, maxSafeExponent, isIntegerPow10, getPerfectPowers, canonicalFactorization, isPrime ) where

import Data.Bits
import Data.List (sort)
import Data.Char (toUpper, isLower, toLower, isUpper)
import qualified GHC.Integer.Logarithms as L
import GHC.Exts (Int(I#))
import qualified Data.Map as M
import qualified Data.Set as S

import LutuDefines ( ArrayNotationType(..), Value(..)
                   , altCons, asIsVowel, hoConnVowel, powAsIsVowel, digitChars, powerChars, isConsonant, isVowel, isCVC, refCons
                   , convertToDigits
                   , getIntegerValue, isInteger, hoExp, hoMult, legionLevelVowels
                   , minEvalPower, maxDigitBuildingPower, validInitialPhonemeSet )

type PairMaybes = (Maybe String, Maybe Value)

-- Now, we may returned as optimized value as well
convertValueToLutuExpr :: Value -> PairMaybes
convertValueToLutuExpr v = convertValueToLutuExprImpl v True 

convertValueToLutuExprImpl :: Value -> Bool -> PairMaybes
convertValueToLutuExprImpl v perfFlag = 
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
    VHyperSep c count                                          -> formatVHyperSep c count
    VAngleSep lvls                                             -> formatVAngleSep lvls
    VLegn isOp lvl cnt                                         -> formatVLegnToken isOp lvl cnt
    VArNo [VInt 3, VInt 3, VInt 4, VInt 64] Graham              -> (Just "jy", Nothing)
    VArNo vs arrType                                           -> formatVArNo vs arrType
    VHO vs ho | not (null vs), all isInteger vs, isInteger ho  -> formatVHO (map getIntegerValue vs) ho perfFlag -- different logic if it is a 10
    _                                                          -> (Nothing, Nothing)

formatVArNo :: [Value] -> ArrayNotationType -> PairMaybes
formatVArNo vs Graham =
  case formatTermsWithKo vs of
    Just terms -> let str = joinMorphemes terms ++ "jy"
                  in (Just str, Nothing)
    Nothing    -> (Nothing, Nothing)
formatVArNo vs _ =
  let isDimSep (VLegn False _ _) = True
      isDimSep (VSep _)          = True
      isDimSep (VHyperSep _ _)   = True
      isDimSep (VAngleSep _)     = True
      isDimSep _                 = False
      hasSep = any isDimSep vs
      vsTrimmed = case reverse vs of
                    (VInt 2 : sep : restRev) | isDimSep sep -> reverse (sep : restRev)
                    _                                       -> vs
      suffix = if hasSep then "" else "by"
  in case formatArrayTerms vsTrimmed of
       Just terms -> let str = joinMorphemes terms ++ suffix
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
  let isDimSep (VLegn False _ _) = True
      isDimSep (VSep _)          = True
      isDimSep (VHyperSep _ _)   = True
      isDimSep (VAngleSep _)     = True
      isDimSep _                 = False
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

formatVHyperSep :: Char -> Integer -> PairMaybes
formatVHyperSep '\\' 1 = (Just "gYe", Nothing)
formatVHyperSep '\\' 2 = (Just "gYu", Nothing)
formatVHyperSep '\\' 3 = (Just "gYa", Nothing)
formatVHyperSep '\\' c
  | c >= 4 && c <= 10 =
      case levelToVowel c of
        Just v  -> (Just ("gY" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
  | c > 10 =
      case convertValueToLutuExpr (VInt c) of
        (Just s, _) -> (Just (joinMorphemes [s, "gYy"]), Nothing)
        _           -> (Nothing, Nothing)
formatVHyperSep '/' 1 = (Just "hYe", Nothing)
formatVHyperSep '/' 2 = (Just "hYu", Nothing)
formatVHyperSep '/' 3 = (Just "hYa", Nothing)
formatVHyperSep '/' c
  | c >= 4 && c <= 10 =
      case levelToVowel c of
        Just v  -> (Just ("hY" ++ [v]), Nothing)
        Nothing -> (Nothing, Nothing)
  | c > 10 =
      case convertValueToLutuExpr (VInt c) of
        (Just s, _) -> (Just (joinMorphemes [s, "hYy"]), Nothing)
        _           -> (Nothing, Nothing)
formatVHyperSep _ _ = (Nothing, Nothing)

formatVAngleSep :: [Value] -> PairMaybes
formatVAngleSep lvls =
  case formatArrayTerms lvls of
    Just terms ->
      let innerStr = joinMorphemes terms
      in case terms of
           (t1:rest) | canCapitalizeFirst t1 ->
             (Just (capitalizeFirst t1 ++ joinMorphemes rest ++ "gY"), Nothing)
           _ ->
             (Just ("bo" ++ innerStr ++ "gY"), Nothing)
    Nothing -> (Nothing, Nothing)

formatVLegnToken :: Bool -> Value -> Value -> PairMaybes
formatVLegnToken isOp lvl cnt =
  let p = if isOp then "ly" else "dy"
      q = if isOp then "ny" else "ry"
  in case (lvl, cnt) of
       (VInt 1, VInt 1) -> (Just p, Nothing)
       (VInt l, VInt 1) | l >= 2 && l <= 10 ->
         case levelToVowel l of
           Just v  -> (Just (p ++ [v]), Nothing)
           Nothing -> (Nothing, Nothing)
       (VInt 1, VInt c) | c >= 2 && c <= 10 ->
         case levelToVowel c of
           Just v2 -> (Just (p ++ ['e', v2]), Nothing)
           Nothing -> (Nothing, Nothing)
       (VInt l, VInt c) | l >= 2 && l <= 10 && c >= 2 && c <= 10 ->
         case (levelToVowel l, levelToVowel c) of
           (Just v1, Just v2) ->
             let v2' = if v1 == v2 then 'y' else v2
             in (Just (p ++ [v1, v2']), Nothing)
           _ -> (Nothing, Nothing)
       (lVal, VInt 1) ->
         case convertValueToLutuExpr lVal of
           (Just lStr, _) -> (Just (joinMorphemes [lStr, p ++ "Y"]), Nothing)
           _              -> (Nothing, Nothing)
       (lVal, VInt c) | c >= 2 && c <= 10 ->
         case (convertValueToLutuExpr lVal, levelToVowel c) of
           ((Just lStr, _), Just vc) -> (Just (joinMorphemes [lStr, p ++ ['Y', vc]]), Nothing)
           _                         -> (Nothing, Nothing)
       (VInt 1, cVal) ->
         case convertValueToLutuExpr cVal of
           (Just cStr, _) -> (Just (joinMorphemes [cStr, q]), Nothing)
           _              -> (Nothing, Nothing)
       (VInt l, cVal) | l >= 2 && l <= 10 ->
         case (levelToVowel l, convertValueToLutuExpr cVal) of
           (Just vl, (Just cStr, _)) -> (Just (joinMorphemes [cStr, q ++ [vl]]), Nothing)
           _                         -> (Nothing, Nothing)
       (lVal, cVal) ->
         case (convertValueToLutuExpr lVal, convertValueToLutuExpr cVal) of
           ((Just lStr, _), (Just cStr, _)) ->
             case formatTermsWithKo [lVal, cVal] of
               Just paramTerms -> (Just (joinMorphemes (paramTerms ++ [q ++ "Y"])), Nothing)
               Nothing         -> (Just (joinMorphemes [lStr, cStr, q ++ "Y"]), Nothing)
           _ -> (Nothing, Nothing)

-- Comment out optimizations for legion level morphemes before we can seriously address them
formatVLegn :: [Value] -> Bool -> Value -> Value -> PairMaybes
formatVLegn vs isOp lvl cnt =
  case (formatTermsWithKo vs, formatVLegnToken isOp lvl cnt) of
    (Just terms, (Just opMorph, _)) ->
      let str = joinMorphemes (terms ++ [opMorph])
      in (Just str, Nothing)
    _ -> (Nothing, Nothing)

formatArrayTerms :: [Value] -> Maybe [String]
formatArrayTerms [] = Just []
formatArrayTerms [v] =
  case convertValueToLutuExpr v of
    (Just s, _) -> Just [s]
    _           -> Nothing
formatArrayTerms (v1:v2:rest) =
  let cV (a:b:xs) = a : toUpper b : xs
      cV s        = s
      endsInCons s = not (null s) && isConsonant (last s)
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
               (VInt _, VSep _) ->
                 if endsInCons s1 then Just (s1 : cV s2 : restTerms) else Just (s1 : s2 : restTerms)
               (VInt _, VHyperSep _ _) ->
                 if endsInCons s1 then Just (s1 : cV s2 : restTerms) else Just (s1 : s2 : restTerms)
               (VInt _, VAngleSep _) ->
                 if endsInCons s1 then Just (s1 : cV s2 : restTerms) else Just (s1 : s2 : restTerms)
               (VInt _, VLegn _ l c) | not (isInteger l && getIntegerValue l <= 10 && isInteger c && getIntegerValue c <= 10) ->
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

joinMorphemes :: [String] -> String
joinMorphemes [] = ""
joinMorphemes (x:xs) = x ++ go (borderCons x) xs
  where
    borderCons s = case filter isConsonant s of
                     [] -> '0'
                     cs -> if isCVC s then last cs else head cs
    go _ [] = ""
    go prevC (m:ms)
      | not (null m), isConsonant (head m), toLower (head m) == toLower prevC =
          let c' = if isUpper (head m) then toUpper altCons else altCons
              m' = c' : tail m
          in m' ++ go (borderCons m') ms
      | otherwise =
          m ++ go (borderCons m) ms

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

formatVHO :: [Integer] -> Value -> Bool -> PairMaybes
formatVHO ints ho pf = case () of
                       _ | ints == [3, 3], ho == VInt 6 -> (Just "sajy", Nothing)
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
                             aug ints' vF = (Just $ fst $ intercom ints' '0' False hV, if vF then Just (VHO (map VInt ints') ho) else Nothing)

-- Move to LutuDefines? ZZZ
hyM :: String
hyM = "ca"

hyMCon :: Char
hyMCon = head hyM

intercom :: [Integer] -> Char -> Bool -> Integer -> (String, Char)
intercom ints lCon' lEC' h = 
  fst $ icImpl ints lCon' lEC' [] -- "previous" was zero, is this ok?
  where expFl = h == 3
        is2Dgts x = x > 10 && x < 100 -- 10 is a special case
        simFl = length ints == 2 && (is2Dgts $ last ints) && not expFl -- or length int > 2 and the middle entries are length 2 and the last has an even number of digits
        icImpl :: [Integer] -> Char -> Bool -> [Integer] -> ((String, Char), [Integer])
        icImpl (x:y:ys) lCon lEC iL = case () of
                                         _ | expFl, x == 10, null ys    -> (convertInt True lCon False y, iL) -- format the last as a power of 10
                                           | lEC, length ints > 2       -> ((s' ++ rest,        nC),      iLF)
                                           | lEC, expFl, hS /= refCons  -> ((s' ++ rest,        nC),      iLF)
                                           | otherwise                  -> ((s ++ rest,         nC),      iLF)
                                       where ((rest, nC), iLF)  = icImpl (y:ys) lcN mEC iLN -- ZZZ Obs: (if koCrit then kMCon else lcN) mEC iLN
                                             ((s, lcN), iLN)    = convertIntPlus False lCon False x iL
                                             (mEC, hS)          = (isConsonant $ last s {- triggers capitalization -}, head s)
                                             s'                 = cV s
        icImpl xs       lCon lEC iL = if null xs
                                      then error $ "Logic Error in convertValueToLutuExpr intercom function."
                                      else case () of
                                             _ | expFl, mEC, is2D                         -> ((s',               midCon), iLN) -- only works for two digit numbers
                                               | lEC, expFl, hS /= refCons                -> ((s',               midCon), iLN)
                                               | lEC || lCon == refCons, expFl, mEC       -> ((uS,               midCon), iLN) -- need to create inner expression
                                               | lEC, not expFl, x < 10, h < 10           -> ((sHyp,             hylCon), iLF) -- panlYm-style optimization
                                               | lEC, not expFl, not mEC, h < 10          -> ((s' ++ [hylCon],   hylCon), iLF) -- Fix for manmAntan = 56 ^^^^ 563
                                               | lEC, not expFl                           -> ((s' ++ hyS,        midCon), iLN)
                                               -- | lEC, not expFl, not noKo                -> ((kM ++ sMT ++ hyS, hylCon), iLF) 
                                               | not expFl                                -> ((s ++ hyS,         hylCon), iLF)
                                               | otherwise                                -> ((s,                midCon), iLN)
                                      where (x, hS)              = (head xs, head s)
                                            ((s, midCon), iLN)   = convertIntPlus False mlCon expFl x iL -- ZZZ? if last, only upper 'a' if h == hoExp
                                            sHyp                 = (midCon:hoConnVowel) ++ [hylCon]
                                            mlCon                = lCon -- if lEC && not expFl then kMCon else lCon -- ZZZ resolve this
                                            (mEC, s')            = (isConsonant $ last s, cV s)
                                            ((hyS, hylCon), iLF) = icfHO h ints midCon mEC (x:iL) simFl
                                            uS                   = uV s
                                            is2D                 = is2Dgts x

        cV s@(a:b:xs)               = if simFl || (expFl && b == 'u') then s else (a:(toUpper b):xs) -- capitalize the vowel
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
icfHO :: Integer -> [Integer] -> Char -> Bool -> [Integer] -> Bool -> ((String, Char), [Integer])
icfHO h ints lCon lEC iL simFl = (case (h < 10, hyEC,  lstI < 10, lEC) of 
                                    (True,     _,     True,    _)     -> ([hylCon],             hylCon) -- m,        e.g. malam =        5 ^^^ 8   ZZZ Good
                                    (True,     _,     False,   True)  -> if length ints == 2
                                                                         then (hyS ++ [hyMCon], hyMCon) -- vac,      e.g. malamvac       5 ^^^ 85  Because of manlanvac  
                                                                         else ([hylCon],        hylCon) -- kom,      e.g. mavalamkom:    5 ^^^ 5 ^^^ 85 ZZZ Good
                                    (True,     _,     False,   False) -> ([hylCon],             hylCon) -- m,        e.g. malamvam:      5 ^^^ 855      ZZZ Good
 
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
                                       hyS'                 = cV hyS
                                       cV s@(a:b:xs)        = if simFl then s else (a:(toUpper b):xs) -- capitalize the vowel
                                       cV s                 = error $ "Logic error in intercom function: cV.  String should have at least 2 chars: " ++ s

convertIntPlus :: Bool -> Char -> Bool -> Integer -> [Integer] -> ((String, Char), [Integer])
convertIntPlus pFlg lc lCap n iL = case () of
                                     _ | not pFlg, not (null iL), refIdx > 0, length crm > 0  -> ((crm, lcr), iL)
                                       | otherwise                                            -> (convertInt pFlg lc lCap n, (n:iL)) 
                                   where refIdx       = matchInt n iL 1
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
                         
                                                                         
matchInt :: Integer -> [Integer] -> Integer -> Integer
matchInt n (n':ns) refIdx = case () of
                              _ | n <= 10   -> 0
                                | n == n'   -> refIdx -- but don't use it <= 10 
                                | n /= n'   -> matchInt n ns (refIdx + 1)
                                | otherwise -> matchInt n ns refIdx
matchInt _ _       _      = 0                                                  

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
                    else (fst $ convertValueToLutuExprImpl expr False, Just expr)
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
canonicalFactorization x | x <= 1    = []
                         | isPrime x = [(x, 1)]
                         | otherwise = factorize x 2 []
                         where factorize 1 _ acc                    = reverse acc
                               factorize n d acc     | isPrime n    = reverse ((n, 1) : acc)
                                                     | d * d > n    = if n > 1 then factorize 1 (n + 1) ((n, 1) : acc) else reverse acc
                                                     | mod n d == 0 = let (count, newN) = countFactor n d 0
                                                                      in factorize newN (d + 1) ((d, count) : acc)
                                                     | otherwise    = factorize n (d + 1) acc

                               countFactor n d count | mod n d == 0 = countFactor (div n d) d (count + 1)
                                                     | otherwise    = (count, n)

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
