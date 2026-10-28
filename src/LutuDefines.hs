module LutuDefines ( ArrayNotationType(..), BindingEntry (..), CommaMode(..), DebugSink (..), DisplayConfig(..), NumericCombineMode(..), SimpleValue(..), TokenShape(..), Value(..), ValueMorphemeMode(..)
                   , defaultDisplayConfig, showVal, formatInt
                   , CoeffPowerDigitPair
                   , CoeffPowerPair
                   , HOTrio
                   , RawPowerTerm
                   , Result
                   , altCons, asIsVowel, newConnVowel, powAsIsVowel, hoConnVowel, refCons
                   , convertToDigits
                   , digitMap, digitChars
                   , digitTrailModeMap, varMinimumMap
                   , getIntegerValue
                   , getTokenShape
                   , getValueMorphemeMode
                   , hoLog, hoRoot, hoDiv, hoSub, hoAdd, hoMult, hoExp, hoTet, hoPent, hoSext, getHyperOp, getHyperList, getHyperBase, isRealHyperOp, legionLevelVowels
                   , integerSubscriptRep, integerSuperscriptRep
                   , i0, i1, i2, i3, i4, i5, i6
                   , isExpOrHigher, isHyperExpr, isRange, isFactorial, isInteger, isEllipsis, isNegative, isPositive, isSmallInt, isZero, isXExpr, isSimpleXTerm, needsLegionParens, getAbsValue, isInvalidHORep, getValueType, isDimSep, isBirdSep, isHyperSepVal, isAngleSepVal, isBEAFNestedSep, isRepetitionRange
                   , getRangeBegin, getRangeEnd, getRangeIncrement, getRangeAPFlag, getRangeHyperOp, isIncompleteRange
                   , integerDisplayLB
                   , isMorphemeAVar, isValueMorpheme
                   , isConsonant, isVowel, isTruncatedDigitMorpheme, isAltCons, isVarCons, isCVC, isMorphToGetLastVarSet, consonants
                   , maxEvalPower, minEvalPower, maxDigitBuildingPower
                   , isNonExprStartingCons 
                   , powerMap, powerChars
                   , powerTrailModeMap 
                   , showHO, showDebug, showDebugList, wrap
                   , smallHOMap 
                   , validInitialPhonemeSet 
                   , varNextMap, isVarVowel, varBorderCheck, isNextVarChar
                   , numericBaseVarName, defaultNumericBase, defaultHOLevelVarName, defaultPoHO
                   , polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName
                   , ellipsis, makeEllipsis, hyperOpPlaceHolder
                   ) where

import Control.Monad ()
import Control.Monad.State () 
import Control.Monad.Except () 
import Data.Char (isAlpha, isLower, toLower)
import Data.List (intercalate)
import Data.Maybe (isJust)
import qualified Data.Map as M
import qualified Data.Set as S

--------------------------------------------------------------------------------
-- ADTs 
--------------------------------------------------------------------------------
data ArrayNotationType = Graham | BEAF | BAN
  deriving (Eq, Show, Read, Ord)

data Value
  = VInt Integer
  | VX
  | VRng (Maybe Value) Value Value (Maybe Value) Bool (Maybe (Value, [Value], Bool))  -- start end step (lazy / symbolic), arithProgFlag, hyperOp (which is initially not set)
  | VHO [Value] Value                                                                 -- chained HO: [a,b,c,d] HO-level
  | VEll (Maybe Value)                                                                -- just representing an ellipsis and possibly a number of terms it is excluding
  | VArNo [Value] ArrayNotationType
  | VSig Value
  | VLegn Bool Value Value
  | VSep [Value]
  | VHyperSep Char Integer
  | VAngleSep [Value]
  deriving (Eq)

cmp :: Ord a => a -> a -> Ordering
cmp = compare

instance Ord Value where
  compare (VHyperSep c1 n1)                    (VHyperSep c2 n2)                    =
    if c1 == c2 then cmp n1 n2
    else if c1 == '\\' && c2 == '/' then LT
    else GT
  compare (VHyperSep _ _)                      _                                    = GT
  compare _                                    (VHyperSep _ _)                      = LT
  compare (VAngleSep a1)                       (VAngleSep a2)                       = cmp a1 a2
  compare (VAngleSep _)                        _                                    = GT
  compare _                                    (VAngleSep _)                        = LT
  compare (VSep s1)                            (VSep s2)                            = cmp s1 s2
  compare (VSep _)                             _                                    = GT
  compare _                                    (VSep _)                             = LT
  compare (VLegn op1 l1 c1)                    (VLegn op2 l2 c2)                    = cmp op1 op2 <> cmp l1 l2 <> cmp c1 c2
  compare (VLegn _ _ _)                        _                                    = GT
  compare _                                    (VLegn _ _ _)                        = LT
  compare (VSig v1)                            (VSig v2)                            = cmp v1 v2
  compare (VSig _)                             _                                    = GT
  compare _                                    (VSig _)                             = LT
  compare (VArNo xs t1)                        (VArNo ys t2)                        = cmp t1 t2 <> cmp (length xs) (length ys) <> cmp xs ys
  compare (VArNo _ _)                          _                                    = GT
  compare _                                    (VArNo _ _)                          = LT
  compare VX                                   VX                                   = EQ
  compare VX                                   (VInt _)                             = GT
  compare (VInt _)                             VX                                   = LT
  compare VX                                   (VHO _ _)                            = LT
  compare (VHO _ _)                            VX                                   = GT
  compare VX                                   (VRng _ _ _ _ _ _)                   = LT
  compare (VRng _ _ _ _ _ _)                   VX                                   = GT
  compare (VInt v1)                            (VInt v2)                            = cmp v1 v2 
  compare (VInt _)                             (VHO _ _)                            = LT
  compare (VInt _)                             (VRng _ _ _ _ _ _)                   = LT
  compare (VHO _ _)                            (VInt _)                             = GT
  compare (VHO _ _)                            (VRng _ _ _ _ _ _)                   = GT
  compare (VRng _ _ _ _ _ _)                   (VInt _)                             = GT
  compare (VRng _ _ _ _ _ _)                   (VHO _ _)                            = LT
  compare (VHO xs h1)                          (VHO ys h2)                          = cmp h1 h2 <> cmp (length xs) (length ys) <> cmp xs ys
  compare (VRng b1 e1 s1 _ f1 (Just (h1,_,_))) (VRng b2 e2 s2 _ f2 (Just (h2,_,_))) = cmp b1 b2 <> cmp e1 e2 <> cmp s2 s1 <> cmp h1 h2 <> cmp f1 f2 <> cmp h1 h2-- a smaller step means larger number
  compare (VRng b1 e1 s1 _ f1 _)               (VRng b2 e2 s2 _ f2 _)               = cmp b1 b2 <> cmp e1 e2 <> cmp s2 s1 <> cmp f1 f2 -- ZZZ need to fill in other cases 
  compare (VEll _)                             v                                    = error $ "A comparison is not allowed between an ellipsis and another value: " ++ show v
  compare v                                    (VEll _)                              = error $ "A comparison is not allowed between a value: " ++ show v ++ " and an ellipsis"

 
{- Range thoughts.  It evaluates to a list of bases. In that case, I don't need a separate hyper operator and I don't need to be part of the data type itself
.  It's just a set of bases.  I lose the factorial simplicity so 9! = batod not bato with d(a) indicating multiplication
   With a range, we need a concept of length and evaluation
   batuvod - 9 * 10 * .... * 100 or 100! / 8! = 100! / 40320. Should I evaluate it that way?  Do I need a VQuot?  Now, this only applied to multiplication but would be the most common applicsation
   Note: The default would be two when evaluated at ho level >= 3 (or exponentiation)

   The number of terms in the range is not relevant to the comparison (at this time).

   I suppose there could be some manipulation.  datudav = 2 * 4 * ... 100 = 2^50 * 50!
   When the step is not one, we have to determine what the final term is when we create it. For instance,
   tavutavop = 3 ^^ 6 ^^ 9 ... ^^ 99.  So, we can't do any simplification on this

   Addition: manYmtos   = Sum of 1 to 5 ^^^ 6
                        = (5 ^^^^ 6) * (5 ^^^^ 6 + 1) / 2
             manYmvatos = Sum of 5 to  5 ^^^ 6 
                        = (5 ^^^^ 6) * (5 ^^^^ 6 + 1) / 2 - 4 * 5 / 2 = (5 ^^^^ 6) * (5 ^^^^ 6 + 1) / 2 - 10

   Only addition and multiplication works allows a separation.

   We can also have 

   Let's allow for a geometric series, too.  The fourth entry could just be a boolean flag.  

   Let's make the default for the beginning be one.  So, bato doesn't make sense anymore.  It's 1 ^ 2 ^ ... ^9 = 1 which is silly. dabato would be 2 ^ 3 ^ 4 ^ ... ^ 9.  Something sensible
   
   First consider arithmetic sequences.                 
   You could also have a range where you are not clear what the final term is.
   manbAnybmanYpt = 56 + (5 ^^ 6), 56 + 2 * (5 ^^ 6) until 9 ^^^^ 9 - mod (9 ^^^^ 9, 5 ^^ 6) would the heck that would be
   I suppose in some cases you could tell one hyperoperation would be a multiple of the other

   5 ^^ 13 would be a divisor of 5 ^^^ 4 = 5 ^^ (5 ^^^ 3)
   5 ^^ 3 is a divisor 5 ^^ 4 = 5 ^ 5 ^ 5 ^ 5 / 5 ^ 5 ^ 5 = 5 ^ (5 ^ 5 ^ 5 - 5 ^ 5) = 5 ^ (5 ^ 3125 - 5 ^ 5)

   If the larger base is missing factors in the base, it could not be a multiple.
   For instance (4 ^^^^ 5) / (6 ^^ 7) definitely has a remainder because 6 is a multiple of 3 and 4 is not
   So, (6 ^^^^ 7 / 4 ^^ 5) would definitely be a multiple so an arithmetic sequence works but it not clean for a  geometric sequence.
   

I also might need a list of hyperoperations. I would have to extend the definition of Value with VList [Value] but it couldn't be a nested list.


-}

type CoeffPowerPair = (Value, Value)
type CoeffPowerDigitPair = (Integer, Integer) -- digits of coefficient then digits of exponent

type RawPowerTerm = ([Integer], [Integer]) -- digits of coefficient then digits of exponent

data ValueMorphemeMode = AsIs | Truncated | Transition | PowerPrefix | StartHyper deriving (Eq, Show)

data NumericCombineMode = Combine | DoNotCombine | DigitCombining | PowerCombining | PowerBridge | TruncDigitExpd 
                          deriving (Eq, Show) 

data SimpleValue = Digit ValueMorphemeMode Integer | Power ValueMorphemeMode Integer
                   deriving (Eq, Show)

data BindingEntry = BindingEntry
  { beValue  :: Value 
  , beUsed   :: Int 
  , beDepth  :: Int
  }
  deriving (Eq, Show)

data DebugSink = DebugStdout | DebugFile | DebugExprFile
                 deriving (Eq, Show)

data CommaMode
  = CommaNoArray           -- M=0: Top-level commas enabled, array/range internal commas disabled (Default)
  | CommaAllDisabled       -- m: All commas disabled everywhere
  | CommaArrayAutoSemi     -- M=1: Array/range commas enabled with Auto-Semicolon
  | CommaArrayDoubleSpace  -- M=2: Array/range commas enabled with Double-Space Comma
  | CommaArrayForceSemi    -- M=3: Array/range commas enabled with Force Semicolon
  deriving (Eq, Show, Read, Enum, Bounded, Ord)

data DisplayConfig = DisplayConfig
  { commaMode     :: CommaMode
  , inNestedArray :: Bool
  } deriving (Eq, Show, Read)

defaultDisplayConfig :: DisplayConfig
defaultDisplayConfig = DisplayConfig { commaMode = CommaNoArray, inNestedArray = False }

formatInt :: Bool -> Integer -> String
formatInt useCommas n
  | not useCommas = show n
  | n < 0         = "-" ++ formatInt useCommas (abs n)
  | otherwise     = intercalate "," $ thChunks n []
  where thChunks :: Integer -> [String] -> [String]
        thChunks x k = if x < 1000
                       then (show x : k)
                       else thChunks (div x 1000) (fmt (mod x 1000) : k)
        fmt v | v < 10    = "00" ++ show v
              | v < 100   = "0" ++ show v
              | v < 1000  = show v
              | otherwise = error "In formatInt, tried to show number >= 1000"

-----------------------------------------
instance Show Value where
  show = showVal defaultDisplayConfig

showVal :: DisplayConfig -> Value -> String
showVal cfg val = case val of
  VX -> "X"

  VInt n ->
    let useCommas = commaMode cfg /= CommaAllDisabled
    in formatInt useCommas n

  VHO xs h -> case () of
    _ | length xs == 2, h == hoMult, head xs == VX, last xs == VX -> "X * X"
      | length xs == 2, h == hoMult, isInteger (head xs), last xs == VX -> showVal cfg (head xs) ++ "X"
      | length xs == 2, h == hoMult, isInteger (head xs), isXHyperExpr (last xs) ->
          showVal cfg (head xs) ++ showVal cfg (last xs)
      | h == hoLog -> foldr formatSingleLog (showVal cfg (head xs)) (tail xs)
      | h == hoRoot -> (if isInteger denVal then integerSuperscriptRep (getIntegerValue denVal) else showVal cfg denVal) ++ "√" ++ (if isInteger rad then showVal cfg rad else wrapVal cfg rad)
      | length xs == 2, h == hoExp, isInteger e -> showArg (head xs) ++ (integerSuperscriptRep $ getIntegerValue e)
      | length xs == 2, h == hoExp, e == VX -> showArg (head xs) ++ "^X"
      | length xs == 1                          -> showVal cfg $ head xs
      | otherwise                               -> intercalate (" " ++ op ++ " ") (map showArg xs)
    where op = showHO h
          isXHyperExpr (VHO (VX:_) _) = True
          isXHyperExpr _              = False
          denVal = if length xs == 2 then last xs else VHO (tail xs) hoMult
          rad    = head xs
          formatSingleLog b acc =
            let bStr = if isInteger b then integerSubscriptRep (getIntegerValue b) else wrapVal cfg b
                innerStr = if isInteger (head xs) && acc == showVal cfg (head xs) then acc else wrapStr acc
            in "log" ++ bStr ++ innerStr
          wrapStr s = if not (null s) && head s == '(' && last s == ')' then s else "(" ++ s ++ ")"
          showArg v@(VHO ys hI) | length xs > 1 = case h of
            VLegn _ _ _ ->
              if not (isSimpleXTerm v) && hI == hoExp
              then if length ys == 2
                   then "(" ++ showVal cfg (head ys) ++ "^" ++ showVal cfg (last ys) ++ ")"
                   else "(" ++ intercalate " ^ " (map (showVal cfg) ys) ++ ")"
              else if needsLegionParens v
              then wrapVal cfg v
              else showVal cfg v
            VInt hv -> case hI of
              VInt hv' -> case () of
                _ | isSimpleXTerm v                                                   -> showVal cfg v
                  | hv == 1, hv' == 2                                                -> showVal cfg v
                  | hv == 1 || hv == 2, hv < hv', hv' >= 3                           -> showVal cfg v
                  | length ys == 2, isI (head ys), isI (head $ tail ys), hI == hoExp -> showVal cfg v
                  | length xs == 2, hv' == 3                                         -> wrapVal cfg v
                  | length ys == 2, isI (head ys), isI (head $ tail ys)              -> wrapVal cfg v
                  | otherwise                                                        -> wrapVal cfg v
              _ -> if isSimpleXTerm v then showVal cfg v else wrapVal cfg v
            _ -> if isSimpleXTerm v then showVal cfg v else wrapVal cfg v
          showArg v                             = if isFactorial v then showVal cfg v else if isRange v then wrapVal cfg v else showVal cfg v
          (isI, e)                              = (isInteger, last xs)

  VRng b e i _ f (Just (h, tl, unk)) -> case b of
    Just bV | h == hoMult, bV == i1, i == i1, f == True -> getFactorialRep e
            | otherwise                                 -> hyperRep
    _                                                   -> error $ "Logic error: beginning of range unset but other elements were: " ++ hyperRep
    where getFactorialRep e' = (if isInteger e' then showVal cfg e' else wrapVal cfg e') ++ "!"
          hyperRep           = (showVal cfg $ VHO tl h) ++ if unk then "(?)" else ""

  VRng b e i _ f Nothing ->
    "(VRng placeholder: from " ++ maybe "(unset)" (showVal cfg) b ++ " to " ++ showVal cfg e ++ " with " ++ increment ++ showVal cfg i ++ ", HO: unset)"
    where increment = if f then "step: " else "term ratio: "

  VEll Nothing                       -> "..."
  VEll (Just n)                      -> "...(" ++ showVal cfg n ++ ")..."

  VArNo xs arrType                   -> case arrType of
                                          Graham -> showGrahamArrayConfig cfg xs
                                          BEAF   -> showBEAFArrayConfig cfg xs
                                          BAN    -> showBANArrayConfig cfg xs

  VSig v                             -> "σ(" ++ showVal cfg v ++ ")"

  VLegn isOp lvl cnt                 -> showLegionRep cfg isOp lvl cnt

  VSep lvls                          -> case lvls of
                                          [VArNo inner _] ->
                                            let innerCfg = cfg { inNestedArray = True }
                                            in "[" ++ formatArrayTermsConfig innerCfg inner ++ "]"
                                          _               ->
                                            let (openB, closeB) = if inNestedArray cfg then ("[", "]") else ("(", ")")
                                            in openB ++ formatSepTermsConfig cfg lvls ++ closeB

  VHyperSep c count
    | count >= 1 && count <= 3 -> replicate (fromIntegral count) c
    | count > 3                -> [c] ++ integerSubscriptRep count
    | otherwise                -> [c]

  VAngleSep lvls                     -> "⟨" ++ formatSepTermsConfig cfg lvls ++ "⟩"

wrapVal :: DisplayConfig -> Value -> String
wrapVal cfg v = "(" ++ showVal cfg v ++ ")"

showLegionRep :: DisplayConfig -> Bool -> Value -> Value -> String
showLegionRep cfg isOp lvl cnt = case (lvl, cnt) of
  (VInt l, VInt c)
    | l >= 1, l <= 4, c >= 1, c <= 3 ->
        replicate (fromIntegral c) (charForLevel isOp l)
    | l >= 1, l <= 4, c > 3 ->
        [charForLevel isOp l] ++ integerSubscriptRep c
    | l > 4 ->
        let baseC = if isOp then '&' else '/'
            lvlStr = [baseC] ++ integerSuperscriptRep l
            cntStr = if c == 1 then "" else integerSubscriptRep c
        in lvlStr ++ cntStr
  _ ->
    let baseC = if isOp then '&' else '/'
        lvlStr = case lvl of
                   VInt l | l >= 1, l <= 4 -> [charForLevel isOp l]
                          | l > 4          -> [baseC] ++ integerSuperscriptRep l
                   _                       -> [baseC] ++ "<" ++ showVal cfg lvl ++ ">"
        cntStr = case cnt of
                   VInt 1                  -> ""
                   VInt c | c > 1          -> integerSubscriptRep c
                   _                       -> "<<" ++ showVal cfg cnt ++ ">>"
    in lvlStr ++ cntStr

charForLevel :: Bool -> Integer -> Char
charForLevel isOp 1 = if isOp then '&' else '/'
charForLevel isOp 2 = if isOp then '@' else '\\'
charForLevel isOp 3 = if isOp then '%' else '|'
charForLevel isOp 4 = if isOp then '#' else '\x2501'
charForLevel isOp _ = if isOp then '&' else '/'

showGrahamArrayConfig :: DisplayConfig -> [Value] -> String
showGrahamArrayConfig cfg xs = case xs of
  [VInt 3, VInt 3, VInt 4, VArNo innerXs Graham]
    | isGFunc innerXs               -> "g" ++ showGrahamArrayConfig cfg innerXs
  [VInt 3, VInt 3, VInt 4, VInt n]  -> "g" ++ show n
  [VInt 3, VInt 3, VInt 4, v]       -> "g(" ++ showVal cfg v ++ ")"
  _                                 -> "{" ++ formatArrayTermsConfig cfg xs ++ "}ᵍ"
  where
    isGFunc [VInt 3, VInt 3, VInt 4, _] = True
    isGFunc _                           = False

showBEAFArrayConfig :: DisplayConfig -> [Value] -> String
showBEAFArrayConfig cfg xs = "{" ++ formatArrayTermsConfig cfg xs ++ "}"

showBANArrayConfig :: DisplayConfig -> [Value] -> String
showBANArrayConfig cfg xs = "{" ++ formatArrayTermsConfig cfg xs ++ "}"

formatArrayTermsConfig :: DisplayConfig -> [Value] -> String
formatArrayTermsConfig cfg xs =
  let cm = commaMode cfg
      elemCfg = if cm == CommaNoArray || cm == CommaAllDisabled
                then cfg { commaMode = CommaAllDisabled }
                else cfg { commaMode = CommaNoArray }
      isLegn (VLegn {})     = True
      isLegn (VSep {})      = True
      isLegn (VHyperSep {}) = True
      isLegn (VAngleSep {}) = True
      isLegn _              = False
      termStrs  = map (showVal elemCfg) xs
      hasCommas = any (elem ',') termStrs
      stdSep = case cm of
        CommaArrayForceSemi   -> if hasCommas || any (>= 1000) [n | VInt n <- xs] then "; " else ", "
        CommaArrayDoubleSpace -> if hasCommas then ",  " else ", "
        CommaArrayAutoSemi    -> if hasCommas then "; " else ", "
        _                     -> ", "
      joinPairs [] = ""
      joinPairs [(_, s)] = s
      joinPairs ((v1, s1):(v2, s2):rest) =
        let sep = if isLegn v1 || isLegn v2 then " " else stdSep
        in s1 ++ sep ++ joinPairs ((v2, s2):rest)
  in joinPairs (zip xs termStrs)

formatSepTermsConfig :: DisplayConfig -> [Value] -> String
formatSepTermsConfig cfg xs =
  let isSep (VSep {})      = True
      isSep (VLegn {})     = True
      isSep (VHyperSep {}) = True
      isSep (VAngleSep {}) = True
      isSep _              = False
      strs = map (showVal cfg) xs
      joinSepTerms [] = ""
      joinSepTerms [(_, s)] = s
      joinSepTerms ((v1, s1):(v2, s2):rest) =
        let sep = if isSep v1 || isSep v2 then " " else ","
        in s1 ++ sep ++ joinSepTerms ((v2, s2):rest)
  in joinSepTerms (zip xs strs)

showHO :: Value -> String
showHO (VInt (-4))          = "log"
showHO (VInt (-3))          = "√"
showHO (VInt (-2))          = "/"
showHO (VInt (-1))          = "-"
showHO (VInt 1)             = "+" -- turn this into a map
showHO (VInt 2)             = "*"
showHO (VInt 3)             = "^"
showHO (VInt 4)             = upArrow ++ upArrow -- "^^"
showHO (VInt 5)             = upArrow ++ upArrow ++ upArrow --  "^^^"
showHO (VInt 6)             = upArrow ++ upArrow ++ upArrow ++ upArrow -- "^^^^"
showHO (VInt x)             = multiArrow (x - 2)  -- "<" ++ show x ++ ">"
showHO (VLegn isOp lvl cnt) = showLegionRep defaultDisplayConfig isOp lvl cnt
showHO h                    = "(HO: " ++ show h ++ ")"

cdm :: String
cdm = ", "

wrap :: Value -> String
wrap v = "(" ++ show v ++ ")"

---------------------------------------------
showDebug :: Value -> String
showDebug (VInt n)           = "VInt " ++ show n
showDebug (VHO xs h)         = "VHO [" ++ (intercalate cdm (map showDebug xs)) ++ "] (" ++ showDebug h ++ ")"
showDebug v                  = show v

showDebugList :: [Value] -> String
showDebugList xs = "List [" ++ intercalate cdm (map showDebug xs) ++ "]"

------------------------------------------------
-- "Simple" values
------------------------------------------------
digitChars, powerChars :: [Char]
digitChars = [ 'f', 's', 'd', 't', 'p', 'm', 'n', 'j', 'l', 'b' ] 
powerChars = [      'l', 't', 'b', 'd', 'f', 'j', 's', 'p', 'm' ]

digitMap, powerMap :: M.Map Char Integer
digitMap = M.fromList $ zip digitChars [0..9]
powerMap = M.fromList $ zip powerChars [1..9] -- Note: No entry for zero

asIsVowel, newConnVowel, powAsIsVowel, powConnVowel, prefixVowel, hoConnVowel :: String
asIsVowel    = "a"
newConnVowel    = "A"
powAsIsVowel = "u"
powConnVowel = "U"
prefixVowel  = "I"
hoConnVowel  = "Y"

legionLevelVowels :: [(Char, Integer)]
legionLevelVowels = [('e', 1), ('u', 2), ('a', 3), ('i', 4), ('o', 5), ('E', 6), ('U', 7), ('A', 8), ('I', 9), ('O', 10)]

varMinimumMap :: M.Map Char Value 
varMinimumMap = M.fromList [ (numericBaseVarName, VInt 10), (defaultHOLevelVarName, hoAdd), (polyCoeffHOVarName, hoAdd), (polySlotHOVarName, hoAdd), (polyTermsHOVarName, hoAdd) ]

digitTrailModeMap, powerTrailModeMap :: M.Map String ValueMorphemeMode
digitTrailModeMap = M.fromList [ ("", Truncated), (asIsVowel, AsIs), (newConnVowel, Transition), (prefixVowel, PowerPrefix), (hoConnVowel, StartHyper) ]

powerTrailModeMap = M.fromList  [ (powAsIsVowel, AsIs), (powConnVowel, Transition) ]

isValueMorpheme :: String -> Bool
isValueMorpheme m = elem m valueMorphemeSet

varBorderCheck :: String -> String -> Bool
varBorderCheck lM cM = isCVC lM && not (isCVC cM)

isCVC :: String -> Bool
isCVC m = length m == 3 && isConsonant (last m)

valueMorphemeSet :: S.Set String
valueMorphemeSet = S.fromList $ 
    [d : trail | d <- digitChars, trail <- M.keys digitTrailModeMap] ++ [d : trail | d <- powerChars, trail <- M.keys powerTrailModeMap]

validInitialPhonemeSet :: S.Set String
validInitialPhonemeSet = S.fromList $ ["xy", "jy"] ++ (map (\d -> [d] ++ asIsVowel) (M.keys digitMap)) ++ (map (\p -> [p] ++ powAsIsVowel) (M.keys powerMap))

--------------------------------------------------------------------------------
-- Character classes
--------------------------------------------------------------------------------
isVowel, isConsonant, isNonExprStartingCons, isAltCons, isVarCons, isNextVarChar :: Char -> Bool
isVowel c                = elem c "aeiouyAEIOUY"
isConsonant c            = isAlpha c && not (isVowel c)
isNonExprStartingCons c  = isLower c && isConsonant c
isAltCons c              = toLower c == altCons
isVarCons c              = toLower c == varCons
isNextVarChar c          = elem c nextVarChars

isMorphToGetLastVarSet :: String -> Bool
isMorphToGetLastVarSet m = m == [varCons, 'O']

altCons, varCons, refCons :: Char
altCons = 'v'       
varCons = 'g'
refCons = 'r' -- for references to earlier figures

consonants :: String
consonants = [ 'b','c','d','f','g','h','j','k','l','m','n','p','q','r','s','t','v','w','x','z' ]

nextVarChars :: [Char]  -- slightly different due to consec cons rules
nextVarChars = filter (\c -> c /= altCons && c /= varCons) consonants -- g and v cause parsing issues

varNextMap :: M.Map Char Char
varNextMap = M.fromList $ zip varAlphabet (tail varAlphabet ++ ['0'])
             where varAlphabet = ('a':nextVarChars)

-- Unicode subscript digits
digitSubscriptChars :: [Char]
digitSubscriptChars = [ '\x2080', '\x2081', '\x2082', '\x2083', '\x2084',  -- ₀ to ₄
                        '\x2085', '\x2086', '\x2087', '\x2088', '\x2089' ] -- ₅ to ₉

integerSubscriptRep :: Integer -> String
integerSubscriptRep n = map (\d -> digitSubscriptChars !! d) $ convertToDigits n

digitSuperscriptChars :: [Char]
digitSuperscriptChars = [ '\x2070', '\x00B9', '\x00B2', '\x00B3', '\x2074',  -- ₀ to ₄
                          '\x2075', '\x2076', '\x2077', '\x2078', '\x2079' ] -- ₅ to ₉

upArrow :: String
upArrow = "↑" -- (\x2191) --  Other two Unicode candidates: "⭡" = '\x2B61' and "⇑" = (\x21D1)

integerSuperscriptRep :: Integer -> String
integerSuperscriptRep n = map (\d -> digitSuperscriptChars !! d) $ convertToDigits n  

multiArrow :: Integer -> String
multiArrow n = (integerSuperscriptRep n) ++ upArrow

convertToDigits :: Integer -> [Int]
convertToDigits n = if n == 0 
                    then [0]
                    else reverse $ digits n
                    where digits v = if v == 0 then [] else fromIntegral (mod v 10) : (digits $ div v 10)

varVowels :: String
varVowels = "oOAIU"

isVarVowel :: Char -> Bool
isVarVowel v = elem v varVowels

-- Note: This logic must be kept in sync with the var-identifying logic in LutuMorpheme.hs
isMorphemeAVar :: String -> Bool
isMorphemeAVar s = case s of
                     [ c1, v ]     | isVarCons c1, elem v varVowels                     -> True
                     [ c1, v, c2 ] | isVarCons c1, elem v varVowels, elem c2 consonants -> True -- the tokenization ensures all are variables
                     _                                                                  -> False

-- Note: Must be kept in sync with truncated digt morpheme logic in LutuValueMorphemes.hs
isTruncatedDigitMorpheme :: String -> Bool
isTruncatedDigitMorpheme m =
  case getTokenShape m of
    Just C -> isJust (M.lookup (head m) digitMap)
    _      -> False

--------------
integerDisplayLB :: Integer
integerDisplayLB = 100

i0, i1, i2, i3, i4, i5, i6 :: Value
i0 = VInt 0
i1 = VInt 1
i2 = VInt 2
i3 = VInt 3
i4 = VInt 4
i5 = VInt 5
i6 = VInt 6

------------------------------------------------------------------------------------
-- Hyperoperation levels (traditional plus subtraction and division (I know, I know)
------------------------------------------------------------------------------------
hoLog, hoRoot, hoDiv, hoSub, hoAdd, hoMult, hoExp, hoTet, hoPent, hoSext :: Value
hoLog  = VInt (-4)
hoRoot = VInt (-3)
hoDiv  = VInt (-2)
hoSub  = VInt (-1)
hoAdd  = i1
hoMult = i2
hoExp  = i3
hoTet  = i4
hoPent = i5
hoSext = i6

-- less than 100
smallHOMap :: M.Map Value (Integer, String, String)
smallHOMap = M.fromList
  [ (VHO [i2, i3] hoTet, (16, "^^", "san"))
   ,(VHO [i2, i4] hoExp, (16, "^", "san"))
   ,(VHO [i2, i5] hoExp, (32, "^", "tad"))
   ,(VHO [i2, i6] hoExp, (64, "^", "nap"))
   ,(VHO [i3, i2] hoExp, ( 9, "^", "ba"))
   ,(VHO [i3, i3] hoExp, (27, "^", "daj"))
   ,(VHO [i3, i4] hoExp, (81, "^", "las"))
  ]

-----------------------------------
type HOTrio = (Value, Value, Value)

defaultPoHO :: (Value, Value, Value) -- set by morphemes (zO for TermsHO , sO for SlotHO, fO for CoefficientHO)
defaultPoHO = (hoAdd, hoExp, hoMult)

--------------------------------------------------------------------------------
-- Exponentiation (evaluate small integer powers)
--------------------------------------------------------------------------------
minEvalPower, maxEvalPower, maxDigitBuildingPower :: Int
minEvalPower = 10 
maxEvalPower = 10000
maxDigitBuildingPower = 100

----------------------------
-- Default variable names.  These had been standalone variables (defined in frame earlier)
numericBaseVarName,  defaultHOLevelVarName, polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName :: Char
(numericBaseVarName, defaultHOLevelVarName, polyTermsHOVarName, polySlotHOVarName, polyCoeffHOVarName)
  = ('B', 'H', 'T', 'S', 'C')

--------------------------------------------------------------------------------
-- Either helper (to reduce number of  case statements everywhere)
--------------------------------------------------------------------------------
type Result a = Either String a

data TokenShape = C | CV | CVC | CVV | CVVV | CVVVV | CVCV
                  deriving (Eq, Show)

getTokenShape :: String -> Maybe TokenShape
getTokenShape s = case s of
                    (_:_:_:_:_:_:_)    -> Nothing
                    (c1:c2:c3:c4:c5:_) -> if isConsonant c1 && isVowel c2 && isVowel c3 && isVowel c4 && isVowel c5
                                          then Just CVVVV
                                          else Nothing
                    (c1:c2:c3:c4:_)    -> if isConsonant c1 && isVowel c2 && isVowel c3 && isVowel c4
                                          then Just CVVV
                                          else if isConsonant c1 && isVowel c2 && isConsonant c3 && isVowel c4
                                          then Just CVCV
                                          else Nothing
                    (c1:c2:c3:_)       -> if isConsonant c1 && isVowel c2 && isConsonant c3 
                                          then Just CVC
                                          else if isConsonant c1 && isVowel c2 && isVowel c3
                                          then Just CVV
                                          else Nothing
                    (c1:c2:_)          -> if isConsonant c1 && isVowel c2
                                          then Just CV
                                          else Nothing
                    (c1:_)             -> if isConsonant c1
                                          then Just C
                                          else Nothing
                    _                  -> Nothing

--------------------------------------------------------------------------------
-- Value predicates and extractors
--------------------------------------------------------------------------------
getValueMorphemeMode :: SimpleValue -> ValueMorphemeMode
getValueMorphemeMode (Digit vmm _) = vmm
getValueMorphemeMode (Power vmm _) = vmm

getIntegerValue :: Value -> Integer
getIntegerValue (VInt n) = n 
getIntegerValue _        = error "\nLogic Error: getIntegerValue: not an integer"

isHyperExpr, isRange, isFactorial, isInteger, isExpOrHigher, isNegative, isPositive, isSmallInt, isZero, isInvalidHORep, isEllipsis, isXExpr, isSimpleXTerm, needsLegionParens :: Value -> Bool

isXExpr VX                              = True
isXExpr (VHO (VX:_) _)                  = True
isXExpr (VHO [_, v] h) | h == hoMult    = isXExpr v
isXExpr (VHO xs _)                      = any isXExpr xs
isXExpr _                               = False

isSimpleXTerm VX                                                             = True
isSimpleXTerm (VInt _)                                                       = True
isSimpleXTerm (VHO [VInt _, VX] h)                      | h == hoMult        = True
isSimpleXTerm (VHO [VX, VInt _] h)                      | h == hoExp         = True
isSimpleXTerm (VHO [VInt _, VHO [VX, VInt _] hExp] hMult)
  | hMult == hoMult, hExp == hoExp                                           = True
isSimpleXTerm _                                                              = False

needsLegionParens v = not (isSimpleXTerm v)

isHyperExpr (VHO _ _) = True
isHyperExpr _         = False

isRange (VRng _ _ _ _ _ _) = True
isRange _                  = False

isFactorial (VRng (Just bV) _ i _ True (Just (h, _, _))) = h == hoMult && bV == i1 && i == i1
isFactorial _                                            = False

isDimSep :: Value -> Bool
isDimSep (VLegn False _ _) = True
isDimSep (VSep _)          = True
isDimSep (VHyperSep _ _)   = True
isDimSep (VAngleSep _)     = True
isDimSep _                 = False

isBEAFNestedSep :: Value -> Bool
isBEAFNestedSep (VSep lvls) = any isDimSep lvls
isBEAFNestedSep _           = False

isHyperSepVal :: Value -> Bool
isHyperSepVal (VHyperSep _ _) = True
isHyperSepVal _               = False

isAngleSepVal :: Value -> Bool
isAngleSepVal (VAngleSep _) = True
isAngleSepVal _             = False

isBirdSep :: Value -> Bool
isBirdSep (VHyperSep _ _)    = True
isBirdSep (VAngleSep _)      = True
isBirdSep v@(VSep _)         = not (isBEAFNestedSep v)
isBirdSep _                  = False

isRepetitionRange :: Value -> Bool
isRepetitionRange (VRng (Just b) e s (Just n) _ _) = s == i0 || b == e
isRepetitionRange _                                = False

isInteger (VInt _)  = True
isInteger _         = False

isEllipsis (VEll _) = True
isEllipsis _        = False

isExpOrHigher ho    = case ho of
                        VInt i      -> i >= 3
                        VHO (x:_) h -> not (x == i0 || x == i1 || h == i0 || h == i1) -- ZZZ : it's subtler than this
                        _           -> False -- ZZZ: Need to address polynomials

isNegative (VInt v) = v < 0
isNegative _        = False -- ZZZ: Will need to revisit this later

isPositive v        = not (isZero v) && not (isNegative v)

isSmallInt (VInt i) = i < 10000
isSmallInt  _       = False

isZero v            = if v == i0 then True else False

isInvalidHORep h    = isNegative h && h /= hoSub && h /= hoDiv && h /= hoRoot && h /= hoLog

getAbsValue :: Value -> Value
getAbsValue v = if isNegative v then VInt $ -1 * getIntegerValue v -- ZZZ: This makes a major assumption. Will need to revisit someday
                                else v

------------------------
getHyperList :: Value -> [Value]
getHyperList (VHO xs _) = xs
getHyperList v          = error $ "\nLogic error: Could not get hyper list from this value: " ++ show v

getHyperOp :: Value -> Value
getHyperOp (VHO _ h) = h
getHyperOp v         = error $ "\nLogic error: Could not get hyper op from this value: " ++ show v

getHyperBase:: Value -> Value
getHyperBase v = head $ getHyperList v

--------------------------
getRangeBegin :: Value -> Maybe Value
getRangeBegin (VRng b _ _ _ _ _) = b
getRangeBegin v                  = error $ "Logic error: getRangeBegin called with non-range: " ++ show v

getRangeEnd :: Value -> Value
getRangeEnd (VRng _ e _ _ _ _) = e
getRangeEnd v                  = error $ "Logic error: getRangeEnd called with non-range: " ++ show v

getRangeIncrement :: Value -> Value
getRangeIncrement (VRng _ _ i _ _ _) = i
getRangeIncrement v                  = error $ "Logic error: getRangeIncrement called with non-range: " ++ show v

getRangeAPFlag :: Value -> Bool 
getRangeAPFlag (VRng _ _ _ _ f _) = f
getRangeAPFlag v                  = error $ "Logic error: getRangeHyperOp called with non-range: " ++ show v

getRangeHyperOp :: Value -> Maybe Value
getRangeHyperOp (VRng _ _ _ _ _ (Just (h,_,_))) = Just h
getRangeHyperOp (VRng _ _ _ _ _ Nothing)        = Nothing 
getRangeHyperOp v                               = error $ "Logic error: getRangeEnd called with non-range: " ++ show v

isIncompleteRange :: Value -> Bool
isIncompleteRange (VRng _ _ _ _ _ Nothing)                                  = True
isIncompleteRange (VRng _ _ _ _ _ (Just (h,_,_))) | h == hyperOpPlaceHolder = True
isIncompleteRange _                                                         = False

getValueType :: Value -> String
getValueType VX                        = "Structural Variable X"
getValueType (VInt _)                = "Integer"
getValueType (VHO _ h) | h == hoLog  = "Log Expr"
                       | h == hoSub  = "Diff Expr"
                       | h == hoDiv  = "Quot Expr"
                       | h == hoRoot = "Root Expr"
                       | h == hoMult = "Prod Expr"
                       | otherwise   = "Hyper Expr"
getValueType (VRng _ _ _ _ f _)      = (if f then "Arith" else "Geom") ++ " Range"
getValueType (VEll _)                = "Ellipsis"
getValueType (VArNo _ _)             = "Array Notation"
getValueType (VSig _)                = "Sigma Expr"
getValueType (VLegn True _ _)        = "Legion Operator"
getValueType (VLegn False _ _)       = "Dimensional Separator"
getValueType (VSep _)                 = "Bird Array Separator"
getValueType (VHyperSep _ _)          = "Hyperseparator"
getValueType (VAngleSep _)            = "Angle-Bracketed Separator"
getValueType (VSep _)                = "Dimensional Separator"

----------------------------
defaultNumericBase :: Value
defaultNumericBase = VInt 10

ellipsis, hyperOpPlaceHolder :: Value
ellipsis           = VEll Nothing
hyperOpPlaceHolder = ellipsis

makeEllipsis :: Result Value -> Result Value
makeEllipsis n = case n of
                 err@(Left _) -> err
                 Right n'     -> Right $ VEll $ Just n'


isRealHyperOp :: Value -> Bool
isRealHyperOp h = h /= hoDiv && h /= hoSub && h /= hoRoot && h /= hoLog
