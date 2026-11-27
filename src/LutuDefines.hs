module LutuDefines ( ArrayNotationType(..), BindingEntry (..), CommaMode(..), DebugSink (..), DisplayConfig(..), HODisplayMode(..)
                   , GeometricShape(..), NumericCombineMode(..), SimpleValue(..), TokenShape(..), Value(..), ValueMorphemeMode(..)
                   , Ordinal(..), showOrdinal, isOrdinal, isFGH, getOrd
                   , defaultDisplayConfig, showVal, showHOConfig, formatInt, shapeSymbol, shapeLevelChar, charToShape, banOpSymbol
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
                   , hoMod, hoLog, hoRoot, hoDiv, hoSub, hoAdd, hoMult, hoExp, hoTet, hoPent, hoSext, getHyperOp, getHyperList, getHyperBase, isRealHyperOp, legionLevelVowels
                   , integerSubscriptRep, integerSuperscriptRep
                   , i0, i1, i2, i3, i4, i5, i6
                   , isExpOrHigher, isHyperExpr, isRange, isFactorial, unwrapFactorialChain, isInteger, isEllipsis, isNegative, isPositive, isSmallInt, isZero, isXExpr, isSimpleXTerm, needsLegionParens, getAbsValue, isInvalidHORep, getValueType, isDimSep, isBirdSep, isHyperSepVal, isAngleSepVal, isCircleSepVal, isGeometricSepVal, isBEAFNestedSep, isRepetitionRange
                   , getRangeBegin, getRangeEnd, getRangeIncrement, getRangeAPFlag, getRangeHyperOp, isIncompleteRange
                   , RangeKind(..), RangeDef(..)
                   , rangeDefaultStart, rangeTerminalEnd, rangeTermCount, rangeToValues, rangeTakeFirst, rangeTakeLast, rangeDropFirst, rangeDropLast
                   , valueTakeFirst, valueTakeLast, valueDropFirst, valueDropLast
                   , integerDisplayLB
                   , isMorphemeAVar, isValueMorpheme
                   , isConsonant, isVowel, isTruncatedDigitMorpheme, isAltCons, isVarCons, isCVC, isMorphToGetLastVarSet, consonants
                   , maxEvalPower, minEvalPower, maxDigitBuildingPower
                   , isNonExprStartingCons 
                   , powerMap, powerChars
                   , powerTrailModeMap 
                   , showHO, showWeakHOConfig, canonHyperOpStrings, canonHyperOpAt, showDebug, showDebugList, wrap
                   , infinitePrimes, kthDivisorMixedRadix, divSeqToValues, primeSeqToValues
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
import Data.Maybe (isJust, fromMaybe)
import qualified Data.Map as M
import qualified Data.Map.Strict as MS
import qualified Data.Set as S
import Data.List (foldl')

--------------------------------------------------------------------------------
-- ADTs 
--------------------------------------------------------------------------------
data ArrayNotationType = Graham | BEAF | BAN
  deriving (Eq, Show, Read, Ord)

data GeometricShape
  = CircleShape         -- ○ (Level 4, 'i')
  | DiamondShape        -- ◇ (Level 5, 'o')
  | SunShape            -- ⊙ (Level 6, 'E')
  | BoxShape            -- □ (Level 7, 'U')
  | TriangleShape       -- △ (Level 8, 'A')
  | CircledPlusShape    -- ⊕ (Level 9, 'I')
  | CircledTimesShape   -- ⊗ (Level 10, 'O')
  deriving (Eq, Ord, Show, Read, Enum, Bounded)

shapeSymbol :: GeometricShape -> String
shapeSymbol CircleShape       = "○"
shapeSymbol DiamondShape      = "◇"
shapeSymbol SunShape          = "⊙"
shapeSymbol BoxShape          = "□"
shapeSymbol TriangleShape     = "△"
shapeSymbol CircledPlusShape  = "⊕"
shapeSymbol CircledTimesShape = "⊗"

shapeLevelChar :: GeometricShape -> Char
shapeLevelChar CircleShape       = 'i'
shapeLevelChar DiamondShape      = 'o'
shapeLevelChar SunShape          = 'E'
shapeLevelChar BoxShape          = 'U'
shapeLevelChar TriangleShape     = 'A'
shapeLevelChar CircledPlusShape  = 'I'
shapeLevelChar CircledTimesShape = 'O'

charToShape :: Char -> Maybe GeometricShape
charToShape 'i' = Just CircleShape
charToShape 'o' = Just DiamondShape
charToShape 'E' = Just SunShape
charToShape 'U' = Just BoxShape
charToShape 'A' = Just TriangleShape
charToShape 'I' = Just CircledPlusShape
charToShape 'O' = Just CircledTimesShape
charToShape _   = Nothing

banOpSymbol :: Integer -> Maybe String
banOpSymbol 11 = Just "⦸"
banOpSymbol 12 = Just "⊘"
banOpSymbol 13 = Just "⦶"
banOpSymbol 14 = Just "⊚"
banOpSymbol 15 = Just "◈"
banOpSymbol 16 = Just "☼"
banOpSymbol 17 = Just "⊡"
banOpSymbol 18 = Just "⧖"
banOpSymbol 19 = Just "⊞"
banOpSymbol 20 = Just "⊠"
banOpSymbol _  = Nothing

data Ordinal
  = OrdInt Integer
  | OrdOmega
  | OrdEpsilon0
  | OrdZeta0
  | OrdEta0
  | OrdGamma0
  | OrdPhi [Ordinal]
  | OrdPoly Ordinal [(Integer, Integer)]
  | OrdAdd Ordinal Ordinal
  | OrdMul Ordinal Ordinal
  | OrdHO Value [Ordinal]
  deriving (Eq, Show)

ordinalRank :: Ordinal -> (Integer, Integer)
ordinalRank (OrdInt n)                    = (0, n)
ordinalRank OrdOmega                      = (1, 1)
ordinalRank (OrdPoly OrdOmega pairs)      = (1, if null pairs then 1 else fst (head pairs))
ordinalRank OrdEpsilon0                   = (2, 1)
ordinalRank (OrdPoly OrdEpsilon0 pairs)   = (2, if null pairs then 1 else fst (head pairs))
ordinalRank OrdZeta0                      = (3, 1)
ordinalRank (OrdPoly OrdZeta0 pairs)      = (3, if null pairs then 1 else fst (head pairs))
ordinalRank OrdEta0                       = (4, 1)
ordinalRank (OrdPoly OrdEta0 pairs)       = (4, if null pairs then 1 else fst (head pairs))
ordinalRank OrdGamma0                     = (5, 1)
ordinalRank (OrdPoly OrdGamma0 pairs)     = (5, if null pairs then 1 else fst (head pairs))
ordinalRank (OrdPhi args)                 = (10 + fromIntegral (length args), 1)
ordinalRank (OrdPoly (OrdPhi args) pairs) = (10 + fromIntegral (length args), if null pairs then 1 else fst (head pairs))
ordinalRank (OrdPoly base pairs)          = (fst (ordinalRank base), if null pairs then 1 else fst (head pairs))
ordinalRank (OrdAdd a _)                  = ordinalRank a
ordinalRank (OrdMul a b)                  =
  let (r1, d1) = ordinalRank a
      (r2, d2) = ordinalRank b
  in (max r1 r2, d1 + d2)
ordinalRank (OrdHO _ args)                =
  let ranks = map ordinalRank args
  in (if null ranks then 0 else maximum (map fst ranks) + 1, 1)

instance Ord Ordinal where
  compare o1 o2 = case cmp (ordinalRank o1) (ordinalRank o2) of
    EQ -> compareStructural o1 o2
    other -> other
    where
      compareStructural (OrdInt a) (OrdInt b) = cmp a b
      compareStructural (OrdPoly b1 p1) (OrdPoly b2 p2) = cmp b1 b2 <> cmp p1 p2
      compareStructural (OrdPhi a1) (OrdPhi a2) = cmp a1 a2
      compareStructural (OrdAdd a1 b1) (OrdAdd a2 b2) = cmp a1 a2 <> cmp b1 b2
      compareStructural (OrdMul a1 b1) (OrdMul a2 b2) = cmp a1 a2 <> cmp b1 b2
      compareStructural (OrdHO h1 a1) (OrdHO h2 a2) = cmp h1 h2 <> cmp a1 a2
      compareStructural _ _ = EQ

data RangeKind = ArithmeticRange | GeometricRange
  deriving (Eq, Show, Ord)

data RangeDef = RangeDef
  { rngStart     :: Maybe Value
  , rngEnd       :: Value
  , rngStep      :: Value
  , rngTermCount :: Maybe Value
  , rngKind      :: RangeKind
  , rngHyperOp   :: Maybe (Value, [Value], Bool)  -- (appliedHO, concreteTerms, isApprox)
  } deriving (Eq, Show)

data Value
  = VInt Integer
  | VX
  | VRng RangeDef
  | VList [Value]
  | VDivSeq [(Integer, Integer)] Integer Integer  -- lazy mixed-radix divisors: (factors, offset, count)
  | VPrimeSeq Integer Integer                     -- lazy primes: (offset, count)
  | VHO [Value] Value                                                                 -- chained HO: [a,b,c,d] HO-level
  | VWeakHO [Value] Value                                                             -- weak (left-associative) HO: a ↓↓↓ b
  | VEll (Maybe Value)                                                                -- just representing an ellipsis and possibly a number of terms it is excluding
  | VArNo [Value] ArrayNotationType
  | VSig Value
  | VLegn Bool Value Value
  | VSep [Value]
  | VHyperSep Char Integer [Value]
  | VAngleSep [Value]
  | VCircleSep Integer [Value]
  | VGeometricSep GeometricShape Integer [Value]
  | VSegmentSep
  | VBANOp Integer Integer [Value]
  | VOrdinal Ordinal
  | VFGH Value Value
  | VFactIter Value Value
  | VFGHIter Value Value Value
  | VFuncIter Value Value
  | VChain [Value] [Value]
  deriving (Eq)

cmp :: Ord a => a -> a -> Ordering
cmp = compare

instance Ord Value where
  compare (VFuncIter b1 i1')                   (VFuncIter b2 i2')                   = cmp i1' i2' <> cmp b1 b2
  compare (VFuncIter _ _)                      _                                    = GT
  compare _                                    (VFuncIter _ _)                      = LT
  compare (VPrimeSeq o1 c1)                    (VPrimeSeq o2 c2)                    = cmp c1 c2 <> cmp o1 o2
  compare (VPrimeSeq _ _)                      _                                    = GT
  compare _                                    (VPrimeSeq _ _)                      = LT
  compare (VDivSeq f1 o1 c1)                   (VDivSeq f2 o2 c2)                   = cmp c1 c2 <> cmp f1 f2 <> cmp o1 o2
  compare (VDivSeq _ _ _)                      _                                    = GT
  compare _                                    (VDivSeq _ _ _)                      = LT
  compare (VWeakHO xs1 h1)                     (VWeakHO xs2 h2)                     = cmp h1 h2 <> cmp xs1 xs2
  compare (VWeakHO _ _)                        _                                    = GT
  compare _                                    (VWeakHO _ _)                        = LT
  compare (VFGHIter f1 b1 c1)                  (VFGHIter f2 b2 c2)                  = cmp f1 f2 <> cmp c1 c2 <> cmp b1 b2
  compare (VFGHIter _ _ _)                     _                                    = GT
  compare _                                    (VFGHIter _ _ _)                     = LT
  compare (VFactIter b1 c1)                    (VFactIter b2 c2)                    = cmp c1 c2 <> cmp b1 b2
  compare (VFactIter _ _)                      (VFGH _ _)                           = LT
  compare (VFGH _ _)                           (VFactIter _ _)                      = GT
  compare (VFactIter _ _)                      (VOrdinal _)                         = LT
  compare (VOrdinal _)                         (VFactIter _ _)                      = GT
  compare (VFactIter _ _)                      _                                    = GT
  compare _                                    (VFactIter _ _)                      = LT
  compare (VFGH f1 b1)                         (VFGH f2 b2)                         = cmp f1 f2 <> cmp b1 b2
  compare (VFGH _ _)                           _                                    = GT
  compare _                                    (VFGH _ _)                           = LT
  compare (VOrdinal o1)                        (VOrdinal o2)                        = cmp o1 o2
  compare (VOrdinal _)                         _                                    = GT
  compare _                                    (VOrdinal _)                         = LT
  compare (VBANOp l1 c1 in1)                   (VBANOp l2 c2 in2)                   = cmp l1 l2 <> cmp c1 c2 <> cmp in1 in2
  compare (VBANOp _ _ _)                       (VGeometricSep _ _ _)                = GT
  compare (VGeometricSep _ _ _)                (VBANOp _ _ _)                       = LT
  compare (VBANOp _ _ _)                       (VCircleSep _ _)                     = GT
  compare (VCircleSep _ _)                     (VBANOp _ _ _)                       = LT
  compare (VBANOp _ _ _)                       (VAngleSep _)                        = GT
  compare (VAngleSep _)                        (VBANOp _ _ _)                       = LT
  compare (VBANOp _ _ _)                       (VHyperSep _ _ _)                    = GT
  compare (VHyperSep _ _ _)                    (VBANOp _ _ _)                       = LT
  compare (VBANOp _ _ _)                       (VSep _)                             = GT
  compare (VSep _)                             (VBANOp _ _ _)                       = LT
  compare (VBANOp _ _ _)                       _                                    = GT
  compare _                                    (VBANOp _ _ _)                       = LT
  compare (VGeometricSep s1 c1 in1)            (VGeometricSep s2 c2 in2)            = cmp s1 s2 <> cmp c1 c2 <> cmp in1 in2
  compare (VGeometricSep s1 c1 in1)            (VCircleSep c2 in2)                  = cmp s1 CircleShape <> cmp c1 c2 <> cmp in1 in2
  compare (VCircleSep c1 in1)                  (VGeometricSep s2 c2 in2)            = cmp CircleShape s2 <> cmp c1 c2 <> cmp in1 in2
  compare (VGeometricSep _ _ _)                _                                    = GT
  compare _                                    (VGeometricSep _ _ _)                = LT
  compare (VCircleSep c1 in1)                  (VCircleSep c2 in2)                  = cmp c1 c2 <> cmp in1 in2
  compare (VCircleSep _ _)                     _                                    = GT
  compare _                                    (VCircleSep _ _)                     = LT
  compare (VAngleSep a1)                       (VAngleSep a2)                       = cmp a1 a2
  compare (VAngleSep _)                        _                                    = GT
  compare _                                    (VAngleSep _)                        = LT
  compare (VHyperSep c1 n1 in1)                (VHyperSep c2 n2 in2)                =
    if c1 == c2 then cmp n1 n2 <> cmp in1 in2
    else if c1 == '\\' && c2 == '/' then LT
    else GT
  compare (VHyperSep _ _ _)                    _                                    = GT
  compare _                                    (VHyperSep _ _ _)                    = LT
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
  compare VX                                   (VRng _)                             = LT
  compare (VRng _)                             VX                                   = GT
  compare (VInt v1)                            (VInt v2)                            = cmp v1 v2 
  compare (VInt _)                             (VHO _ _)                            = LT
  compare (VInt _)                             (VRng _)                             = LT
  compare (VHO _ _)                            (VInt _)                             = GT
  compare (VHO _ _)                            (VRng _)                             = GT
  compare (VRng _)                             (VInt _)                             = GT
  compare (VRng _)                             (VHO _ _)                            = LT
  compare (VHO xs h1)                          (VHO ys h2)                          = cmp h1 h2 <> cmp (length xs) (length ys) <> cmp xs ys
  compare (VRng rd1) (VRng rd2) =
    cmp (rngStart rd1) (rngStart rd2) <>
    cmp (rngEnd rd1) (rngEnd rd2) <>
    cmp (rngStep rd2) (rngStep rd1) <>
    cmp (rngKind rd1) (rngKind rd2) <>
    cmp (fmap (\(h,_,_) -> h) (rngHyperOp rd1)) (fmap (\(h,_,_) -> h) (rngHyperOp rd2))
  compare (VChain b1 h1) (VChain b2 h2) = cmp (length b1) (length b2) <> cmp b1 b2 <> cmp h1 h2
  compare (VChain _ _) (VList _) = GT
  compare (VList _) (VChain _ _) = LT
  compare (VChain _ _) _ = GT
  compare _ (VChain _ _) = LT
  compare (VList xs) (VList ys) = cmp (length xs) (length ys) <> cmp xs ys
  compare (VList _) _ = GT
  compare _ (VList _) = LT 
  compare VSegmentSep VSegmentSep = EQ
  compare VSegmentSep _ = GT
  compare _ VSegmentSep = LT
  compare (VEll e1) (VEll e2) = cmp e1 e2
  compare (VEll _) _          = LT
  compare _ (VEll _)          = GT

 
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

data HODisplayMode
  = HOArrows    -- Default: arrow+superscript (↑ⁿ⁻²)
  | HOText      -- Use '(HO: n)' notation instead of arrow+superscript
  | HOCanon     -- Use grandpascorpion/canon hyperoperators up to level 50 (<^> .. ~~~~~^~~~~~)
  deriving (Eq, Show, Read, Enum, Bounded, Ord)

data DisplayConfig = DisplayConfig
  { commaMode                 :: CommaMode
  , inNestedArray             :: Bool
  , hoDisplayMode             :: HODisplayMode
  , cfgMaxRangeTermsDisplayed :: Int
  } deriving (Eq, Show, Read)

defaultDisplayConfig :: DisplayConfig
defaultDisplayConfig = DisplayConfig
  { commaMode                 = CommaNoArray
  , inNestedArray             = False
  , hoDisplayMode             = HOArrows
  , cfgMaxRangeTermsDisplayed = 10
  }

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
    where op = showHOConfig cfg h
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
            VInt hv -> if needsHOArgParens (VInt hv) v then wrapVal cfg v else showVal cfg v
            _       -> if isSimpleXTerm v then showVal cfg v else wrapVal cfg v
          showArg v                             = if isFactorial v then showVal cfg v else if isRange v || needsHOArgParens h v then wrapVal cfg v else showVal cfg v
          e                                     = last xs

  VWeakHO xs h -> case xs of
    []  -> "(Weak HO: empty)"
    [x] -> showVal cfg x
    _   ->
      let op = showWeakHOConfig cfg h
          showWeakArg v =
            if isFactorial v then showVal cfg v
            else if isRange v || needsHOArgParens h v then wrapVal cfg v
            else showVal cfg v
      in intercalate (" " ++ op ++ " ") (map showWeakArg xs)

  VDivSeq fs off cnt ->
    let useCommas = commaMode cfg /= CommaAllDisabled
        maxT      = fromIntegral (max 2 (cfgMaxRangeTermsDisplayed cfg)) :: Integer
        showDivAt i = formatInt useCommas (kthDivisorMixedRadix i fs)
    in if cnt <= 0
         then "[]"
         else if cnt <= maxT
           then "[" ++ intercalate ", " [showDivAt (off + i) | i <- [0 .. cnt - 1]] ++ "]"
           else let headN   = (maxT + 1) `div` 2
                    tailN   = max 1 (maxT - headN)
                    omitted = cnt - headN - tailN
                    pref    = intercalate ", " [showDivAt (off + i) | i <- [0 .. headN - 1]]
                    suff    = intercalate ", " [showDivAt (off + cnt - tailN + i) | i <- [0 .. tailN - 1]]
                in "[" ++ pref ++ ", ... (" ++ formatInt useCommas omitted ++ " more terms), " ++ suff ++ "]"

  VPrimeSeq off cnt ->
    let useCommas = commaMode cfg /= CommaAllDisabled
        maxT      = fromIntegral (max 2 (cfgMaxRangeTermsDisplayed cfg)) :: Integer
    in if cnt <= 0
         then "[]"
         else if cnt <= maxT
           then "[" ++ intercalate ", " (map (formatInt useCommas) (take (fromIntegral cnt) (drop (fromIntegral off) infinitePrimes))) ++ "]"
           else let headN   = (maxT + 1) `div` 2
                    tailN   = max 1 (maxT - headN)
                    omitted = cnt - headN - tailN
                    prefPs  = take (fromIntegral headN) (drop (fromIntegral off) infinitePrimes)
                    pref    = intercalate ", " (map (formatInt useCommas) prefPs)
                in if off + cnt <= 100000
                     then let suffPs = take (fromIntegral tailN) (drop (fromIntegral (off + cnt - tailN)) infinitePrimes)
                              suff   = intercalate ", " (map (formatInt useCommas) suffPs)
                          in "[" ++ pref ++ ", ... (" ++ formatInt useCommas omitted ++ " more terms), " ++ suff ++ "]"
                     else "[" ++ pref ++ ", ... (" ++ formatInt useCommas (cnt - headN) ++ " more terms)]"

  VRng rd -> case rngHyperOp rd of
    Just (h, tl, unk) -> case rngStart rd of
      Just bV | h == hoMult, bV == i1, rngStep rd == i1, rngKind rd == ArithmeticRange ->
        getFactorialRep (VRng rd)
      _ | not (null tl) -> (showVal cfg $ VHO tl h) ++ if unk then "(?)" else ""
        | otherwise     -> "(VRng: from " ++ maybe "(unset)" (showVal cfg) (rngStart rd) ++ " to " ++ showVal cfg (rngEnd rd) ++ ", HO: " ++ showVal cfg h ++ ")"
    Nothing ->
      "(VRng placeholder: from " ++ maybe "(unset)" (showVal cfg) (rngStart rd) ++ " to " ++ showVal cfg (rngEnd rd) ++ " with " ++ increment ++ showVal cfg (rngStep rd) ++ ", HO: unset)"
    where increment = if rngKind rd == ArithmeticRange then "step: " else "term ratio: "
          getFactorialRep val' =
            let (base, depth) = unwrapFactorialChain val'
            in formatFactorialDisplay cfg base (VInt depth)

  VFactIter base countVal            -> formatFactorialDisplay cfg base countVal

  VFuncIter base iters               -> showVal cfg base ++ " (iterated " ++ showVal cfg iters ++ " times)"

  VList xs                           ->
    let maxT = max 2 (cfgMaxRangeTermsDisplayed cfg)
        len  = length xs
    in if len <= maxT
       then "[" ++ intercalate ", " (map (showVal cfg) xs) ++ "]"
       else let headN   = (maxT + 1) `div` 2
                tailN   = max 1 (maxT - headN)
                omitted = len - headN - tailN
                pref    = intercalate ", " (map (showVal cfg) (take headN xs))
                suff    = intercalate ", " (map (showVal cfg) (drop (len - tailN) xs))
            in "[" ++ pref ++ ", ... (" ++ show omitted ++ " more terms), " ++ suff ++ "]"

  VChain bs hs                       -> formatChain cfg bs hs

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

  VHyperSep c count lvls
    | null lvls ->
        if count >= 1 && count <= 3
        then replicate (fromIntegral count) c
        else if count > 3
        then [c] ++ integerSubscriptRep count
        else [c]
    | otherwise ->
        let baseStr = if count == 1 then [c]
                      else if count >= 2 && count <= 3 then replicate (fromIntegral count) c
                      else [c] ++ integerSubscriptRep count
            content = case lvls of
                        [VArNo inner _] ->
                          let innerCfg = cfg { inNestedArray = True }
                          in formatArrayTermsConfig innerCfg inner
                        _ -> formatSepTermsConfig cfg lvls
        in baseStr ++ "⟨" ++ content ++ "⟩"

  VAngleSep lvls                     ->
    let content = case lvls of
                    [VArNo inner _] ->
                      let innerCfg = cfg { inNestedArray = True }
                      in formatArrayTermsConfig innerCfg inner
                    _ -> formatSepTermsConfig cfg lvls
    in "⟨" ++ content ++ "⟩"

  VCircleSep count lvls
    | null lvls ->
        if count >= 1 && count <= 3
        then replicate (fromIntegral count) '○'
        else "○" ++ integerSubscriptRep count
    | otherwise ->
        let circStr = if count == 1 then "○"
                      else if count >= 2 && count <= 3 then replicate (fromIntegral count) '○'
                      else "○" ++ integerSubscriptRep count
            content = case lvls of
                        [VArNo inner _] ->
                          let innerCfg = cfg { inNestedArray = True }
                          in formatArrayTermsConfig innerCfg inner
                        _ -> formatSepTermsConfig cfg lvls
        in circStr ++ "⟨" ++ content ++ "⟩"

  VGeometricSep shape count lvls
    | null lvls ->
        let sym = shapeSymbol shape
        in if count >= 1 && count <= 3
           then concat (replicate (fromIntegral count) sym)
           else sym ++ integerSubscriptRep count
    | otherwise ->
        let sym = shapeSymbol shape
            shpStr = if count == 1 then sym
                     else if count >= 2 && count <= 3 then concat (replicate (fromIntegral count) sym)
                     else sym ++ integerSubscriptRep count
            content = case lvls of
                        [VArNo inner _] ->
                          let innerCfg = cfg { inNestedArray = True }
                          in formatArrayTermsConfig innerCfg inner
                        _ -> formatSepTermsConfig cfg lvls
        in shpStr ++ "⟨" ++ content ++ "⟩"

  VSegmentSep -> "|"

  VBANOp lvl count lvls ->
    case banOpSymbol lvl of
      Just sym ->
        if null lvls
        then if count >= 1 && count <= 3
             then concat (replicate (fromIntegral count) sym)
             else sym ++ integerSubscriptRep count
        else
          let symStr = if count == 1 then sym
                       else if count >= 2 && count <= 3 then concat (replicate (fromIntegral count) sym)
                       else sym ++ integerSubscriptRep count
              content = case lvls of
                          [VArNo inner _] ->
                            let innerCfg = cfg { inNestedArray = True }
                            in formatArrayTermsConfig innerCfg inner
                          _ -> formatSepTermsConfig cfg lvls
          in symStr ++ "⟨" ++ content ++ "⟩"
      Nothing ->
        let lvlStr = "\\" ++ integerSuperscriptRep lvl
            cntStr = if count == 1 then "" else integerSubscriptRep count
        in if null lvls
           then lvlStr ++ cntStr
           else
             let content = case lvls of
                             [VArNo inner _] ->
                               let innerCfg = cfg { inNestedArray = True }
                               in formatArrayTermsConfig innerCfg inner
                             _ -> formatSepTermsConfig cfg lvls
             in lvlStr ++ cntStr ++ "⟨" ++ content ++ "⟩"

  VOrdinal ord -> showOrdinal ord

  VFGH idx base ->
    let baseStr = showVal cfg base
    in formatFGHPrefix cfg idx ++ "(" ++ baseStr ++ ")"

  VFGHIter idx base totalApps ->
    let baseStr = showVal cfg base
        pref = formatFGHPrefix cfg idx
    in case totalApps of
         VInt 1 -> pref ++ "(" ++ baseStr ++ ")"
         VInt 2 -> pref ++ "(" ++ pref ++ "(" ++ baseStr ++ "))"
         VInt k | k >= 3 ->
           let subStr = formatFGHIdx cfg idx
           in "f" ++ integerSuperscriptRep k ++ "_" ++ subStr ++ "(" ++ baseStr ++ ")"
         _ ->
           let subStr = formatFGHIdx cfg idx
           in "f^{" ++ showVal cfg totalApps ++ "}_" ++ subStr ++ "(" ++ baseStr ++ ")"

showOrdinal :: Ordinal -> String
showOrdinal (OrdInt n) = formatInt True n
showOrdinal OrdOmega = "ω"
showOrdinal OrdEpsilon0 = "ε₀"
showOrdinal OrdZeta0 = "ζ₀"
showOrdinal OrdEta0 = "η₀"
showOrdinal OrdGamma0 = "Γ₀"
showOrdinal (OrdPhi args) = "φ(" ++ intercalate ", " (map showOrdinal args) ++ ")"
showOrdinal (OrdPoly base pairs) =
  let showTerm (deg, coeff)
        | deg == 0  = show coeff
        | deg == 1  =
            let bStr = showOrdinal base
            in if coeff == 1 then bStr else bStr ++ "·" ++ show coeff
        | otherwise =
            let bStr = showOrdinal base ++ integerSuperscriptRep deg
            in if coeff == 1 then bStr else bStr ++ "·" ++ show coeff
  in intercalate " + " (map showTerm pairs)
showOrdinal (OrdAdd a b) = showOrdinal a ++ " + " ++ showOrdinal b
showOrdinal (OrdMul a b) = showOrdinal a ++ "·" ++ showOrdinal b
showOrdinal (OrdHO h args)
  | h == hoTet  = intercalate " ↑↑ " (map showOrdinal args)
  | h == hoPent = intercalate " ↑↑↑ " (map showOrdinal args)
  | isInteger h =
      let lvl = getIntegerValue h
      in if lvl == 4 then intercalate " ↑↑ " (map showOrdinal args)
         else if lvl == 5 then intercalate " ↑↑↑ " (map showOrdinal args)
         else if lvl >= 6 && lvl <= 10 then intercalate (" ↑" ++ integerSuperscriptRep (lvl - 2) ++ " ") (map showOrdinal args)
         else if lvl > 10 then intercalate (" ⟨HO: " ++ formatInt True lvl ++ "⟩ ") (map showOrdinal args)
         else if lvl == 2 then intercalate "·" (map showOrdinal args)
         else intercalate " + " (map showOrdinal args)
  | otherwise   = intercalate (" ⟨HO: " ++ showVal defaultDisplayConfig h ++ "⟩ ") (map showOrdinal args)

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
      isLegn (VLegn {})          = True
      isLegn (VSep {})           = True
      isLegn (VHyperSep {})      = True
      isLegn (VAngleSep {})      = True
      isLegn (VCircleSep {})     = True
      isLegn (VGeometricSep {})  = True
      isLegn VSegmentSep         = True
      isLegn (VBANOp {})         = True
      isLegn _                   = False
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
  let isSep (VSep {})          = True
      isSep (VLegn {})         = True
      isSep (VHyperSep {})     = True
      isSep (VAngleSep {})     = True
      isSep (VCircleSep {})    = True
      isSep (VGeometricSep {}) = True
      isSep VSegmentSep        = True
      isSep _                  = False
      strs = map (showVal cfg) xs
      joinSepTerms [] = ""
      joinSepTerms [(_, s)] = s
      joinSepTerms ((v1, s1):(v2, s2):rest) =
        let sep = if v1 == VSegmentSep || v2 == VSegmentSep then " "
                  else if isSep v1 || isSep v2 then " " else ","
        in s1 ++ sep ++ joinSepTerms ((v2, s2):rest)
  in joinSepTerms (zip xs strs)

needsHOArgParens :: Value -> Value -> Bool
needsHOArgParens h v = case v of
  VHO ys hI -> case h of
    VInt hv -> case hI of
      VInt hv' -> case () of
        _ | isSimpleXTerm v -> False
          | hv == 1, hv' == 2 -> False
          | hv == 1 || hv == 2, hv < hv', hv' >= 3 -> False
          | hv /= 3, length ys == 2, isInteger (head ys), isInteger (head (tail ys)), hI == hoExp -> False
          | otherwise -> True
      _ -> not (isSimpleXTerm v)
    _ -> not (isSimpleXTerm v)
  VWeakHO _ _ -> True
  VChain {} -> True
  VRng {}   -> True
  _         -> False

formatChainTerm :: DisplayConfig -> [Value] -> Value -> String
formatChainTerm cfg _ b | isEllipsis b = showVal cfg b
formatChainTerm cfg adjHs b =
  if any (`needsHOArgParens` b) adjHs
  then wrapVal cfg b
  else showVal cfg b

formatChain :: DisplayConfig -> [Value] -> [Value] -> String
formatChain cfg bs hs = case bs of
  (b : VEll (Just repVal) : es) | not (null es), all (\h -> h == VInt 3 || h == hoExp) hs ->
    let (repStr, totStr) = case repVal of
          VList [repCount, totalCount] -> (showVal cfg repCount, showVal cfg totalCount)
          VInt k                       -> (show (k - 1), show (k + fromIntegral (length es)))
          other                        -> (showVal cfg other, showVal cfg other)
    in formatChainTerm cfg [hoExp] b ++ " ^ ... (repeated " ++ repStr ++ " more times) ... ^ " ++ intercalate " ^ " (map (formatChainTerm cfg [hoExp]) es) ++ " (" ++ totStr ++ " in total)"
  _ | not (null hs), all (== head hs) hs, head hs > hoExp, not (any isEllipsis bs)
    , let n = length bs
          maxT = max 4 (cfgMaxRangeTermsDisplayed cfg)
          unifThresh = if cfgMaxRangeTermsDisplayed cfg == 10 then 7 else maxT + 1
      in n >= unifThresh ->
    let n = length bs
        opStr = formatChainOp cfg (head hs)
        maxT = max 4 (cfgMaxRangeTermsDisplayed cfg)
        headN = if cfgMaxRangeTermsDisplayed cfg == 10 then 2 else max 2 ((maxT + 1) `div` 2)
        tailN = if cfgMaxRangeTermsDisplayed cfg == 10 then 2 else max 2 (maxT - headN)
        fmt = formatChainTerm cfg [head hs]
        prefStr = intercalate (" " ++ opStr ++ " ") (map fmt (take headN bs))
        suffStr = intercalate (" " ++ opStr ++ " ") (map fmt (drop (n - tailN) bs))
    in prefStr ++ " ... " ++ suffStr
  _ ->
    let n = length bs
        m = length hs
        hsExpanded = if m == 0 then replicate (max 0 (n - 1)) (VInt 3)
                     else if m == 1 then replicate (max 0 (n - 1)) (head hs)
                     else if m < n - 1 then take (n - 1) (cycle hs)
                     else take (n - 1) hs
        maxT = max 4 (cfgMaxRangeTermsDisplayed cfg)
        threshold = if cfgMaxRangeTermsDisplayed cfg == 10 then 8 else maxT
    in if n <= threshold || any isEllipsis bs
       then formatFullChain cfg bs hsExpanded
       else case detectRepeatedHOs hsExpanded of
              Just (patLen, reps) | detectPeriod hsExpanded == 0 ->
                formatRepeatedHOChain cfg bs hsExpanded patLen reps maxT
              _ -> formatTruncatedChain cfg bs hsExpanded

detectRepeatedHOs :: Eq a => [a] -> Maybe (Int, Int)
detectRepeatedHOs [] = Nothing
detectRepeatedHOs hs
  | all (== head hs) hs = Nothing
  | otherwise =
      case [ (patLen, reps)
           | patLen <- [1 .. min 8 (length hs `div` 2)]
           , let pat = take patLen hs
           , patLen == 1 || not (all (== head pat) pat)
           , let reps = countPrefixReps pat hs
           , reps >= 2
           , patLen * reps > 9
           ] of
        (res:_) -> Just res
        []      -> Nothing
  where
    countPrefixReps _ [] = 0
    countPrefixReps pat xs =
      let k = length pat
      in if length xs >= k && take k xs == pat
           then 1 + countPrefixReps pat (drop k xs)
           else 0

adjChainHOs :: [Value] -> Int -> [Value]
adjChainHOs hs i = [hs !! (i - 1) | i > 0, i - 1 < length hs] ++ [hs !! i | i >= 0, i < length hs]

formatRepeatedHOChain :: DisplayConfig -> [Value] -> [Value] -> Int -> Int -> Int -> String
formatRepeatedHOChain cfg bs hs patLen reps maxT =
  let fmtAt idx b = formatChainTerm cfg (adjChainHOs hs idx) b
      prefixStr = concat [fmtAt i (bs !! i) ++ " " ++ formatChainOp cfg (hs !! i) ++ " " | i <- [0 .. patLen - 1]]
                  ++ fmtAt patLen (bs !! patLen)
      hoWord    = if patLen == 1 then "HO" else "HOs"
      msg       = " (repeat last " ++ show patLen ++ " " ++ hoWord ++ " " ++ show (reps - 1) ++ " times)"
      remIdx    = patLen * reps
      remHs     = drop remIdx hs
      remBs     = drop (remIdx + 1) bs
      tailMax   = max 2 (maxT - patLen - 1)
      pairs     = zip3 [remIdx + 1 ..] remHs remBs
  in if null pairs
     then prefixStr ++ msg
     else if length pairs <= tailMax
          then prefixStr ++ msg ++ concat [" " ++ formatChainOp cfg h ++ " " ++ fmtAt idx b | (idx, h, b) <- pairs]
          else let tHead   = if maxT == 10 then 2 else max 1 (tailMax `div` 2)
                   tTail   = if maxT == 10 then 2 else max 1 (tailMax - tHead)
                   headStr = concat [" " ++ formatChainOp cfg h ++ " " ++ fmtAt idx b | (idx, h, b) <- take tHead pairs]
                   tailStr = concat [" " ++ formatChainOp cfg h ++ " " ++ fmtAt idx b | (idx, h, b) <- drop (length pairs - tTail) pairs]
               in prefixStr ++ msg ++ headStr ++ " ..." ++ tailStr

formatFullChain :: DisplayConfig -> [Value] -> [Value] -> String
formatFullChain cfg bs0 hs0 = go Nothing bs0 hs0
  where
    go _ [] _ = ""
    go mLeft [b] _ = formatChainTerm cfg (maybe [] (:[]) mLeft) b
    go mLeft (b:bs) (h:hs) =
      let sep = if isEllipsis b then " " else " " ++ formatChainOp cfg h ++ " "
          adj = maybe [] (:[]) mLeft ++ [h | not (isEllipsis b)]
      in formatChainTerm cfg adj b ++ sep ++ go (Just h) bs hs
    go mLeft (b:_) [] = formatChainTerm cfg (maybe [] (:[]) mLeft) b

formatTruncatedChain :: DisplayConfig -> [Value] -> [Value] -> String
formatTruncatedChain cfg bs hs =
  let n = length bs
      p = detectPeriod hs
      maxT = max 4 (cfgMaxRangeTermsDisplayed cfg)
      isDefaultLimit = cfgMaxRangeTermsDisplayed cfg == 10
      prefixLen = if not isDefaultLimit then min (n - 2) (max 1 ((maxT + 1) `div` 2))
                  else if p >= 2 && p <= 4 then min (2 * p) (n - 2)
                  else if n >= 10 && all (\h -> h == VInt 3 || h == hoExp) hs then 4
                  else 3
      prefixIdxBs = zip [0 ..] (take prefixLen bs)
      prefixH = take prefixLen hs
      suffixLen = if not isDefaultLimit then min (n - prefixLen) (max 1 (maxT - prefixLen))
                  else if p >= 2 && p <= 4 then 2
                  else if not (null hs) && last hs == VInt 3 && not (all (== head hs) hs) then 3
                  else 2
      suffixStart = n - suffixLen
      suffixIdxBs = zip [suffixStart ..] (drop suffixStart bs)
      suffixH = drop (n - 1 - suffixLen) hs
      fmtAt idx b = formatChainTerm cfg (adjChainHOs hs idx) b
      omitted = n - prefixLen - suffixLen
      ellStr = if p >= 2 && p <= 4 then "… (" ++ show omitted ++ " more terms) " else "...  "
      prefixStr = concat [fmtAt idx b ++ " " ++ formatChainOp cfg h ++ " " | ((idx, b), h) <- zip prefixIdxBs prefixH]
      suffixStr = case () of
        _ | p >= 2 && p <= 4, [(idx1, b1), (idx2, b2)] <- suffixIdxBs, [h_before, h] <- suffixH ->
            formatChainOp cfg h_before ++ " " ++ fmtAt idx1 b1 ++ " " ++ formatChainOp cfg h ++ " " ++ fmtAt idx2 b2
          | p >= 2 && p <= 4, [(idx1, b1), (idx2, b2)] <- suffixIdxBs, [h] <- drop (n - 2) hs ->
            fmtAt idx1 b1 ++ " " ++ formatChainOp cfg h ++ " " ++ fmtAt idx2 b2
          | all (== head hs) hs, ((i_first, b_first) : ib_rest) <- suffixIdxBs, h_rest <- drop (n - length suffixIdxBs) hs ->
            fmtAt i_first b_first ++ concat [" " ++ formatChainOp cfg h ++ " " ++ fmtAt idx b | (h, (idx, b)) <- zip h_rest ib_rest]
          | ((i_first, b_first) : ib_rest) <- suffixIdxBs, (h_before : h_rest) <- suffixH ->
            formatChainOp cfg h_before ++ " " ++ fmtAt i_first b_first ++
              concat [" " ++ formatChainOp cfg h ++ " " ++ fmtAt idx b | (h, (idx, b)) <- zip h_rest ib_rest]
          | otherwise -> intercalate " " [fmtAt idx b | (idx, b) <- suffixIdxBs]
  in prefixStr ++ ellStr ++ suffixStr

detectPeriod :: Eq a => [a] -> Int
detectPeriod xs =
  if all (== head xs) xs then 0
  else
    let maxP = min 5 (length xs `div` 2)
        isP p = p >= 2 && all (\i -> xs !! i == xs !! (i `mod` p)) [0 .. min 20 (length xs - 1)]
    in case [p | p <- [2..maxP], isP p] of
         (p:_) -> p
         []    -> 0

-- | Hyperoperator display strings (levels 0-50) from https://github.com/grandpascorpion/canon
canonHyperOpStrings :: [String]
canonHyperOpStrings =
  [ "", "+", "*", "^", "<^>", "<<^>>", "<<<^>>>", "<<<<^>>>>", "<<<<<^>>>>>", "|<^>|"             -- 0-9
  , "~^~", "~<^>~", "~<<^>>~", "~<<<^>>>~", "~<<<<^>>>>~"                                         -- 10-14
  , "~|^|~", "~|<^>|~", "~|<<^>>|~", "~|<<<^>>>|~", "~|<<<<^>>>>|~"                               -- 15-19
  , "~~^~~", "~~<^>~~", "~~<<^>>~~", "~~<<<^>>>~~", "~~<<<<^>>>>~~"                               -- 20-24
  , "~~|^|~~", "~~|<^>|~~", "~~|<<^>>|~~", "~~|<<<^>>>|~~", "~~|<<<<^>>>>|~~"                     -- 25-29
  , "~~~^~~~", "~~~<^>~~~", "~~~<<^>>~~~", "~~~<<<^>>>~~~", "~~~<<<<^>>>>~~~"                     -- 30-34
  , "~~~|^|~~~", "~~~|<^>|~~~", "~~~|<<^>>|~~~", "~~~|<<<^>>>|~~~", "~~~|<<<<^>>>>|~~~"           -- 35-39
  , "~~~~^~~~~", "~~~~<^>~~~~", "~~~~<<^>>~~~~", "~~~~<<<^>>>~~~~", "~~~~<<<<^>>>>~~~~"           -- 40-44
  , "~~~~|^|~~~~", "~~~~|<^>|~~~~", "~~~~|<<^>>|~~~~", "~~~~|<<<^>>>|~~~~", "~~~~|<<<<^>>>>|~~~~" -- 45-49
  , "~~~~~^~~~~~"                                                                                 -- 50
  ]

canonHyperOpAt :: Integer -> Maybe String
canonHyperOpAt n
  | n >= 1 && n <= 50    = Just (canonHyperOpStrings !! fromIntegral n)
  | n >= 51 && n <= 1000 = Just (genHigherCanon n)
  | otherwise            = Nothing
  where
    genHigherCanon k =
      let (q500, r500) = k `divMod` 500
          (q100, r100) = r500 `divMod` 100
          (q50,  r50)  = r100 `divMod` 50
          (q10,  r10)  = r50 `divMod` 10
          prefix = replicate (fromIntegral q500) '@'
                ++ replicate (fromIntegral q100) '#'
                ++ replicate (fromIntegral q50) '='
                ++ replicate (fromIntegral q10) '~'
          core = if r10 == 0 then "^" else canonHyperOpStrings !! fromIntegral r10
      in prefix ++ core ++ reverse prefix

formatChainOp :: DisplayConfig -> Value -> String
formatChainOp cfg (VInt n)
  | n == (-5)                   = "mod"
  | n == (-4)                   = "log"
  | n == (-3)                   = "√"
  | n == (-2)                   = "/"
  | n == (-1)                   = "-"
  | n == 0                      = "(HO: 0)"
  | n == 1                      = "+"
  | n == 2                      = "*"
  | n == 3                      = "^"
  | hoDisplayMode cfg == HOCanon, Just sym <- canonHyperOpAt n = sym
  | n == 4                      = "^^"
  | n == 5                      = "^^^"
  | n == 6                      = "^^^^"
  | hoDisplayMode cfg == HOText = "(HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) n ++ ")"
  | n > 6 && n <= 1000000000    = upArrow ++ integerSuperscriptRep (n - 2)
  | otherwise                   = "(HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) n ++ ")"
formatChainOp cfg (VLegn isOp lvl cnt) = showLegionRep cfg isOp lvl cnt
formatChainOp cfg other = "(HO: " ++ showVal cfg other ++ ")"

showHO :: Value -> String
showHO = showHOConfig defaultDisplayConfig

showHOConfig :: DisplayConfig -> Value -> String
showHOConfig cfg (VInt x)
  | x == (-5)                   = "mod"
  | x == (-4)                   = "log"
  | x == (-3)                   = "√"
  | x == (-2)                   = "/"
  | x == (-1)                   = "-"
  | x == 0                      = "(HO: 0)"
  | x == 1                      = "+" -- turn this into a map
  | x == 2                      = "*"
  | x == 3                      = "^"
  | hoDisplayMode cfg == HOCanon, Just sym <- canonHyperOpAt x = sym
  | x == 4                      = upArrow ++ upArrow -- "^^"
  | x == 5                      = upArrow ++ upArrow ++ upArrow --  "^^^"
  | x == 6                      = upArrow ++ upArrow ++ upArrow ++ upArrow -- "^^^^"
  | hoDisplayMode cfg == HOText = "(HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) x ++ ")"
  | x > 6 && x <= 1000000000    = multiArrow (x - 2)  -- "<" ++ show x ++ ">"
  | otherwise                   = "(HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) x ++ ")"
showHOConfig cfg (VLegn isOp lvl cnt) = showLegionRep cfg isOp lvl cnt
showHOConfig cfg h                  = "(HO: " ++ showVal cfg h ++ ")"

showWeakHOConfig :: DisplayConfig -> Value -> String
showWeakHOConfig cfg (VInt x)
  | hoDisplayMode cfg == HOText = "(weak HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) x ++ ")"
  | x == 5                      = "↓↓↓"
  | x == 6                      = "↓↓↓↓"
  | x > 6 && x <= 1000000000    = "↓" ++ integerSuperscriptRep (x - 2)
  | otherwise                   = "(weak HO: " ++ formatInt (commaMode cfg /= CommaAllDisabled) x ++ ")"
showWeakHOConfig cfg h          = "(weak HO: " ++ showVal cfg h ++ ")"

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
    filter (/= "fI") [d : trail | d <- digitChars, trail <- M.keys digitTrailModeMap] ++ [d : trail | d <- powerChars, trail <- M.keys powerTrailModeMap]

validInitialPhonemeSet :: S.Set String
validInitialPhonemeSet = S.fromList $ ["xy", "jy", "gy", "py", "zy", "ty", "sy", "fy", "fY"] ++ (map (\d -> [d] ++ asIsVowel) (M.keys digitMap)) ++ (map (\p -> [p] ++ powAsIsVowel) (M.keys powerMap))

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
multiArrow n
  | n < 0     = "(HO: " ++ show (n + 2) ++ ")"
  | otherwise = (integerSuperscriptRep n) ++ upArrow

convertToDigits :: Integer -> [Int]
convertToDigits n
  | n == 0    = [0]
  | n < 0     = convertToDigits (abs n)
  | otherwise = reverse $ digits n
  where digits 0 = []
        digits v = fromIntegral (mod v 10) : digits (div v 10)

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
hoMod, hoLog, hoRoot, hoDiv, hoSub, hoAdd, hoMult, hoExp, hoTet, hoPent, hoSext :: Value
hoMod  = VInt (-5)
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

isRange (VRng _) = True
isRange _        = False

isFactorial (VRng rd) = case rngHyperOp rd of
  Just (h, _, _) -> h == hoMult && rngStart rd == Just i1 && rngStep rd == i1 && rngKind rd == ArithmeticRange
  Nothing        -> False
isFactorial (VFactIter _ _) = True
isFactorial _    = False

unwrapFactorialChain :: Value -> (Value, Integer)
unwrapFactorialChain v@(VRng rd)
  | isFactorial v =
      let (base, depth) = unwrapFactorialChain (rngEnd rd)
      in (base, depth + 1)
unwrapFactorialChain (VFactIter base (VInt k)) = (base, k)
unwrapFactorialChain v = (v, 0)

formatFactorialDisplay :: DisplayConfig -> Value -> Value -> String
formatFactorialDisplay cfg base (VInt k)
  | k >= 1 && k <= 5 = baseStr ++ replicate (fromIntegral k) '!'
  | otherwise        = baseStr ++ "!{" ++ showVal cfg (VInt k) ++ "}"
  where baseStr = if isInteger base then showVal cfg base else wrapVal cfg base
formatFactorialDisplay cfg base countVal =
  baseStr ++ "!{" ++ showVal cfg countVal ++ "}"
  where baseStr = if isInteger base then showVal cfg base else wrapVal cfg base

formatFGHIdx :: DisplayConfig -> Value -> String
formatFGHIdx cfg idx =
  let ordStr = case idx of
                 VOrdinal ord -> showOrdinal ord
                 VInt n       -> show n
                 other        -> showVal cfg other
      isCompound = case idx of
                     VOrdinal (OrdPoly _ ps) | length ps >= 2 -> True
                     VOrdinal (OrdPoly _ [(_, c)]) | c > 1   -> True
                     VOrdinal (OrdPoly _ [(d, _)]) | d > 1   -> True
                     VOrdinal (OrdAdd _ _)                   -> True
                     VOrdinal (OrdMul _ _)                   -> True
                     VOrdinal (OrdHO _ _)                    -> True
                     _                                       -> False
  in if isCompound then "(" ++ ordStr ++ ")" else ordStr

formatFGHPrefix :: DisplayConfig -> Value -> String
formatFGHPrefix cfg idx = "f_" ++ formatFGHIdx cfg idx

isDimSep :: Value -> Bool
isDimSep (VLegn False _ _)       = True
isDimSep (VSep _)                = True
isDimSep (VHyperSep _ _ _)       = True
isDimSep (VAngleSep _)           = True
isDimSep (VCircleSep _ _)        = True
isDimSep (VGeometricSep _ _ _)   = True
isDimSep VSegmentSep             = True
isDimSep (VBANOp _ _ _)           = True
isDimSep _                       = False

isBEAFNestedSep :: Value -> Bool
isBEAFNestedSep (VSep lvls) = any isDimSep lvls
isBEAFNestedSep _           = False

isHyperSepVal :: Value -> Bool
isHyperSepVal (VHyperSep _ _ _) = True
isHyperSepVal _                 = False

isAngleSepVal :: Value -> Bool
isAngleSepVal (VAngleSep _) = True
isAngleSepVal _             = False

isCircleSepVal :: Value -> Bool
isCircleSepVal (VCircleSep _ _) = True
isCircleSepVal _                = False

isGeometricSepVal :: Value -> Bool
isGeometricSepVal (VGeometricSep _ _ _) = True
isGeometricSepVal _                     = False

isBirdSep :: Value -> Bool
isBirdSep (VHyperSep _ _ _)     = True
isBirdSep (VAngleSep _)         = True
isBirdSep (VCircleSep _ _)      = True
isBirdSep (VGeometricSep _ _ _) = True
isBirdSep VSegmentSep           = True
isBirdSep (VBANOp _ _ _)          = True
isBirdSep v@(VSep _)            = not (isBEAFNestedSep v)
isBirdSep _                     = False

isRepetitionRange :: Value -> Bool
isRepetitionRange (VRng rd) = rngStep rd == i0 || (isJust (rngStart rd) && rngStart rd == Just (rngEnd rd))
isRepetitionRange _         = False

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

isInvalidHORep h    = isNegative h && h /= hoSub && h /= hoDiv && h /= hoRoot && h /= hoLog && h /= hoMod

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
getRangeBegin (VRng rd) = rngStart rd
getRangeBegin v         = error $ "Logic error: getRangeBegin called with non-range: " ++ show v

getRangeEnd :: Value -> Value
getRangeEnd (VRng rd) = rngEnd rd
getRangeEnd v         = error $ "Logic error: getRangeEnd called with non-range: " ++ show v

getRangeIncrement :: Value -> Value
getRangeIncrement (VRng rd) = rngStep rd
getRangeIncrement v         = error $ "Logic error: getRangeIncrement called with non-range: " ++ show v

getRangeAPFlag :: Value -> Bool 
getRangeAPFlag (VRng rd) = rngKind rd == ArithmeticRange
getRangeAPFlag v         = error $ "Logic error: getRangeHyperOp called with non-range: " ++ show v

getRangeHyperOp :: Value -> Maybe Value
getRangeHyperOp (VRng rd) = fmap (\(h,_,_) -> h) (rngHyperOp rd)
getRangeHyperOp v         = error $ "Logic error: getRangeEnd called with non-range: " ++ show v

isIncompleteRange :: Value -> Bool
isIncompleteRange (VRng rd) = case rngHyperOp rd of
  Nothing           -> True
  Just (h, _, _)    -> h == hyperOpPlaceHolder
isIncompleteRange _         = False

getValueType :: Value -> String
getValueType VX                        = "Structural Variable X"
getValueType (VInt _)                = "Integer"
getValueType (VHO _ h) | h == hoMod  = "Mod Expr"
                       | h == hoLog  = "Log Expr"
                       | h == hoSub  = "Diff Expr"
                       | h == hoDiv  = "Quot Expr"
                       | h == hoRoot = "Root Expr"
                       | h == hoMult = "Prod Expr"
                       | otherwise   = "Hyper Expr"
getValueType (VRng rd)                 = (if rngKind rd == ArithmeticRange then "Arith" else "Geom") ++ " Range"
getValueType (VList _)                 = "List"
getValueType (VDivSeq _ _ _)           = "Lazy Divisor Sequence"
getValueType (VPrimeSeq _ _)           = "Lazy Prime Sequence"
getValueType (VWeakHO _ _)             = "Weak Hyper Expr"
getValueType (VEll _)                = "Ellipsis"
getValueType (VArNo _ _)             = "Array Notation"
getValueType (VSig _)                = "Sigma Expr"
getValueType (VLegn True _ _)        = "Legion Operator"
getValueType (VLegn False _ _)       = "Dimensional Separator"
getValueType (VSep _)                 = "Bird Array Separator"
getValueType (VHyperSep _ _ _)        = "Hyperseparator"
getValueType (VAngleSep _)            = "Angle-Bracketed Separator"
getValueType (VCircleSep _ _)         = "Circle Separator"
getValueType (VGeometricSep shape _ _) = shapeSymbol shape ++ " Geometric Separator"
getValueType VSegmentSep              = "Segment Separator '|'"
getValueType (VBANOp lvl _ _)            =
  case banOpSymbol lvl of
    Just sym -> sym ++ " (" ++ show lvl ++ "-Hyperseparator)"
    Nothing  -> "BAN " ++ show lvl ++ "-Hyperseparator"
getValueType (VOrdinal ord)           = "Transfinite Ordinal: " ++ showOrdinal ord
getValueType (VFGH _ _)               = "Fast-Growing Hierarchy (FGH)"
getValueType (VFactIter _ _)          = "Iterated Factorial"
getValueType (VFGHIter _ _ _)         = "Iterated FGH"
getValueType (VFuncIter _ _)          = "Iterated Array Function"
getValueType (VChain _ _)             = "Chain Expr"

---------------------------------------------------------------------------------
-- Range & List Inspection and Slicing Functions
---------------------------------------------------------------------------------

rangeDefaultStart :: RangeDef -> Value
rangeDefaultStart rd = case rngHyperOp rd of
  Nothing                                    -> VInt 1
  Just (h, _, _) | h == hoAdd || h == hoMult -> VInt 1
  _ -> case rngKind rd of
         ArithmeticRange -> VInt 2
         GeometricRange  -> VInt 2

rangeIsDescendingArith :: RangeDef -> Bool
rangeIsDescendingArith rd =
  let b = fromMaybe (rangeDefaultStart rd) (rngStart rd)
  in case (b, rngEnd rd, rngKind rd) of
       (VInt bI, VInt eI, ArithmeticRange) -> bI > eI
       _                                   -> False

rangeTerminalEnd :: RangeDef -> Value
rangeTerminalEnd rd =
  let b = Just (fromMaybe (rangeDefaultStart rd) (rngStart rd))
      e = rngEnd rd
      s = rngStep rd
  in case (b, e, s, rngKind rd) of
    (Just (VInt bI), VInt eI, VInt sI, ArithmeticRange)
      | sI > 0, bI <= eI ->
          let remVal = (eI - bI) `mod` sI
          in VInt (eI - remVal)
      | sI > 0, bI > eI ->
          let remVal = (bI - eI) `mod` sI
          in VInt (eI + remVal)
      | otherwise -> e

    (Just (VInt bI), VInt eI, VInt rI, GeometricRange)
      | rI >= 2, bI > 0, bI <= eI ->
          let go w | w * rI <= eI = go (w * rI)
                   | otherwise    = w
          in VInt (go bI)
      | otherwise -> e

    _ -> e

rangeTermCount :: RangeDef -> Maybe Integer
rangeTermCount rd = case rngTermCount rd of
  Just (VInt n) -> Just n
  _ ->
    let effectiveStart = fromMaybe (rangeDefaultStart rd) (rngStart rd)
    in case (effectiveStart, rngEnd rd, rngStep rd, rngKind rd) of
      (VInt bI, VInt eI, VInt sI, ArithmeticRange)
        | sI > 0, bI <= eI -> Just ((eI - bI) `div` sI + 1)
        | sI > 0, bI > eI  -> Just ((bI - eI) `div` sI + 1)
        | otherwise        -> Nothing
      (VInt bI, VInt eI, VInt rI, GeometricRange)
        | rI >= 2, bI > 0, bI <= eI ->
            let countTerms w cnt | w * rI <= eI = countTerms (w * rI) (cnt + 1)
                                 | otherwise    = cnt
            in Just (countTerms bI 1)
        | otherwise -> Nothing
      _ -> Nothing

rangeToValues :: Integer -> RangeDef -> Maybe [Value]
rangeToValues maxLimit rd = do
  cnt <- rangeTermCount rd
  if cnt > maxLimit
    then Nothing
    else
      let effectiveStart = fromMaybe (rangeDefaultStart rd) (rngStart rd)
      in case (effectiveStart, rangeTerminalEnd rd, rngStep rd, rngKind rd) of
        (VInt bI, VInt eI, VInt sI, ArithmeticRange)
          | sI > 0, bI <= eI -> Just [ VInt v | v <- [bI, bI + sI .. eI] ]
          | sI > 0, bI > eI  -> Just [ VInt v | v <- [bI, bI - sI .. eI] ]
        (VInt bI, VInt eI, VInt rI, GeometricRange)
          | rI >= 2, bI > 0, bI <= eI ->
              let gen w | w <= eI   = w : gen (w * rI)
                        | otherwise = []
              in Just (map VInt (gen bI))
        _ -> Nothing

rangeTakeFirst :: Integer -> RangeDef -> [Value]
rangeTakeFirst k rd
  | k <= 0 = []
  | otherwise =
      let k' = case rangeTermCount rd of
                 Just cnt -> min k cnt
                 Nothing  -> k
          b = fromMaybe (rangeDefaultStart rd) (rngStart rd)
          s = rngStep rd
          isDesc = rangeIsDescendingArith rd
      in case rngKind rd of
        ArithmeticRange ->
          case (b, s) of
            (VInt bI, VInt sI) ->
              let step = if isDesc then negate sI else sI
              in [ VInt (bI + i * step) | i <- [0 .. k' - 1] ]
            _ ->
              [ if i == 0 then b
                else if i == 1 then VHO [b, s] hoAdd
                else VHO [b, VHO [VInt i, s] hoMult] hoAdd
              | i <- [0 .. k' - 1] ]
        GeometricRange ->
          case (b, s) of
            (VInt bI, VInt rI) ->
              [ VInt (bI * (rI ^ i)) | i <- [0 .. k' - 1] ]
            _ ->
              [ if i == 0 then b
                else if i == 1 then VHO [b, s] hoMult
                else VHO [b, VHO [s, VInt i] hoExp] hoMult
              | i <- [0 .. k' - 1] ]

rangeTakeLast :: Integer -> RangeDef -> [Value]
rangeTakeLast k rd
  | k <= 0 = []
  | otherwise =
      let k' = case rangeTermCount rd of
                 Just cnt -> min k cnt
                 Nothing  -> k
          e' = rangeTerminalEnd rd
          s  = rngStep rd
          isDesc = rangeIsDescendingArith rd
      in case rngKind rd of
        ArithmeticRange ->
          case (e', s) of
            (VInt eI, VInt sI) ->
              let step = if isDesc then negate sI else sI
              in [ VInt (eI - (k' - 1 - i) * step) | i <- [0 .. k' - 1] ]
            _ ->
              [ if i == k' - 1 then e'
                else if (k' - 1 - i) == 1 then VHO [e', s] hoSub
                else VHO [e', VHO [VInt (k' - 1 - i), s] hoMult] hoSub
              | i <- [0 .. k' - 1] ]
        GeometricRange ->
          case (e', s) of
            (VInt eI, VInt rI) ->
              [ VInt (eI `div` (rI ^ (k' - 1 - i))) | i <- [0 .. k' - 1] ]
            _ ->
              [ if i == k' - 1 then e'
                else if (k' - 1 - i) == 1 then VHO [e', s] hoDiv
                else VHO [e', VHO [s, VInt (k' - 1 - i)] hoExp] hoDiv
              | i <- [0 .. k' - 1] ]

rangeDropFirst :: Integer -> RangeDef -> RangeDef
rangeDropFirst k rd
  | k <= 0 = rd
  | otherwise =
      let b = fromMaybe (rangeDefaultStart rd) (rngStart rd)
          s = rngStep rd
          isDesc = rangeIsDescendingArith rd
          newB = case (b, s, rngKind rd) of
            (VInt bI, VInt sI, ArithmeticRange) ->
              VInt (if isDesc then bI - k * sI else bI + k * sI)
            (VInt bI, VInt rI, GeometricRange)  -> VInt (bI * (rI ^ k))
            (_, _, ArithmeticRange)             ->
              if k == 1 then VHO [b, s] hoAdd
              else VHO [b, VHO [VInt k, s] hoMult] hoAdd
            (_, _, GeometricRange)              ->
              if k == 1 then VHO [b, s] hoMult
              else VHO [b, VHO [s, VInt k] hoExp] hoMult
      in rd { rngStart = Just newB }

rangeDropLast :: Integer -> RangeDef -> RangeDef
rangeDropLast k rd
  | k <= 0 = rd
  | otherwise =
      let e' = rangeTerminalEnd rd
          s  = rngStep rd
          isDesc = rangeIsDescendingArith rd
          newE = case (e', s, rngKind rd) of
            (VInt eI, VInt sI, ArithmeticRange) ->
              VInt (if isDesc then eI + k * sI else eI - k * sI)
            (VInt eI, VInt rI, GeometricRange)  -> VInt (eI `div` (rI ^ k))
            (_, _, ArithmeticRange)             ->
              if k == 1 then VHO [e', s] hoSub
              else VHO [e', VHO [VInt k, s] hoMult] hoSub
            (_, _, GeometricRange)              ->
              if k == 1 then VHO [e', s] hoDiv
              else VHO [e', VHO [s, VInt k] hoExp] hoDiv
      in rd { rngEnd = newE }

valueTakeFirst :: Integer -> Value -> [Value]
valueTakeFirst k val = case val of
  VList xs         -> take (fromIntegral k) xs
  VDivSeq fs o cnt -> divSeqToValues fs o (min k cnt)
  VPrimeSeq o cnt  -> primeSeqToValues o (min k cnt)
  VRng rd          -> rangeTakeFirst k rd
  VChain bs hs     -> [VChain (take (fromIntegral k) bs) (take (fromIntegral (max 0 (k - 1))) hs)]
  v                -> [v]

valueTakeLast :: Integer -> Value -> [Value]
valueTakeLast k val = case val of
  VList xs         -> let len = fromIntegral (length xs)
                          n = max 0 (len - k)
                      in drop (fromIntegral n) xs
  VDivSeq fs o cnt -> let k' = min k (max 0 cnt)
                      in divSeqToValues fs (o + cnt - k') k'
  VPrimeSeq o cnt  -> let k' = min k (max 0 cnt)
                      in primeSeqToValues (o + cnt - k') k'
  VRng rd          -> rangeTakeLast k rd
  VChain bs hs     -> [VChain (drop (max 0 (length bs - fromIntegral k)) bs) (drop (max 0 (length hs - fromIntegral (max 0 (k - 1)))) hs)]
  v                -> [v]

valueDropFirst :: Integer -> Value -> Value
valueDropFirst k val = case val of
  VList xs         -> VList (drop (fromIntegral k) xs)
  VDivSeq fs o cnt -> let k' = max 0 k in VDivSeq fs (o + k') (max 0 (cnt - k'))
  VPrimeSeq o cnt  -> let k' = max 0 k in VPrimeSeq (o + k') (max 0 (cnt - k'))
  VRng rd          -> VRng (rangeDropFirst k rd)
  VChain bs hs     -> VChain (drop (fromIntegral k) bs) (drop (fromIntegral k) hs)
  v                -> v

valueDropLast :: Integer -> Value -> Value
valueDropLast k val = case val of
  VList xs         -> let len = fromIntegral (length xs)
                          n = max 0 (len - k)
                      in VList (take (fromIntegral n) xs)
  VDivSeq fs o cnt -> let k' = max 0 k in VDivSeq fs o (max 0 (cnt - k'))
  VPrimeSeq o cnt  -> let k' = max 0 k in VPrimeSeq o (max 0 (cnt - k'))
  VRng rd          -> VRng (rangeDropLast k rd)
  VChain bs hs     -> VChain (take (max 0 (length bs - fromIntegral k)) bs) (take (max 0 (length hs - fromIntegral k)) hs)
  v                -> v

-- Incremental O'Neill sieve producing the infinite ascending list of primes lazily.
infinitePrimes :: [Integer]
infinitePrimes = 2 : 3 : go 5 (MS.singleton 9 [6])
  where
    go x table = case MS.lookup x table of
      Nothing -> x : go (x + 2) (MS.insert (x * x) [2 * x] table)
      Just steps ->
        let table0 = MS.delete x table
            table' = foldl' (\m step -> MS.insertWith (++) (x + step) [step] m) table0 steps
        in go (x + 2) table'

-- Compute the 0-based index-k divisor directly from canonical [(prime, exponent)]
-- in mixed-radix order (smallest prime cycling fastest).
kthDivisorMixedRadix :: Integer -> [(Integer, Integer)] -> Integer
kthDivisorMixedRadix idxZero = go idxZero 1
  where
    go _ acc [] = acc
    go remIdx acc ((p, e):rest) =
      let radix = e + 1
          (q, r) = remIdx `divMod` radix
      in go q (acc * (p ^ r)) rest

divSeqToValues :: [(Integer, Integer)] -> Integer -> Integer -> [Value]
divSeqToValues fs off cnt
  | cnt <= 0  = []
  | otherwise = [VInt (kthDivisorMixedRadix (off + i) fs) | i <- [0 .. cnt - 1]]

primeSeqToValues :: Integer -> Integer -> [Value]
primeSeqToValues off cnt
  | cnt <= 0  = []
  | otherwise = map VInt (take (fromIntegral cnt) (drop (fromIntegral off) infinitePrimes))

isOrdinal :: Value -> Bool
isOrdinal (VOrdinal _) = True
isOrdinal _            = False

isFGH :: Value -> Bool
isFGH (VFGH _ _) = True
isFGH _          = False

getOrd :: Value -> Ordinal
getOrd (VOrdinal o) = o
getOrd (VInt n)     = OrdInt n
getOrd _            = OrdInt 0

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
isRealHyperOp h = h /= hoDiv && h /= hoSub && h /= hoRoot && h /= hoLog && h /= hoMod
