module LutuValueMorphemes ( decodeSimpleValue
                          , evalSimpleValue
                          ) where

import LutuDefines ( NumericCombineMode(..), SimpleValue(..), ValueMorphemeMode(..), Value(..)
                   , digitMap, digitTrailModeMap, powerMap, powerTrailModeMap, isXExpr, isOrdinal
                   )

import LutuState ( Eval, EvalFrame(..)
                 , debugState
                 , didLastMorphemeEndInVowel, getActualLastMorpheme, getCurrMorpheme
                 , getEnv
                 , isEvenNumberOfDigits, atFinalToken
                 , processValue, processNewPower, processPowerExponent, processConnectivePower, processHyperOp
                 , setNumericCombineMode, setExplicitlyCombined
                 , throwLutuError, evalSpecificApplyHO, evalOrdinalHO
                 )

import qualified Data.Map as M (lookup)
-- import Debug.Trace

-----------------------------------------------------------
decodeSimpleValue :: String -> Maybe SimpleValue
decodeSimpleValue (x:rest) = case M.lookup x digitMap of -- try to decode a digit value first.  Note: Must be kept in sync with function in LutuDefines.hs
                               Nothing -> decodePowerValue 
                               Just n  -> case M.lookup rest digitTrailModeMap of
                                            Nothing -> decodePowerValue
                                            Just m  -> if n < 2 && m == StartHyper -- fY and sY are illogical in this context and are not treated as digits
                                                       then decodePowerValue
                                                       else Just (Digit m n) 
                             where decodePowerValue = case M.lookup x powerMap of
                                                        Nothing -> Nothing
                                                        Just n  -> case M.lookup rest powerTrailModeMap of
                                                                     Nothing -> Nothing
                                                                     Just m  -> Just (Power m n)
decodeSimpleValue _        = error "Logic error in decodeSimpleValue.  Empty string passed to it!"

------------------------------------------
evalSimpleValue :: SimpleValue -> Eval ()
evalSimpleValue simpleValue = do
  ncs <- numericCombineMode <$> getEnv id
  cD  <- combineDigits      <$> getEnv id
  isLast <- atFinalToken
  eVFlag <- didLastMorphemeEndInVowel
  let parseError c = throwLutuError $ "In evalSimpleValue, numericCombineMode = " ++ show ncs ++ " is not compatible with simple value '" ++ show simpleValue ++ "', just type(s): " ++ c
  {- trace ("In evalSimpleValue: Begin") $ -}
  debugState $ "Eval Simple Value: '" ++ show simpleValue ++ "'"

  case ncs of
       DoNotCombine   -> case simpleValue of
                           Digit AsIs      d   -> do  
                                                    if eVFlag 
                                                    then do
                                                      lastM <- getActualLastMorpheme
                                                      currM <- getCurrMorpheme
                                                      throwLutuError $ "In evalSimpleValue, for mode = " ++ show ncs ++ ", after a CV morpheme, a truncated digit or"
                                                                     ++ " a power morpheme is expected, not an as-is digit.\n(Last morpheme: "
                                                                     ++ maybe "Logic error in evalSimpleValue: No previous morpheme" id lastM
                                                                     ++ ", current morpheme: " ++ show currM ++ ")"
                                                    else processValue d True
                           Digit Truncated d   -> processValue d True
                           Power AsIs e        -> processNewPower e True
                           _                   -> parseError "Digit AsIs/Truncated AND Power AsIs"

       Combine        -> case simpleValue of
                           Digit AsIs       d  -> processValue d (length cD == 1) >> setNumericCombineMode DigitCombining -- should only be one right? ZZZ
                           Digit StartHyper d  -> processStartHyper d
                           Digit Transition d  -> do
                              lastM <- getActualLastMorpheme
                              let isAfterFunc = case lastM of
                                                  Nothing -> False
                                                  Just m  -> decodeSimpleValue m == Nothing
                              if isLast || (eVFlag && not isAfterFunc)
                                then throwLutuError "In evalSimpleValue, if a digit transition is specified, it must follow a truncated morpheme and not be the last token"
                                else processValue d True >> setNumericCombineMode DigitCombining
                           Digit Truncated d   -> do
                              ws <- workingSeq <$> getEnv id
                              if d >= 1 && d <= 9 && any isOrdinal ws
                                then evalOrdinalHO (VInt d)
                                else if d >= 1 && d <= 9 && any isXExpr ws && length ws >= 2
                                  then evalSpecificApplyHO (VInt d) []
                                  else processValue d True
                           Power AsIs      e   -> processNewPower e False >> setNumericCombineMode PowerCombining
                           _                   -> parseError "Digit AsIs/StartHyper/Truncated AND Power AsIs"

       DigitCombining -> case simpleValue of
                           Digit AsIs      d   -> isEvenNumberOfDigits >>= \isEvenCount -> processValue d (not isEvenCount) >> setNumericCombineMode ncs -- ZZZ #176: Put the fix here?
                           Digit StartHyper d  -> processStartHyper d
                           Digit Transition d  -> processDigitTransition eVFlag d isLast
                           Digit Truncated d   -> processValue d False
                           Power AsIs e        -> processNewPower e True >> setNumericCombineMode PowerCombining
                           Power Transition e  -> processConnectivePower e False >> setNumericCombineMode PowerCombining
                           _                   -> parseError "Digit AsIs/StartHyper/Transition/Truncated AND Power AsIs/Transition"

       PowerCombining -> case simpleValue of
                           Digit AsIs d        -> do
                                                    if eVFlag 
                                                    then processValue d True         >> setNumericCombineMode DigitCombining
                                                    else processPowerExponent d True 
                           Digit PowerPrefix d -> processValue d False >> setNumericCombineMode PowerBridge
                           Digit StartHyper d  -> processStartHyper d
                           Digit Transition d  -> processDigitTransition eVFlag d isLast
                           Digit Truncated d   -> processPowerExponent d False -- even digit power
                           Power AsIs e        -> processNewPower e True >> setNumericCombineMode ncs
                           Power Transition e  -> processConnectivePower e True
                           _                   -> parseError "Digit AsIs/StartHyper/Transition/PowerPrefix AND Power AsIs/Transition"

       PowerBridge    -> case simpleValue of
                           Digit AsIs      d   -> do
                                                    if eVFlag
                                                    then processValue d True >> setNumericCombineMode DigitCombining
                                                    else processValue d False >> setNumericCombineMode ncs             
                           Digit StartHyper d  -> processStartHyper d
                           Digit Transition d  -> processDigitTransition eVFlag d isLast
                           Digit Truncated d   -> processValue d False  >> setNumericCombineMode ncs
                           Power AsIs e        -> processNewPower e True >> setNumericCombineMode PowerCombining
                           Power Transition e  -> processConnectivePower e False >> setNumericCombineMode PowerCombining
                           _                   -> parseError "Digit AsIs/Truncated/StartHyper/Transition AND Power AsIs"

       TruncDigitExpd -> case simpleValue of
                           Digit Truncated d   -> processHyperOp d >> setNumericCombineMode Combine 
                           _                   -> parseError "Digit Truncated ONLY!"

  ncs' <- numericCombineMode <$> getEnv id
  let explCombFlag = case (eVFlag, ncs', simpleValue) of
                       (_,    DoNotCombine,   _)                  -> Just False
                       (_,    _,              Digit StartHyper _) -> Just False
                       (_,    _,              Digit Truncated _)  -> Nothing
                       (_,    DigitCombining, Digit AsIs _)       -> Just False
                       (True, PowerCombining, Power AsIs _)       -> Just False
                       _                                          -> Just True

  case explCombFlag of
    Just f -> setExplicitlyCombined f
    _      -> pure ()


  {- trace ("-----------> At end of evalSimpleValue") $ pure () -}

  where processDigitTransition eVF d isLast = do -- ZZZ: To do: It doesn't make sense to have consecutive Digit Transition digits either.  Fix that 
                                                if eVF && isLast
                                                then throwLutuError $ "If the final token is a transition digit and follows a token ending in a vowel, use the equivalent 'as is' digit form instead"
                                                else processValue d True >> setNumericCombineMode DigitCombining
        processStartHyper d                 = processValue d True >> setNumericCombineMode TruncDigitExpd
