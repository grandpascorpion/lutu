{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE DeriveGeneric #-}

module LutuWeb (runWeb) where

import Web.Scotty
import Control.Monad (when)
import Control.Monad.Trans.State.Lazy (runStateT)
import Control.Monad.Trans.Except (runExceptT)
import Data.IORef
import qualified Data.Text.Lazy as TL
import Network.Wai.Middleware.RequestLogger (logStdoutDev)
import Data.Aeson (FromJSON, ToJSON, parseJSON, toJSON, withObject, object, (.:), (.=))
import GHC.Generics (Generic)
import Network.Wai.Handler.Warp (defaultSettings, setPort)
import System.Directory (doesFileExist)
import System.Environment (getArgs)
import System.FilePath ((</>))

import LutuRepl (processInput)
import LutuState (initialEvalStateWeb)

data EvalRequest = EvalRequest { expr :: String } deriving (Show, Generic)

instance FromJSON EvalRequest where
  parseJSON = withObject "EvalRequest" $ \v -> EvalRequest
    <$> v .: "expr"

-- | JSON response format
data EvalResponse = EvalResponse
    { result :: String
    } deriving (Show, Generic)

instance ToJSON EvalResponse where
  toJSON (EvalResponse r) = object ["result" .= r]

runWeb :: IO ()
runWeb = do
  args <- getArgs
  let matrixFlag = any (`elem` ["--matrix", "-m", "--with-matrix"]) args
  stateRef <- newIORef initialEvalStateWeb
  let port = 3000
      settings = setPort port defaultSettings
      opts = Options 1 settings

  putStrLn $ "Starting Lutu Web REPL on port " ++ show port ++ "..."
  when matrixFlag $ putStrLn "Morpheme Matrix enabled (--matrix)."
  putStrLn $ "Setting phasers to stun... (port " ++ show port ++ ") (ctrl-c to quit)"

  scottyOpts opts $ do
    middleware logStdoutDev

    -- Main DAW Studio page
    get "/" $ do
      liftIO $ putStrLn "GET / requested"
      file "web/index.html"

    -- Standalone prompt directory page
    get "/list" $ file "web/list.html"
    get "/prompts" $ file "web/list.html"
    get "/av" $ file "web/index.html"

    -- Studio runtime configuration flags
    get "/api/config" $ do
      json $ object ["matrixEnabled" .= matrixFlag]

    -- Static assets
    get "/css/:file" $ do
      f <- pathParam "file"
      let p = "web/css" </> f
      exists <- liftIO $ doesFileExist p
      if exists then file p else status (toEnum 404)

    get "/js/:file" $ do
      f <- pathParam "file"
      let p = "web/js" </> f
      exists <- liftIO $ doesFileExist p
      if exists then file p else status (toEnum 404)

    -- Serve local audio files for tracks
    get "/audio-file" $ do
      p <- queryParam "path" :: ActionM TL.Text
      let filePath = TL.unpack p
      exists <- liftIO $ doesFileExist filePath
      if exists
        then file filePath
        else text "Audio file not found"

    -- Handle expression evaluation
    post "/eval" $ do
      req <- jsonData :: ActionM EvalRequest
      let exprInput = expr req

      st <- liftIO $ readIORef stateRef
      (resultOrErr, newState) <- liftIO $ runStateT (runExceptT (processInput exprInput)) st

      case resultOrErr of
        Left err   -> json $ EvalResponse $ "Error: " ++ err
        Right resp -> do
          liftIO $ writeIORef stateRef newState
          json $ EvalResponse resp
