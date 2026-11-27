# Kill lingering website processes
pkill -f lutu-web || (lsof -ti :3000 | xargs kill -9)

# Launch from repo root (rebuilds if Haskell code changed, full language backend on :3000)
cd /Users/fred/dev/haskell/Lutu
CABAL_DIR=/tmp/cabal cabal --store-dir=/Users/fred/.cabal/store run --offline exe:lutu-web

# Fast launch using already-built symlink (full language backend, no rebuild check)
cd /Users/fred/dev/haskell/Lutu
./lutu-web

# Open in browser (must use http://localhost:3000, not file://, for /eval language backend)
Main Studio: http://localhost:3000
Prompt Catalog: http://localhost:3000/list

