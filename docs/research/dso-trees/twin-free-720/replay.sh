#!/bin/sh
set -eu
mods="Task5Graph Task5Degree Cert5 Incidence5 PartCounts5 Xor5 CountD5 Moments5 Spectral5 GraphBridge5 FinalCore5 TwinFree720"
export LEAN_PATH="$PWD:$LEAN_PATH"
for mod in $mods
do
  lean +leanprover/lean4:v4.35.0 -j2 --trust=0 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker +leanprover/lean4:v4.35.0 -v $mods
