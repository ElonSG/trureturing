#!/bin/sh
set -eu

files=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$files"
sha256sum -c SHA256SUMS
cp ./*.lean "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in RationalDyckStatistics RationalDyckMaxExtension RationalDyckWordBridge \
    RationalDyckFTriangle RationalDyckRestriction RationalDyckIntervals RationalDyckRho \
    RationalDyckHTriangle RationalDyckQ314 RationalDyckBoundary; do
    lean -j2 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
    leanchecker "$module"
done
