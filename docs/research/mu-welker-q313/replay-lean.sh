#!/bin/sh
set -eu

q313_files=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
q313_public=$(CDPATH= cd -- "${1:?Pass the path to the fixed Q3.14 source directory}" && pwd)
q313_work=$(mktemp -d)
trap 'rm -rf "$q313_work"' EXIT
q313_q314_modules='RationalDyckStatistics RationalDyckMaxExtension RationalDyckWordBridge RationalDyckFTriangle RationalDyckRestriction RationalDyckIntervals RationalDyckHTriangle'
q313_new_modules='Q313Avoidance Q313Successive Q313Cancellation Q313Completion Q313Corollary'

q313_hashes() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1"
  else
    LC_ALL=C shasum -a 256 -c "$1"
  fi
}

cd "$q313_public"
q313_hashes "$q313_files/PublicQ314.SHA256SUMS"
for q313_module in $q313_q314_modules; do
  cp "$q313_module.lean" "$q313_work/"
done

cd "$q313_files"
q313_hashes Lean.SHA256SUMS
for q313_module in $q313_new_modules; do
  cp "$q313_module.lean" "$q313_work/"
done

cd "$q313_work"
export LEAN_PATH="$q313_work${LEAN_PATH:+:$LEAN_PATH}"
lean +leanprover/lean4:v4.35.0 --version
for q313_module in $q313_q314_modules $q313_new_modules; do
  lean +leanprover/lean4:v4.35.0 -j2 --trust=0 -DwarningAsError=true -o "$q313_module.olean" "$q313_module.lean"
  printf '%s lean_exit=0\n' "$q313_module"
done
for q313_module in Q313Completion Q313Corollary; do
  leanchecker +leanprover/lean4:v4.35.0 "$q313_module"
  printf '%s leanchecker_exit=0\n' "$q313_module"
done
