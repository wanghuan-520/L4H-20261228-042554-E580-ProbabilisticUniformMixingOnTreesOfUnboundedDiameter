#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
: "${1:?Pass the absolute path to a Lake environment with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679}"
cd "$1"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lean --version | grep -F 'version 4.35.0'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
(cd "$source_dir" && shasum -a 256 -c SHA256SUMS)
cp "$source_dir/"*.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
for module in Target WalkWeights RoundCompiler BasisReset TrialScaling CorrectionJacobian CorrectionLocalSection CorrectionWord; do
    lean --root="$work" --trust=0 -DwarningAsError=true -o "$work/$module.olean" "$work/$module.lean"
    leanchecker "$module"
done
