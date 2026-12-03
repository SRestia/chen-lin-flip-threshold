#!/usr/bin/env bash
# From a Lake environment containing the pinned mathlib: lake env bash LongBoxRebuild.sh
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT
lean --version
printf 'mathlib revision %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
export PYTHONDONTWRITEBYTECODE=1
python3 "$source_dir/build_long_box_tables.py" --write "$build_dir/LongBoxData.lean"
cmp -- "$source_dir/LongBoxData.lean" "$build_dir/LongBoxData.lean"
cp -- "$source_dir/LongBoxRow.lean" "$source_dir/LongBoxTable.lean" "$build_dir/"
cd -- "$build_dir"
export LEAN_PATH="$build_dir:$LEAN_PATH"
for module in LongBoxRow LongBoxData LongBoxTable; do
  sha256sum "$module.lean"
  lean -o "$module.olean" "$module.lean"
done
printf '%s\n' 'Verified 39 rows, all real bounds, and coverage of [0, 23/100].'
