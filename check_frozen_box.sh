#!/usr/bin/env bash
# Run under "lake env bash /path/to/check_frozen_box.sh" in the pinned checkout.
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -r -- "$build_dir"' EXIT
printf 'project revision %s\n' "$(git rev-parse HEAD)"
printf 'mathlib revision %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lean --version
for name in FrozenBoxBase FrozenBoxOps FrozenBoxTables FrozenBoxSound FrozenBoxCheck; do
  cp -- "$source_dir/$name.lean" "$build_dir/"
done
cd -- "$build_dir"
cp -- "$source_dir/build_frozen_box_tables.py" .
python3 build_frozen_box_tables.py
cmp -- "$source_dir/FrozenBoxTables.lean" FrozenBoxTables.lean
export LEAN_PATH="$build_dir:$LEAN_PATH"
for name in FrozenBoxBase FrozenBoxOps FrozenBoxTables FrozenBoxSound FrozenBoxCheck; do
  sha256sum "$name.lean"
  lean -o "$name.olean" "$name.lean"
done
printf '%s\n' 'Five table checks, rectangle coverage and real recurrence soundness verified.'
