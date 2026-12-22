#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
while read -r repo commit; do
  dir=${repo##*/}
  git init -q "$dir"
  git -C "$dir" fetch --depth=1 "https://github.com/$repo.git" "$commit"
  git -C "$dir" checkout --quiet --detach "$commit"
  test "$(git -C "$dir" rev-parse HEAD)" = "$commit"
done < "$here/sources.tsv"
curl -fsSL https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Tactic/LinearCombinationPrime.lean -o oldorig
echo '97be47e7235bf64079129748fa9ebfb9e9cb7e740202764233ab941715d6c1f8  oldorig' | sha256sum -c -
