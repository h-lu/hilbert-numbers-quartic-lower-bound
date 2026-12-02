#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
ref=45c42d03ac134216ecc9f448831e73edfd129331
repo=https://github.com/AscendFoam/hilbert16-power-lower-bound-lean.git
if [ ! -d .upstream ]; then
  mkdir -p .lake
  checkout=$(mktemp -d .lake/companion-XXXXXX)
  git -C "$checkout" init -q
  git -C "$checkout" fetch -q --depth 1 "$repo" "$ref"
  git -C "$checkout" checkout -q --detach FETCH_HEAD
  git -C "$checkout" apply --check "$PWD/lean-4.36.patch"
  git -C "$checkout" apply "$PWD/lean-4.36.patch"
  mv "$checkout" .upstream
fi
test "$(git -C .upstream rev-parse HEAD)" = "$ref"
git -C .upstream apply --reverse --check "$PWD/lean-4.36.patch"
