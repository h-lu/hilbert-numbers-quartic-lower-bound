#!/usr/bin/env bash
# Rebuild the three selected external targets and a separate Tau Ceti topology check.
set -eu
replay_dir=$(cd "$(dirname "$0")" && pwd -P)
core_dir=$(cd "$replay_dir/../lean" && pwd -P)
probe_dir=$(cd "$replay_dir/../probes" && pwd -P)
work_dir=$(mktemp -d)
clone_at() {
  mkdir "$1"
  git -C "$1" init -q
  git -C "$1" fetch -q --depth 1 "$2" "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
}
check_common_pin() (
  lib=$1
  checkout=$2
  target=$3
  audit=$4
  mkdir "$work_dir/$lib"
  cd "$work_dir/$lib"
  cp "$core_dir/lean-toolchain" "$core_dir/lake-manifest.json" .
  cat > lakefile.toml <<TOML
name = "quarticReuse"
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
[[lean_lib]]
name = "$lib"
TOML
  ln -s "$checkout/$lib" "$lib"
  lake exe cache get Mathlib
  lake build "$target"
  lake env lean "$replay_dir/$audit.lean"
)
clone_at "$work_dir/crnt" https://github.com/marpaia/crnt-lean.git \
  7386777488a41efd92e6abc2bccf889fb611660e
check_common_pin CRNT "$work_dir/crnt" CRNT.Dynamics.ReturnMapPeriodicOrbit Crnt
clone_at "$work_dir/pick" https://github.com/rkirov/jordan_pick.git \
  7905cd4c75038b823a8204e5474996905dd50800
check_common_pin JordanPick "$work_dir/pick" JordanPick.JordanCurve JordanPick
clone_at "$work_dir/schoenflies" https://github.com/alonamaloh/schoenflies-lean.git \
  05a43d29cde026618777db3d4e4316204ccca237
(
  cd "$work_dir/schoenflies"
  lake exe cache get Mathlib
  lake build Schoenflies.JordanClosed
  lake env lean "$replay_dir/Schoenflies.lean"
)
(
  cd "$probe_dir"
  lake build TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
  lake env lean "$replay_dir/TauTopology.lean"
)
