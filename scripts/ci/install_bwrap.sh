#!/usr/bin/env bash
# Copied from leanprover/lean-eval, scripts/install_bwrap.sh at commit
# f03b744959aac50ab1dd8ee2d4dd4397df5d4e6f. Copyright 2026 Lean FRO, LLC. Licensed under the
# Apache License 2.0: the full text is in scripts/ci/LICENSE-Apache-2.0.txt. Changes: this header,
# the comments, and the name of the AppArmor profile (`rpg-ci-bwrap`, not `palomar-bwrap`).
#
# `lake check` and `lake comparator` build the project inside a bubblewrap (bwrap) sandbox. This
# script builds bwrap 0.12.0 from the upstream release, checks its SHA-256, installs it in the
# given folder, and prints the path of the binary. CI does not use the distribution's bwrap (0.9.0
# on Ubuntu 24.04). It uses the upstream release that has the fix for advisory
# GHSA-pxhw-h44j-8pfx, at a fixed version.
#
# Ubuntu 24.04 lets only some programs use unprivileged user namespaces
# (kernel.apparmor_restrict_unprivileged_userns=1). On such a kernel, the script loads an AppArmor
# profile that lets this one binary make user namespaces. The profile does not restrict the binary
# in any other way.
#
# The profile stays in /etc/apparmor.d after the script ends, and it names the binary by its path.
# Any program that a user puts at that path gets the same permission. The script is made for a CI
# runner, which is thrown away after the job. Do not run it on your own machine. If you ran it on a
# machine that restricts user namespaces, remove the profile:
# sudo apparmor_parser -R /etc/apparmor.d/rpg-ci-bwrap, then sudo rm /etc/apparmor.d/rpg-ci-bwrap.
#
# Needs: meson, ninja-build, libcap-dev, curl, and sudo for the profile.
# Usage: bash scripts/ci/install_bwrap.sh <absolute install folder>
set -euo pipefail

BWRAP_VERSION="0.12.0"
BWRAP_SHA256="9760d007363e3abba7c747489910f9f82d9fca53ba3bd3282e396fa3c97a3314"
PREFIX="${1:?usage: install_bwrap.sh <install-dir>}"
case "$PREFIX" in
  /*) ;;
  *) echo "install_bwrap: the install directory must be an absolute path" >&2; exit 2 ;;
esac
if [[ "$PREFIX" =~ [[:space:]] ]]; then
  # The path goes into the attachment of an AppArmor profile, and a space there needs quotes.
  echo "install_bwrap: the install directory must not contain whitespace" >&2
  exit 2
fi

mkdir -p "$PREFIX"
PREFIX="$(cd "$PREFIX" && pwd -P)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
curl --fail --location --silent --show-error --proto '=https' --tlsv1.2 \
  --output "$work/bubblewrap.tar.xz" \
  "https://github.com/containers/bubblewrap/releases/download/v${BWRAP_VERSION}/bubblewrap-${BWRAP_VERSION}.tar.xz"
echo "${BWRAP_SHA256}  $work/bubblewrap.tar.xz" | sha256sum --check --quiet
tar -xJf "$work/bubblewrap.tar.xz" -C "$work"
(
  cd "$work/bubblewrap-${BWRAP_VERSION}"
  meson setup build -Dselinux=disabled -Dman=disabled -Dbash_completion=disabled \
    -Dzsh_completion=disabled -Dtests=false >/dev/null
  ninja -C build >/dev/null
)
install -m 0755 "$work/bubblewrap-${BWRAP_VERSION}/build/bwrap" "$PREFIX/bwrap"

if [ "$(sysctl -n kernel.apparmor_restrict_unprivileged_userns 2>/dev/null || echo 0)" = 1 ]; then
  if ! command -v apparmor_parser >/dev/null; then
    echo "install_bwrap: user namespaces are AppArmor-restricted and apparmor_parser is missing" >&2
    exit 1
  fi
  profile="/etc/apparmor.d/rpg-ci-bwrap"
  printf '%s\n' 'abi <abi/4.0>,' 'include <tunables/global>' \
    "profile rpg-ci-bwrap $PREFIX/bwrap flags=(unconfined) {" '  userns,' '}' \
    | sudo tee "$profile" >/dev/null
  sudo apparmor_parser -r "$profile"
fi
"$PREFIX/bwrap" --version >&2
echo "$PREFIX/bwrap"
