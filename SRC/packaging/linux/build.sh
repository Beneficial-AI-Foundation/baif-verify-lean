#!/bin/sh
# From the repository root, with the pinned Linux toolchain already installed.
set -eu
umask 022
export LC_ALL=C TZ=UTC LAKE_ARTIFACT_CACHE=false
: "${SOURCE_DATE_EPOCH:?set SOURCE_DATE_EPOCH to the release time in seconds}"
lean=$(cd "$1" && pwd)
# $2 is VeriLib's source directory. The native command needs only Lean.
mkdir -p "$3"
out=$(cd "$3" && pwd)
export PATH="$lean/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
app=baif-verify-lean
src=$work/src
dist=$work/$app
mkdir -p "$src" "$dist/notices"

# In a fresh directory keep the executable target and its implementation library.
# Drop the proof-only Mathlib requirement before Lake reads any config.
# No installed packages or previously compiled modules are copied.
cp -R SRC/LEAN/CODE SRC/LEAN/lean-toolchain "$src/"
# Read the CODE and executable stanzas from the project's blank-line-separated tables.
awk 'BEGIN { RS = ""; ORS = "\n\n" }
     NR == 1 { sub(/\ndefaultTargets = .*/, ""); print }
     /^\[\[lean_lib\]\]\nname = "CODE"/ || /^\[\[lean_exe\]\]/ { print }' \
    SRC/LEAN/lakefile.toml > "$src/lakefile.toml"
CHECKER_STAGE="$src" "$lean/bin/lean" SRC/packaging/linux/Guard.lean
(
    cd "$src"
    "$lean/bin/lake" --no-cache build "$app"

    # Reuse Lake's link inputs. Use the replaceable system GMP library
    # instead of including Lean's static copy in the download.
    rsp=.lake/build/bin/$app.rsp
    grep -qx '"-lgmp"' "$rsp"
    sed '/^"-lgmp"$/d' "$rsp" > "$work/link.rsp"
    # Lean's sysroot has an older glibc than the host GMP may use.
    # Resolve GMP's own imports against the system, then check every
    # dynamic symbol at startup. The executable still has to link fully.
    "$lean/bin/clang" -o "$dist/$app" "@$work/link.rsp" \
        /usr/lib/x86_64-linux-gnu/libgmp.so.10 -Wl,--strip-debug,--allow-shlib-undefined
    LD_BIND_NOW=1 "$dist/$app" --help > /dev/null
    readelf -d "$dist/$app" | grep -Fq 'Shared library: [libgmp.so.10]'
)
install -m 644 LICENSE SRC/THIRD_PARTY_NOTICES.md "$dist/"
# The download omits the source tree. Show paths in the matching source
# checkout instead of creating local links to files absent from the archive.
sed -E -e 's|\(SRC/THIRD_PARTY_NOTICES\.md\)|(THIRD_PARTY_NOTICES.md)|g' \
    -e 's|\[([^]]+)\]\((SRC/[^)]+)\)|\1 (`\2`)|g' README.md > "$dist/README.md"
install -m 644 SRC/notices/* "$dist/notices/"
install -m 644 SRC/LEAN/PROOF/CheckerProofs/Fips202/LICENSE.txt "$dist/notices/SymCrypt-MIT.txt"
tar --sort=name --format=gnu --mtime="@$SOURCE_DATE_EPOCH" --owner=0 --group=0 \
    --numeric-owner -C "$work" -cf "$work/package.tar" "$app"
gzip -n -9 -c "$work/package.tar" > "$out/$app-linux-x86_64.tar.gz"
