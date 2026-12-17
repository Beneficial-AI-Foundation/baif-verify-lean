#!/bin/sh
# Run from the repository root.
set -eu
lean_dir=$(cd SRC/LEAN && lean --print-prefix)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
guard=SRC/packaging/linux/Guard.lean
mkdir -p "$stage/Checker"
cat > "$stage/Checker/Good.lean" <<'LEAN'
-- unsafe def harmless := 0
/- Nested /- @[extern] -/ comment -/
/-- Do not use @[implemented_by other]. -/
def message := "unsafe def x := 0, @[extern], @[implemented_by y]"
LEAN
CHECKER_STAGE="$stage" "$lean_dir/bin/lean" "$guard"

cat > "$stage/Checker/Bad.lean" <<'LEAN'
private unsafe def unchecked := 0
@[inline,
  extern "other_code"]
opaque nativeFn : Nat
@[implemented_by
  unchecked] def replaced := 2
attribute [extern "redirect"] message
LEAN
if CHECKER_STAGE="$stage" "$lean_dir/bin/lean" "$guard" > "$stage/log" 2>&1; then
    echo "guard accepted forbidden declarations" >&2
    exit 1
fi
for expected in '1: forbidden unsafe on unchecked' '3: forbidden extern on nativeFn' \
                '5: forbidden implemented_by on replaced' '7: forbidden extern on message'; do
    grep -Fq "Bad.lean:$expected" "$stage/log" || { cat "$stage/log" >&2; exit 1; }
done
echo "Lean source guard tests passed"
