#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tests of the certificate tool `rjtv` (docs/certificates.md). Run from any directory.
#
# Each case runs `rjtv` and checks the exit code (0 VERIFIED, 1 COUNTEREXAMPLE, 2 UNKNOWN,
# 3 INVALID INPUT) and, where it matters, the reason kind in result.json.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

lake build rjtv >/dev/null || { echo "FAIL: lake build rjtv"; exit 1; }
rjtv="$root/.lake/build/bin/rjtv"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0

# expect <name> <exit code> <reason kind or -> <out dir or -> <rjtv args...>
expect() {
  local name="$1" want="$2" kind="$3" out="$4"
  shift 4
  local log="$tmp/$name.log"
  "$rjtv" "$@" >"$log" 2>&1
  local got=$?
  local msg
  msg="$(head -n 1 "$log")"
  if [ "$got" != "$want" ]; then
    echo "FAIL $name: exit $got, expected $want: $msg"
    fails=$((fails + 1))
    return
  fi
  if [ "$kind" != "-" ] && [ "$out" != "-" ]; then
    if ! grep -q "\"kind\": \"$kind\"" "$out/result.json"; then
      echo "FAIL $name: result.json has no reason kind $kind"
      fails=$((fails + 1))
      return
    fi
  fi
  echo "ok   $name (exit $got): $msg"
}

fill=fixtures/fill_i32
add3=fixtures/add3_i32
add3o0=fixtures/add3_i32_O0

# (a) A kernel that is not in the registry: the add3_fn code object has the symbol `add3`.
sed 's/"fill_i32"/"add3"/' contracts/fill32.json >"$tmp/add3fn.json"
expect a_not_in_registry 2 unsupportedSource "$tmp/a" prove \
  --source fixtures/add3_fn/input.ll --target fixtures/add3_fn/kernel.hsaco --kernel add3 \
  --contract "$tmp/add3fn.json" --out "$tmp/a"

# (b) A corrupted target: one byte of the fill code object is flipped.
cp "$fill/kernel.hsaco" "$tmp/bad.hsaco"
python3 - "$tmp/bad.hsaco" <<'EOF'
import sys
p = sys.argv[1]
d = bytearray(open(p, 'rb').read())
d[0x100] ^= 0xff
open(p, 'wb').write(d)
EOF
expect b_corrupt_target 3 certificateMismatch "$tmp/b" prove \
  --source "$fill/input.ll" --target "$tmp/bad.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/b"

# (c) An empty contract.
echo '{}' >"$tmp/empty.json"
expect c_empty_contract 3 contractUnsat "$tmp/c" prove \
  --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract "$tmp/empty.json" --out "$tmp/c"

# (d) A contract for another kernel.
expect d_wrong_kernel 3 mismatch "$tmp/d" prove \
  --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/add3_32.json --out "$tmp/d"

# (f) prove on the real fill fixture: VERIFIED tv3. The case also checks that
# contracts/fill32.json is the canonical contract of the registry (else: unsupportedSource).
expect f_prove_fill 0 - "$tmp/f" prove \
  --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/f"
if ! grep -q '"level": "tv3"' "$tmp/f/result.json"; then
  echo "FAIL f_prove_fill: result.json does not record level tv3"
  fails=$((fails + 1))
fi

# The same for add3_i32 and contracts/add3_32.json: VERIFIED tv3.
expect f_prove_add3 0 - "$tmp/f3" prove \
  --source "$add3/input.ll" --target "$add3/kernel.hsaco" --kernel add3_i32 \
  --contract contracts/add3_32.json --out "$tmp/f3"
if ! grep -q '"level": "tv3"' "$tmp/f3/result.json"; then
  echo "FAIL f_prove_add3: result.json does not record level tv3"
  fails=$((fails + 1))
fi

# The same for add3_i32 compiled with -O0: the registry entry of the -O0 code object
# (RjLLVM.Certificates.Add3KernelO0), selected by the target bytes. VERIFIED tv3.
expect f_prove_add3_O0 0 - "$tmp/f30" prove \
  --source "$add3o0/input.ll" --target "$add3o0/kernel.hsaco" --kernel add3_i32 \
  --contract contracts/add3_32.json --out "$tmp/f30"
if ! grep -q '"level": "tv3"' "$tmp/f30/result.json"; then
  echo "FAIL f_prove_add3_O0: result.json does not record level tv3"
  fails=$((fails + 1))
fi
if ! grep -q '"theorem": "RjLLVM.Certificates.Add3KernelO0.add3_i32_O0_translation_valid"' \
    "$tmp/f30/result.json"; then
  echo "FAIL f_prove_add3_O0: result.json does not name the -O0 theorem"
  fails=$((fails + 1))
fi

# replay of the -O0 certificate selects the same entry and gives the recorded verdict.
expect replay_add3_O0 0 - - replay \
  --certificate "$tmp/f30" --source "$add3o0/input.ll" --target "$add3o0/kernel.hsaco"
if ! grep -q "matches the recorded verdict" "$tmp/replay_add3_O0.log"; then
  echo "FAIL replay_add3_O0: the verdict does not match the recorded verdict"
  fails=$((fails + 1))
fi

# (e) replay with a source that differs from the certificate copy.
cp "$fill/input.ll" "$tmp/changed.ll"
echo "; changed" >>"$tmp/changed.ll"
expect e_replay_changed_source 3 - - replay \
  --certificate "$tmp/f" --source "$tmp/changed.ll" --target "$fill/kernel.hsaco"

# replay with the same files gives the recorded verdict.
expect replay_same 0 - - replay \
  --certificate "$tmp/f" --source "$fill/input.ll" --target "$fill/kernel.hsaco"
if ! grep -q "matches the recorded verdict" "$tmp/replay_same.log"; then
  echo "FAIL replay_same: the verdict does not match the recorded verdict"
  fails=$((fails + 1))
fi

if [ "$fails" != 0 ]; then
  echo "test_rjtv: $fails FAILED"
  exit 1
fi
echo "test_rjtv: all passed"
