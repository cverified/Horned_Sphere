#!/bin/bash
# Re-check the development with HOLTrace (https://holtrace.cr.yp.to/): trace it, verify the trace with
# HOLTrace's C checker, and replay it through HOL Light's kernel.  See holtrace/README.md.
#
# usage (from the repository root):   holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR
#   HOL_LIGHT_DIR  a built HOL Light checkout (it must contain ocaml-hol); it is NOT modified
#   WORK_DIR       a new directory for HOLTrace, two HOLTrace copies of HOL Light, the trace and the logs
# Resources on our machine: tracing 97 min and 28 GiB; C check 26 s and 9.5 GiB; kernel replay 77 min and
# 18 GiB; the trace (not pruned) takes about 1.6 GB of disk.  See holtrace/README.md.
set -e
[ $# -eq 2 ] || { echo "usage: $0 HOL_LIGHT_DIR WORK_DIR" >&2; exit 2; }
REPO=$(pwd); [ -f "$REPO/make.ml" ] && [ -d "$REPO/src" ] || { echo "run this from the repository root" >&2; exit 2; }
HOL=$(cd "$1" && pwd); mkdir -p "$2"; WORK=$(cd "$2" && pwd)
V=20261122; SHA256=7e6cf89f7482cfebbd405d5e87fd26e14771872c17eb3707f87fdfa02ea8c878
HT="$WORK/holtrace-$V"; HLT="$WORK/hol-light-trace"; HLR="$WORK/hol-light-replay"; TRACE="$WORK/horned_sphere.50"

echo "== 1. HOLTrace $V"
cd "$WORK"
[ -f "holtrace-$V.tar.gz" ] || curl -sSLO "https://holtrace.cr.yp.to/holtrace-$V.tar.gz"
echo "$SHA256  holtrace-$V.tar.gz" | sha256sum -c -
[ -d "$HT" ] || tar -xzf "holtrace-$V.tar.gz"
# The C checker; without the seccomp sandbox if libseccomp is not installed.
(cd "$HT" && { make holtrace-verify || make holtrace-verify DSECCOMP= LIBSECCOMP=; })

echo "== 2. two HOLTrace copies of HOL Light (the original is left alone)"
# For tracing: HOLTrace with its hashtt patch, which speeds up tracing by changing the kernel.
# For the replay: HOLTrace's plain install, which leaves the kernel files unchanged.
# For OCaml older than 5.2, which lacks Dynarray, the installer adds a minimal Dynarray itself.
rsync -a --exclude .git --exclude 'hol-*.ckpt' "$HOL"/ "$HLT"/
(cd "$HT" && python3 install-worker install+hashtt "$HLT")
rsync -a --exclude .git --exclude 'hol-*.ckpt' "$HOL"/ "$HLR"/
(cd "$HT" && python3 install-worker install "$HLR")

# run_hol COPY: HOLLIGHT_USE_MODULE must NOT be set, so that the copy's sources (with HOLTrace) are loaded
# instead of the precompiled library.
run_hol () { env -u HOLLIGHT_USE_MODULE HOLLIGHT_DIR="$1" "$1/ocaml-hol" -init "$1/hol.ml" -I "$1"; }

[ -n "$SETUP_ONLY" ] && { echo "setup done (SETUP_ONLY is set)"; exit 0; }

echo "== 3. trace (hol.ml, Multivariate, the development, the audit) -> $TRACE"
cd "$REPO"; rm -f "$TRACE"
HOLTRACE_SAVE="$TRACE" run_hol "$HLT" < holtrace/trace.ml > "$WORK/trace.log" 2>&1
grep -a "LIBRARY_DONE\|DEVELOPMENT_DONE\|AUDIT_DONE\|THEOREMS_LISTED\|NAMES_FAILED\|AXIOMS_COUNT\|TRACE_DONE" "$WORK/trace.log" || true

echo "== 4. HOLTrace's C checker"
"$HT/holtrace-verify" < "$TRACE"

echo "== 5. replay through HOL Light's kernel (the plain copy), with the library loaded first"
HORNED_TRACE="$TRACE" run_hol "$HLR" < holtrace/replay.ml > "$WORK/replay.log" 2>&1
grep -a "^axioms: \|^typedefs: \|^constants: \|^named thms: \|RESTORED\|NAME_COMPARE\|NAME_DIFFERENT\|^[# ]*AXIOM \|REPLAY_DONE" "$WORK/replay.log" || true
