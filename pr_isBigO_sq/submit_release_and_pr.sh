#!/usr/bin/env bash
set -euo pipefail

export PATH="/opt/homebrew/bin:/usr/local/bin:$PATH"
REPO_DIR="/Users/justin/Desktop/gemini-math/erdos789"
PATCH_FILE="$REPO_DIR/pr_isBigO_sq/789_isBigO_sq_patch.lean"
PR_BODY_FILE="$REPO_DIR/pr_isBigO_sq/PR_DESCRIPTION.md"
WORK_DIR="/tmp/formal-conjectures-pr"

echo "=== [1/3] Publishing GitHub Release v1.0.0 on Sun16z/erdos789 ==="
if gh release view v1.0.0 --repo Sun16z/erdos789 >/dev/null 2>&1; then
  echo "Release v1.0.0 already exists on Sun16z/erdos789."
else
  gh release create v1.0.0 \
    --repo Sun16z/erdos789 \
    --title "v1.0.0: Lean 4 Formalization of Straus Upper Bound & Exchange/Torus Barriers for Erdős #789" \
    --notes "First audited Lean 4 (v4.37.0-rc1) release for Erdős Problem #789 with 15 pure-kernel theorems (0 sorry, 0 admit, 0 native_decide; axioms strictly [propext, Classical.choice, Quot.sound]):
- Erdos789/UpperBound.lean: original Lean 4 proof of Straus upper bound h(n)^2 <= 6n and erdos_789.variants.isBigO_sq.
- Erdos789/KorskyLowerBound.lean: integrated Korsky 2026 lower bound baseline.
- Erdos789/ExchangeBarriers.lean: unconditional asymptotic disproofs |X_u| = Omega(d^2) and T(P,D) = Omega(d^3).
- Erdos789/TorusArc.lean: two-parameter continuous torus open-arc extractor Lemma T0' (I_{k,beta}).
- pr_isBigO_sq/: drop-in PR patch for google-deepmind/formal-conjectures."
fi

echo "=== [2/3] Forking & patching google-deepmind/formal-conjectures ==="
rm -rf "$WORK_DIR"
gh repo fork google-deepmind/formal-conjectures --clone=false || true
gh repo clone Sun16z/formal-conjectures "$WORK_DIR" -- --depth=1
cd "$WORK_DIR"
git remote add upstream https://github.com/google-deepmind/formal-conjectures.git 2>/dev/null || true
git fetch upstream main --depth=1
git checkout -B feat/erdos-789-isBigO-sq upstream/main

python3 - "$PATCH_FILE" "FormalConjectures/ErdosProblems/789.lean" <<'PY'
import re, sys
from pathlib import Path

patch_text = Path(sys.argv[1]).read_text(encoding="utf-8")
target_path = Path(sys.argv[2])
orig = target_path.read_text(encoding="utf-8")

# Extract from `section StrausUpperBound` onward from patch
idx = patch_text.index("section StrausUpperBound")
proof_block = patch_text[idx:].strip()

# Locate the target theorem block in 789.lean
pattern = re.compile(
    r"/-- Straus \[Str66\][^\n]*\n"
    r"@\[category research solved, AMS 5\]\n"
    r"theorem erdos_789\.variants\.isBigO_sq\s*:\s*\n"
    r"[^\n]*=\s*O\[atTop\][^\n]*:=\s*by\n"
    r"\s*sorry",
    re.MULTILINE,
)
new_text, count = pattern.subn(proof_block, orig, count=1)
if count != 1:
    raise SystemExit(f"ERROR: Expected 1 match for erdos_789.variants.isBigO_sq sorry block, found {count}.")

target_path.write_text(new_text, encoding="utf-8")
print("Successfully patched FormalConjectures/ErdosProblems/789.lean (replaced 1 sorry).")
PY

git diff --stat FormalConjectures/ErdosProblems/789.lean

echo "=== [3/3] Committing, pushing branch, and opening PR ==="
git add FormalConjectures/ErdosProblems/789.lean
git commit -m "feat(ErdosProblems/789): prove erdos_789.variants.isBigO_sq (Straus upper bound)"
git push -u origin feat/erdos-789-isBigO-sq --force-with-lease

gh pr create \
  --repo google-deepmind/formal-conjectures \
  --head Sun16z:feat/erdos-789-isBigO-sq \
  --base main \
  --title "feat(ErdosProblems/789): prove erdos_789.variants.isBigO_sq (Straus upper bound)" \
  --body-file "$PR_BODY_FILE"

echo "Done!"
