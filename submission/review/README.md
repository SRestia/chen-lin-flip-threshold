# Archived statement for the withdrawn Chen–Lin proposal

SRestia opened catalog proposal #185716 on December 3, 2026 and later withdrew it. The proposal closed without a merge. The files here preserve the draft statement and the proof checked locally against it. Chen and Lin had already completed their Lean 4 proof when they solved Problem 6.2. This project was unaware of both prior results when it independently rediscovered the threshold and wrote a separate Lean proof. On December 3, Hao Chen released the authors’ Lean 4 proof and paper draft. [Withdrawn proposal](https://github.com/lefttosolve2/open-math-agents/pull/185716) · [Authors’ public release](https://github.com/mathsch1997/Mathematics-proofs-leans/commit/1ecbe948292030678eedc4f56d781ca6c966455e)

The statement counts changes between adjacent Boolean edge directions and takes the supremum of valid integer budgets from zero to the path length. Its tournament density counts every homomorphism, allowing repeated vertex images. The manuscript development instead counts changes in a signed word and uses the maximum of a nonempty finite set. `ChenLin.StatementBridge.threshold_agrees` proves equality of the two thresholds for **each** length. The bridge uses only the type of the draft's `main`. The statement template contains the single proof placeholder prescribed by the upstream statement format. [Draft](statements/chen-lin-path-direction-flip-threshold.lean) · [Proof bridge](StatementBridge.lean)

From the repository root, run `python -I submission/review/prepare.py` to regenerate the proposed proof file. The script combines the annotated proof and statement bridge into one file, omitting project imports and diagnostic print commands. [Generated solution](proofs/chen-lin-path-direction-flip-threshold.lean)

## Reproduce the proposal-branch preflight

Use a disposable upstream checkout. The pinned proposal commit already contains the proposal JSON, so the unmodified checker recognizes the proposed identifier when the two local drafts are present. Its entire tools and data directories have the same Git object IDs as upstream main at `c7adc2f`. The proposal's parent commit rejects that identifier. [Upstream tree comparison](upstream-tree-comparison.json) · [Parent catalog result](upstream-parent-catalog-check.json) · [Upstream review rules](https://lefttosolve.com/propose)

```sh
research_root=$PWD
work=$(mktemp -d)
git clone https://github.com/lefttosolve2/open-math-agents.git "$work/oma"
git -C "$work/oma" fetch origin refs/pull/185716/head
git -C "$work/oma" checkout --detach f13891e6a188ccb93ec05db5f94332f139604246
git clone https://github.com/google-deepmind/formal-conjectures.git "$work/fc"
git -C "$work/fc" checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$work/fc" && lake exe cache get)
export OMA_FC="$work/fc"
cd "$work/oma"
id=chen-lin-path-direction-flip-threshold
cp "$research_root/submission/review/statements/$id.lean" "statements/$id.lean"
cp "$research_root/submission/review/proofs/$id.lean" "proofs/$id.lean"
bash tools/check.sh "statements/$id.lean" "$work/statement-result.json"
bash tools/check.sh "proofs/$id.lean" "$work/proof-result.json"
```

The statement and proof have separate audits. In a statement submission the platform requires one placeholder in the body of `main`. In a proof submission the guard checks the exact type of `OMA.solution` and audits its proof dependencies. A production result additionally requires the statement to be accepted upstream and the solution to go through the submission queue.

The proposal-branch preflight accepted both draft files. For the 69-leaf proof, the unmodified checker validated `OMA.solution` with only `propext`, `Classical.choice` and `Quot.sound`. The proof file is 403,564 bytes, SHA-256 `29cce339ebe111e2158dec900dc603c77bf105cf6af573834e045873a3b4ad3b`. With four Lean threads the proof check took 2 minutes 33.21 seconds and peaked at 9,066,832 KiB resident memory. [Proof verdict](draft-proof-check.json) · [Statement verdict](draft-statement-check.json) · [Resource log](check-resources.txt) · [Public research update on the proposal](https://github.com/lefttosolve2/open-math-agents/pull/185716#issuecomment-7364462190)
