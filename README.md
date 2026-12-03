# The direction-flip threshold for tournament anti-Sidorenko paths

This repository contains a research manuscript and reproduction materials for Hao Chen and Yupeng Lin's Problem 6.2. For an oriented path on $n$ edges, count one flip at each internal source or sink. Write $f(n)$ for the largest $m$ in $\{0,\ldots,n\}$ for which **every** orientation with fewer than $m$ flips has homomorphism density at most $2^{-n}$ in **every** finite nonempty tournament. The manuscript gives the candidate value

$$\liminf_{n\to\infty} f(n)/n = (1-4/\pi^2)/2.$$

The manuscript derives bounds within a constant of the same linear function for all lengths. Lean proves the full upper bound on the displayed liminf for the original finite-tournament definition. The lower-bound manuscript uses rational certificates for its finite inequalities. Its translation into Lean is in progress.

[English manuscript](chen-lin-flip-threshold.pdf) · [TeX source](chen-lin-flip-threshold.tex) · [Chinese derivation and reproduction guide](README.zh.md)

## Reproduce the certificate checks

Use Python 3.13 with assertions enabled. The four entry points use the standard library.

```sh
sha256sum -c SHA256SUMS.txt
python -I -S chen_lin_flip_threshold_certificate.py
python -I -S check_flip_finite_band.py
python -I -S check_flip_upper.py
python -I -S verify_flip_lower_independent.py
```

The manifest covers the archived manuscript and its 25 companion files. The main verifier prints `All certificate assertions passed.` The finite-length verifier checks lengths 2 through 99. The direct perturbation and window calculations agree on all 8,190 nonempty words of length at most 12.

## Reproduce the Lean checks

The toolchain is Lean 4.33.1, with Mathlib pinned to commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a clean checkout run

```sh
lake exe cache get
lake build
```

`ChenLin.PathThreshold.liminf_upper` in [FlipThresholdUpper.lean](FlipThresholdUpper.lean) is the unconditional upper bound. Its proof passes from finite cyclic spectra to oriented words and then realizes strict violations in ordinary finite tournaments. The threshold and its quantifiers appear in [PathThreshold.lean](PathThreshold.lean). The lower-bound work includes the reduction to consistently directed segments, the regular-host case, centered recurrences, and bounds that propagate a finite set of estimates to all longer segments. [Segment reduction](SegmentLower.lean) · [Recurrence](PurePathRecurrence.lean) · [Long-segment bound](HighVarianceTail.lean)

The lower-bound development proves the required operator estimate for **every finite host and every consistently directed segment of length at least ten**. For degree variance at least $0.23$, it holds from length eight. The sharp weighted skew-kernel norm $2/\pi$, the transfer from path means to segment norms, and the continuous parameter ranges in the 39-row and five-box computations all have kernel proofs. [Assembly and remaining short cases](ThresholdAssembly.lean) · [Long-segment rows](LongBoxTable.lean) · [High-variance theorem](HighVarianceSegments.lean) · [Sharp norm and attribution](skew-kernel-audit.md)

The kernel also checks segment lengths one, two and three in all hosts. The statement `FiniteEstimates` lists the remaining ranges for short lengths four to nine used by `answer_of_finite`. [Three-edge proof](TripleTransfer.lean) · [Low-variance one- and two-edge proof](ShortBlockFinite.lean) · [High-variance one- and two-edge proof](HighShortTransfer.lean)

The upstream catalog proposal for this exact question is open for review. [Open Math Agents proposal #185716](https://github.com/lefttosolve2/open-math-agents/pull/185716)

## Attribution

Hao Chen and Yupeng Lin posed the exact-value question and proved the $1/1665$ asymptotic lower bound. A separate trureturing development addresses Question 6.1, the existence of a limit. SRestia is publishing this computational research manuscript and its AI-assisted derivations for independent inspection. The manuscript uses the sharp skew-kernel norm bound and the directed-path result identified in its references.

[Chen and Lin, Section 6](https://arxiv.org/html/2609.14655v1#S6) · [trureturing's Question 6.1 release](https://www.trureturing.org/research/chen-lin-2026-question-6-1-flip-threshold-limit/)
