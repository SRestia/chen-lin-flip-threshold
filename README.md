# The direction-flip threshold for tournament anti-Sidorenko paths

Hao Chen and Yupeng Lin had already completed their Lean 4 proof when they solved Problem 6.2. Both the mathematical solution and its Lean formalization therefore predate this project. Unaware of either, we independently rediscovered the exact threshold and wrote and checked a separate Lean 4 proof. On December 3, 2026, Hao Chen publicly released the authors’ Lean 4 proof and paper draft. [Authors’ public release](https://github.com/mathsch1997/Mathematics-proofs-leans/commit/1ecbe948292030678eedc4f56d781ca6c966455e)

For an oriented path on $n$ edges, count one flip at each internal source or sink. Write $f(n)$ for the largest $m$ in $\{0,\ldots,n\}$ for which **every** orientation with fewer than $m$ flips has homomorphism density at most $2^{-n}$ in **every** finite nonempty tournament. The Lean theorem `ChenLin.PathThreshold.exact_liminf` answers Hao Chen and Yupeng Lin's Problem 6.2.

$$\liminf_{n\to\infty} f(n)/n = (1-4/\pi^2)/2.$$

Both bounds in this equality have unconditional kernel proofs. The axiom audit prints only `propext`, `Classical.choice` and `Quot.sound`. The accompanying manuscript also derives a bounded-error estimate for individual lengths. [Exact theorem](FlipThreshold.lean) · [Definition of the threshold](PathThreshold.lean) · [Rebuild the independent single-file proof](submission/REBUILD.md)

[English manuscript](chen-lin-flip-threshold.pdf) · [TeX source](chen-lin-flip-threshold.tex) · [Chinese derivation and reproduction guide](README.zh.md)

## Reproduce the certificate checks

The certificates use the Python standard library. The clean replay ran with Python 3.12.3 and assertions enabled. The independent finite-host reconstruction has a fifth entry point.

```sh
sha256sum -c SHA256SUMS.txt
python -I -S chen_lin_flip_threshold_certificate.py
python -I -S check_flip_finite_band.py
python -I -S check_flip_upper.py
python -I -S verify_flip_lower_independent.py
python -I -S check_flip_explicit_hosts.py
```

The manifest covers the archived manuscript and its 25 companion files. The main verifier prints `All certificate assertions passed.` The finite-length verifier checks lengths 2 through 99. The direct perturbation and window calculations agree on all 8,190 nonempty words of length at most 12.

The clean replay also reconstructs all six explicit counterexample hosts and reproduces the ten short-segment certificate files byte for byte. [Replay output and generated file hashes](submission/clean-certificate-results.txt)

## Reproduce the Lean checks

The toolchain is Lean 4.33.1, with Mathlib pinned to commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a clean checkout run

```sh
lake exe cache get
lake build
```

A fresh clone rebuilt all 63 project modules using the pinned dependency cache. The default target then completed successfully. [Modular build receipt](submission/clean-project-receipt.txt)

The upper bound passes from finite cyclic spectra to oriented words, then realizes strict violations in ordinary finite tournaments. The lower bound splits a word into consistently directed segments and controls their operators on each finite host. The regular case follows from contraction. For positive degree variance, centered moment recurrences propagate norm estimates to arbitrarily long segments. [Upper bound](FlipThresholdUpper.lean) · [Segment reduction](SegmentLower.lean) · [Recurrence](PurePathRecurrence.lean)

The 39-row and five-box estimates cover every length from ten onward, and lengths from eight onward at degree variance at least $0.23$. The sharp weighted skew-kernel norm is $2/\pi$. [Long-segment rows](LongBoxTable.lean) · [High-variance theorem](HighVarianceSegments.lean) · [Sharp norm and attribution](skew-kernel-audit.md)

Lengths one through three have direct proofs. For the remaining short lengths four through nine, ten subdivision trees cover the continuous moment domains. Lean verifies all 69 leaves by exact integer arithmetic and transfers the resulting Gram bounds to the actual finite host. The final theorem combines these estimates with the long-segment and upper-bound proofs. [Three-edge proof](TripleTransfer.lean) · [Short-segment certificates](GramFinite.lean) · [Derivation of the certificate test](flip-finite-gram-verification.md) · [Assembly](ThresholdAssembly.lean)

SRestia opened catalog proposal #185716 on December 3, 2026, and later withdrew it. The proposal closed without a merge. The archived draft defines flips directly on Boolean words. A separate theorem identifies its threshold with the research definition at every finite length. The upstream checker accepted the proof against that draft in a local checkout of the proposal branch. [Withdrawn proposal #185716](https://github.com/lefttosolve2/open-math-agents/pull/185716) · [Statement and proof bridge](submission/review/README.md) · [Local checker verdict](submission/review/draft-proof-check.json)

## Attribution

Hao Chen and Yupeng Lin posed the exact-value question and proved the $1/1665$ asymptotic lower bound. The trureturing project and Haobo Ma and Wenlin Zhang had previously proved convergence in Question 6.1. SRestia is publishing this computational research manuscript and its AI-assisted derivations for independent inspection. The manuscript uses the sharp skew-kernel norm bound and the directed-path result identified in its references.

[Chen and Lin, Section 6](https://arxiv.org/html/2609.14655v1#S6) · [trureturing's Question 6.1 release](https://www.trureturing.org/research/chen-lin-2026-question-6-1-flip-threshold-limit/) · [Ma and Zhang's Zenodo note](https://doi.org/10.5281/zenodo.24485687)

## Difficulty in our project

In our project this problem is rated **58/120, layer 3-high**. The original authors solved it first; our work is an independent rediscovery.

**How we score.** The score rates the difficulty of the problem itself, as it stood before it was solved; it is not lowered by later tools (including our own methods) or by how quickly we solved it. It is subjective, with an error of about ±10. One AI model proposes the score and a model from another vendor challenges and adjusts it. The scale runs from 1 to 120 in six layers of 20 points, each split into low, medium and high thirds, with Millennium Prize problems at 120. Effort grows roughly by an order of magnitude per layer. Solved famous problems are placed by their difficulty before they were solved. Calibration points: Elizalde's Conjecture 6.2 ≈ 52 and Chen–Lin's Problem 6.2 ≈ 58.

| Layer | Score | Typical effort | Reference examples |
| --- | --- | --- | --- |
| 1 | 1–20 | Textbook exercises | — |
| 2 | 21–40 | Hours to days for a strong competitor | Hard olympiad problems |
| 3 (low / medium / high) | 41–47 / 48–53 / 54–60 | Weeks to months for a strong PhD student or an expert | Problems posed at the end of papers; problem-column and Kourovka-type problems |
| 4 (low / medium / high) | 61–67 / 68–73 / 74–80 | Months to years for experts, or large computations | R(4,5) = 25; nonexistence of a projective plane of order 10 |
| 5 (low / medium / high) | 81–87 / 88–93 / 94–100 | Open for decades; breakthroughs by top teams | Sensitivity conjecture; four colour theorem; bounded prime gaps |
| 6 (low / medium / high) | 101–107 / 108–113 / 114–120 | Central problems open for 50–100+ years up to Millennium level | Mordell conjecture; Fermat's Last Theorem; Poincaré conjecture |
