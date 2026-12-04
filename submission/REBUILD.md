# Rebuild the Chen–Lin standalone proofs

These instructions rebuild this project’s independently written Lean proofs. Chen and Lin had already completed their Lean 4 proof when they solved Problem 6.2. Unaware of their prior solution and formalization, this project independently rediscovered the threshold and produced a separate Lean proof. Hao Chen publicly released the authors’ own Lean 4 proof and paper draft on December 3, 2026. [Authors’ public release](https://github.com/mathsch1997/Mathematics-proofs-leans/commit/1ecbe948292030678eedc4f56d781ca6c966455e)

Run the following commands from the repository root with Python 3.10 or later, Git, the pinned Lean 4.33.1 toolchain and a mathlib checkout with its compiled dependency caches. Set `MATHLIB_DIR` to that checkout.

## Exact threshold

The Lean kernel verified \(\liminf_{n\to\infty} f(n)/n=(1-4/\pi^2)/2\) for finite tournaments from one 406,177-byte file containing 63 project modules and the 69-leaf Gram certificate. Its SHA-256 is `2b9db2a63f4018c5c7aa2796d021bca6114faf54c373e6dd439845011fb1a81d`. A separate generation from the Git archive of commit `8a57198ae30440a546f9ace6b97e213f559eb46a` produced identical bytes. [Standalone proof](FlipThresholdStandalone.lean) · [Kernel receipt](FlipThresholdReceipt.json)

Lean exited with status 0. The final theorem `ChenLin.PathThreshold.exact_liminf` reports exactly `propext`, `Classical.choice` and `Quot.sound`. The receipt records 130 distinct declaration audits, 22 direct upstream dependencies, and 35 linter warnings about unused variables, simplifications and tactic style.

The earlier 1,230-leaf version has a separate standalone proof and kernel receipt. [Earlier proof](https://github.com/SRestia/chen-lin-flip-threshold/blob/6d2bd04e45da7ae7fc8dbf9883be4d2cdf19946b/submission/FlipThresholdStandalone.lean) · [Earlier kernel receipt](https://github.com/SRestia/chen-lin-flip-threshold/blob/6d2bd04e45da7ae7fc8dbf9883be4d2cdf19946b/submission/FlipThresholdReceipt.json)

~~~~bash
python3 submission/bundle.py FlipThreshold \
  --audit ChenLin.PathThreshold.exact_liminf \
  --output /tmp/FlipThresholdStandalone.lean \
  --receipt /tmp/FlipThresholdReceipt.json \
  --expect-sha256 2b9db2a63f4018c5c7aa2796d021bca6114faf54c373e6dd439845011fb1a81d \
  --mathlib "$MATHLIB_DIR" --lean "$HOME/.elan/bin/lean"
cmp submission/FlipThresholdStandalone.lean /tmp/FlipThresholdStandalone.lean
~~~~

## Upper bound

The upper-bound proof combines eight local modules and is 62,153 bytes with SHA-256 `91554fa8c96f754d3fc57160d127c6ed88fb63e25904ece44b8d3076eafed74d`. The local kernel receipt records the sources, direct imports, Lean version and axiom queries. [Proof](FlipThresholdUpperStandalone.lean) · [Kernel receipt](FlipThresholdUpperReceipt.json)

~~~~bash
python3 submission/bundle.py FlipThresholdUpper \
  --audit ChenLin.PathThreshold.liminf_upper \
  --output /tmp/FlipThresholdUpperStandalone.lean \
  --receipt /tmp/FlipThresholdUpperReceipt.json \
  --expect-sha256 91554fa8c96f754d3fc57160d127c6ed88fb63e25904ece44b8d3076eafed74d \
  --mathlib "$MATHLIB_DIR" --lean "$HOME/.elan/bin/lean"
cmp submission/FlipThresholdUpperStandalone.lean /tmp/FlipThresholdUpperStandalone.lean
~~~~

## Verification environment

The checker makes a fresh local clone at mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and runs Lean on one source file in that clone. Its library search path contains the installed Lean standard library, prebuilt mathlib and the packages listed in mathlib's pinned manifest. It verifies the cached dependency revisions, checks that each bundled project module has zero compiled copies in that path and validates Lean's resolved direct dependencies. The upper-bound theorem reports exactly `propext`, `Classical.choice` and `Quot.sound`.

For another entry point, supply its local module name and fully qualified theorem name to `--audit` and choose new output and receipt paths. Multiple entry modules share one topological closure. `--all` includes every root-level project module. Each source occupies a separate Lean section, retaining its options, namespace scopes and existing axiom queries. Repeated private names in the same namespace receive module-specific names, including their field-notation references. With `--mathlib`, the tool writes the requested source file and receipt after the kernel check succeeds. These files record local verification; platform decisions have their own receipts.
