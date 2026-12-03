# Rebuild the standalone upper-bound proof

The archived single file proves \(\liminf f(n)/n\le(1-4/\pi^2)/2\) for the repository's finite-tournament definitions. Its eight local Lean modules are included in dependency order. The generated file is 62,153 bytes with SHA-256 `91554fa8c96f754d3fc57160d127c6ed88fb63e25904ece44b8d3076eafed74d`. The local kernel receipt records the sources, direct imports, Lean version and axiom queries. [Proof](FlipThresholdUpperStandalone.lean) · [Kernel receipt](FlipThresholdUpperReceipt.json)

Run the following from the repository root with Python 3.10 or later, Git, the pinned Lean 4.33.1 toolchain and a mathlib checkout with its compiled dependency caches. Set `MATHLIB_DIR` to that checkout.

~~~~bash
python3 submission/bundle.py FlipThresholdUpper \
  --audit ChenLin.PathThreshold.liminf_upper \
  --output /tmp/FlipThresholdUpperStandalone.lean \
  --receipt /tmp/FlipThresholdUpperReceipt.json \
  --expect-sha256 91554fa8c96f754d3fc57160d127c6ed88fb63e25904ece44b8d3076eafed74d \
  --mathlib "$MATHLIB_DIR" --lean "$HOME/.elan/bin/lean"
cmp submission/FlipThresholdUpperStandalone.lean /tmp/FlipThresholdUpperStandalone.lean
~~~~

The checker makes a fresh local clone at mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and runs Lean on one source file in that clone. Its library search path contains the installed Lean standard library, prebuilt mathlib and the packages listed in mathlib's pinned manifest. It verifies the cached dependency revisions, checks that each bundled project module has zero compiled copies in that path and validates Lean's resolved direct dependencies. The upper-bound theorem reports exactly `propext`, `Classical.choice` and `Quot.sound`.

For another entry point, supply its local module name and fully qualified theorem name to `--audit` and choose new output and receipt paths. Multiple entry modules share one topological closure. `--all` includes every root-level project module. Each source occupies a separate Lean section, retaining its options, namespace scopes and existing axiom queries. Repeated private names in the same namespace receive module-specific names, including their field-notation references. With `--mathlib`, the tool writes the requested source file and receipt after the kernel check succeeds. These files record local verification; platform decisions have their own receipts.
