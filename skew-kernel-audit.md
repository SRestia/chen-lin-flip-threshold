# Sharp skew-kernel bound on a finite probability space

The sharp constant is due to Andrzej Grzesik, Daniel Il’kovič, Bartłomiej Kielak and Daniel Král’, Proposition 2.3 of *Quasirandom forcing orientations of cycles*. Chen and Lin use it as Theorem 2.7 with entries in $[-1/2,1/2]$. Doubling the kernel gives the operator norm bound $2/\pi$. [Grzesik et al.](https://arxiv.org/abs/2212.09343) · [Chen and Lin](https://arxiv.org/html/2609.14655v1#S2.SS3)

The accompanying Lean proof treats every finite index set and probability weights $w_i\ge 0$ with $\sum_iw_i=1$. It shows that each real skew matrix $|A_{ij}|\le1$ satisfies
\[
\sum_i w_i\left(\sum_jw_j A_{ij}v_j\right)^2\le {4\over\pi^2}\sum_i w_i v_i^2 .
\]
It allows individual weights to vanish. For real numbers $x_i$, a signed weight vector of total mass zero has nonpositive energy for the kernel $|x_i-x_j|$. The proof integrates the square of a sum of interval indicators. Projecting angles onto a real line and integrating the direction gives conditional negative definiteness for $|\sin(\theta_i-\theta_j)|$. Comparing a measure with a rotated copy and averaging that rotation yields the sharp angular bound. Antisymmetrizing the bilinear form, applying the angular bound to planar vectors $(u_i,v_i)$, and testing at $u=(\pi/2)Av$ gives the stated result.

## Rebuild

In the pinned formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its Mathlib cache and Lean 4.33.1, run `lake env lean /absolute/path/to/SkewKernelNorm.lean`. The source imports Mathlib. Its SHA-256 is `70703df3a5ec2d50deb42623b4a3c4f76fb410aa60764e0c8fd5ac6c052f8131`.

Verified on 2026-12-03 with exit code 0. Lean printed `'ChenLin.SkewNorm.skew_kernel_square_norm' depends on axioms: [propext, Classical.choice, Quot.sound]`. [Lean source](SkewKernelNorm.lean)
