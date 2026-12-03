# Deterministic realization of a finite weighted tournament on oriented paths

Let \(I\) consist of \(s\ge1\) equally likely types. Let \(W_{ij}\in[0,1]\),
\(W_{ii}=1/2\), and \(W_{ij}+W_{ji}=1\) for \(i\ne j\). For a Boolean word
\(w\) of length \(n\), write \(t(w,W)\) for the average of the product of
its \(n\) arc probabilities over all \(s^{n+1}\) vertex-type assignments.
A backward step uses \(W_{ji}\). All maps contribute, including maps with
repeated types.

**Realization theorem.** For every odd integer \(M\ge1\) there is an explicitly
specified finite loopless tournament \(T_M\) on \(sM\) vertices such that,
simultaneously for every oriented path \(w\),
\[
       |t(w,T_M)-t(w,W)|\le |w|/M.
\]
Consequently any strict inequality \(t(w,W)>2^{-n}\) yields a finite witness.
One may take any odd \(M>n/(t(w,W)-2^{-n})\). In the normalized notation
\(K=2W\), the gap in this choice of \(M\) is
\(2^{-n}(\langle1,K^w1\rangle-1)\).

### Construction

Identify the vertices with \((i,a)\in I\times\mathbb Z/M\mathbb Z\). For
\(i<j\) put \(c_{ij}=\lfloor M W_{ij}\rfloor\) and
\(c_{ji}=M-c_{ij}\). Direct \((i,a)\) towards \((j,b)\) precisely when the
least nonnegative residue of \(b-a\) is less than \(c_{ij}\). The opposite
arc is determined for every other pair on these two fibres. Within a fibre,
use the regular tournament whose forward differences are
\(1,\ldots,(M-1)/2\). Set \(c_{ii}=(M-1)/2\). For \(M=1\) there are no
internal arcs. When \(M>1\), every nonzero residue forms a pair with its
negative, and exactly one member is forward. This proves looplessness and
the tournament condition.

Translation and reflection are permutations of the residue classes. Each
vertex of type \(i\) thus has exactly \(c_{ij}\) outgoing neighbours and
\(c_{ji}\) incoming neighbours of type \(j\), including the case \(i=j\).
Write \(U_{ij}=c_{ij}/M\). Then \(|W_{ij}-U_{ij}|\le1/M\) entrywise.
The diagonal error is \(1/(2M)\).

### Equality of weighted and unweighted path counts

For either kernel put \(H_{\emptyset}(i)=1\) and
\[
 H_{bw}(i)=s^{-1}\sum_j W^{(b)}_{ij} H_w(j),
 \qquad W^{(+)}=W,\quad W^{(-)}=W^\mathsf T .
\]
After the next vertex has been chosen, the remaining vertex assignments
are unrestricted. Expanding the recursion and averaging its root gives
exactly \(t(w,W)\). Apply the same recursion to the ordinary adjacency
indicator of \(T_M\), with row averages now over \(sM\) vertices.
Induction on \(w\) shows that its profile at \((i,a)\) equals the profile for
\(U\) at \(i\). Indeed, the \(M\) terms for type \(j\) have a common
continuation profile and give \(c_{ij}\) copies for a forward step and
\(c_{ji}\) for a backward step. Averaging proves \(t(w,T_M)=t(w,U)\).
This computation also counts assignments that revisit a vertex.

On each assignment every factor lies in \([0,1]\). Telescoping the difference
between the two products for \(U\) and \(W\) bounds its absolute value by
the sum of the errors of the \(n\) factors. Averaging proves the theorem.
Thus the perturbation construction in the manuscript needs no probabilistic
rounding or independence assumptions.

### Reproducible finite witnesses

[The verifier](check_flip_explicit_hosts.py) fixes \(s=31\) and
\(M=10^{15}+1\). A single unweighted tournament gives all the examples
below. Its formula uses only integers. The path word changes direction at
positions \(0,2,\ldots,2r-2\) when the gaps between consecutive edges are
numbered from zero. The last column is a lower bound rounded down using
integer division.

| \(n\) edges | \(r\) flips | \(10^{12}(2^n t(w,T_M)-1)\) is at least |
| ---: | ---: | ---: |
| 10 | 4 | 27,974 |
| 32 | 11 | 67,723 |
| 64 | 20 | 27,662 |
| 100 | 31 | 47,683 |
| 200 | 61 | 61,806 |
| 256 | 78 | 84,652 |

The verification compares \(2^n|\operatorname{Hom}(w,T_M)|\) directly
with \((sM)^{n+1}\). It also enumerates every map of a three-edge path into
a separate 15-vertex test tournament for all eight direction words, and
checks the quotient count against this enumeration. The existence theorem
above applies to every finite weighted witness and every length. The six
explicit comparisons are examples of the construction.
