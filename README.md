# Complete histogram likelihood on the pure-parity family

This development formalizes Proposition 3.1, “Complete histogram likelihood,” of Zhonghan Wang, [Estimating Joint Queries from Unlinked Block Histograms](https://doi.org/10.5281/zenodo.25441120), version 1.3.1-signed. It covers a single finite batch, including the explicit directed information bound. The asymptotic experiments, unrestricted minimax theorems and heterogeneous estimation procedures are outside its scope.

## Observation and probability law

A batch has $b$ ordered rows. Each block $h$ has a nonempty finite alphabet $A_h$. A full symbol records the entire block value, including any fields outside the query. The ordered array is $x=(x_{hi})$. The null is uniform over all such arrays. The density at parameter $t$ relative to this null is

$$L_t(x)=\prod_{i=1}^b\left(1+t\prod_h f_h(x_{hi})\right).$$

Each released table is a multiset of complete symbols. Multiplicities agree with the histogram counts. Block labels survive, and row indices disappear. The Lean definitions `release`, `outcomes` and `mass` specify the observation map, its finite image and the exact law

$$Q_t(y)=\mathbb E_0[\mathbf 1_{\{\mathrm{release}(x)=y\}}L_t(x)].$$

The index type `Fin k` in Lean ranges over **all** released blocks. Write $r=|T|$ for the number of blocks meeting the query, denoted $k$ in the paper. The condition `Pure T f` requires $f_h^2=1$ and zero uniform mean for $h\in T$, and $f_h=1$ elsewhere. The distributional results take $r>0$. The nonnegativity and normalization theorems together give a probability law for $|t|\le1$. The polynomial identities also hold for real $t$ outside that interval.

For the paper's binary model, $A_h$ is the type of Boolean strings of length $d_h$. The set $S_h$ selects the queried coordinates in block $h$. The function `parity` multiplies the associated signs, with true encoded as $-1$. The lemma `cube_pure` proves the required conditions for $T=\{h:S_h\ne\varnothing\}$. The theorem `cube_kl_bound` uses $s=\sum_h |S_h|$.

## The finite identities

Put $c_m=\binom bm$. For each table, `localMean` is the elementary symmetric sum of degree $m$ in its $b$ signs, divided by $c_m$. Repeated symbols have separate copies. The coefficient `coeff` is $H_m=c_m\prod_h U_{hm}$. For $0\le m\le b$, each untouched block contributes one. The expression `scale r c` is $c^2(c^{-1})^r$, equal to $c^{2-r}$ for positive $c$.

| Lean declaration in `BlockHistograms` | Conclusion |
| --- | --- |
| `likelihood` | Every feasible table tuple has positive null mass and $Q_t/Q_0=\sum_{m=0}^b t^m H_m$. |
| `orthogonality` | $\mathbb E_0[H_mH_n]=\mathbf 1_{m=n}c_m^{2-r}$ for degrees in the batch range. Higher coefficients vanish. |
| `total_mass`, `mass_nonneg` | Mass sums to one and every term is nonnegative on the parameter interval. |
| `chiSq_exact` | $\chi^2(Q_t\Vert Q_0)=\sum_{m=1}^b t^{2m}c_m^{2-r}$. |
| `kl_bound` | For $b\ge1$, $s\ge r\ge1$ and $\lvert t\rvert\le1/2$, the directed divergence is at most $\bigl(4/3+4(\max(s-2,0))!\bigr)t^2 b^{2-r}$. |
| `cube_pure`, `cube_kl_bound` | The sign conditions and the bound hold for arbitrary binary block widths and query subsets, with nonempty support for the bound. |

## Proof outline

A row permutation relates any two index subsets of equal size. It preserves the full multiset in a block and permutes the finite sum over ordered columns. Averaging over all subsets of that size therefore produces the conditional elementary symmetric mean. Factoring the finite sums across blocks and expanding the ordered likelihood gives the ratio.

For the null second moments, distinct row subsets have a coordinate appearing exactly once. Summing its balanced sign gives zero. Matching subsets give one before normalization. Multiplying across touched blocks gives the claimed exponent. Squaring the likelihood after removing its constant term then leaves the diagonal sum, including $m=b$.

A tangent inequality for the logarithm gives $D(Q_t\Vert Q_0)\le\log(1+\chi^2)$. For one touched block the argument of the logarithm equals $(1+t^2)^b$. With $r=p+2$, the interior binomial coefficients are at least $b$. The resulting geometric sum costs at most $4t^2b^{-p}/3$. The last term costs at most $4p!t^2b^{-p}$ by $b^p/p!\le e^b\le4^b$. This treatment includes $b=1$ and $t=0$.

## Checking the result

Build with `lake build Solution Challenge` using the committed toolchain and manifest.
[Challenge.lean](Challenge.lean) records the definitions and eight theorem statements.
Its placeholders keep it independent of [Solution.lean](Solution.lean), which contains all proofs.
In a separate Lean file, use `import Solution` and, for example, `#print axioms BlockHistograms.cube_kl_bound`.
Each theorem depends on just `propext`, `Classical.choice` and `Quot.sound`.

This repository snapshot contains the Lean development and its documentation under Apache-2.0. The cited preprint is distributed separately under its original terms.
