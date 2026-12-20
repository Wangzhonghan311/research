# Finite-horizon lower bounds for bandit optimal transport

This Lean 4 development by Zhonghan Wang formalizes the information-to-regret argument in Appendix C.2–C.3 of [When Is Bandit Optimal Transport Learnable? Smoothness and Feedback under Fixed Marginals, v1.0.1](https://doi.org/10.5281/zenodo.25440950). It reuses the row-mass and mean-information proofs from the [earlier DeletedRow.lean supplement](https://github.com/Wangzhonghan311/research/blob/6659e188a53add7f49f6332722e2053be82016f3/formalization/DeletedRow.lean).

The main theorem is `BanditOT.coupling_regret_power`. It proves a conditional lower bound on expected cumulative excess population cost against an optimal coupling. The theorem quantifies over all probability couplings with the prescribed marginals, including singular ones. Its inputs include the geometric envelopes, permutation alignment witnesses and a Gaussian transcript identity described below.

## Statement

Let $T,d$ be positive integers. Fix positive $α,κ,σ,γ$ and write

$$
c=κ(1-e^{-1}),\qquad C=\max\{1,(4/c)^{1/d}\},\qquad γ\le σc/2.
$$

For $η=3$ under aggregate feedback or $η=2$ under located feedback, set

$$
m=\left\lceil C T^{1/(ηd+2α)}\right\rceil,\qquad q=m^d,\qquad A=γ/m^α.
$$

For every labeling $J:[q]\to[q]$, the bill for a coupling $p$ is

$$
B_J(p)=\int\left(\tfrac12-A\sum_i w_{i,J(i)}(z)\right)\,dp(z).
$$

Labels may collide. Given the hypotheses below, there is a deterministic $J$ and a coupling $p^\star$ minimizing $B_J$ over all couplings of the specified marginals such that

$$
\mathbb E_{ν_J} \sum_{t=1}^T [B_J(p_t)-B_J(p^\star)]
\;\ge\; \frac{γc}{2(C+1)^α} T^{1-α/(ηd+2α)}.
$$

The worst labeling may depend on the policy, horizon and feedback experiment.

## Assumptions and their role

* **Geometry.** In `Envelopes`, measurable bumps $w_{ij}$ take values in $[0,1]$. Their row sums are bounded pointwise by source functions $r_i(x)$ of marginal integral $1/q$, and their column sums by target functions $g_j(y)$ of marginal integral $κ/q$. Each permutation $π$ admits a coupling with $g_{π(i)}(y)\le w_{i,π(i)}(x,y)$ almost surely for every row. For the paper's tents the intended functions are source-cell indicators and target-cell local heights. Within-cell translations provide the intended witnesses. The Lean proof uses these hypotheses to obtain the integrated row and column bounds and then constructs an optimal comparator for every possibly colliding labeling.
* **Experiment.** The actions $p_t$ are measurable functions of a common transcript. The restored transcript laws $ν_J$ are probability measures. For each row and fixed other labels, `GaussianIdentity` supplies a common deleted law $μ$ for all restored columns. The divergence $D(μ\Vert ν_{J[i\gets j]})$ must be finite and equal to $A^2/(2σ^2)$ times the deleted-law expectation of the sum of the charges. The aggregate charge is $(\int w_{ij}\,dp_t)^2$. The located charge is $\int w_{ij}^2\,dp_t$. Both are written explicitly in the fixed-marginal theorem. This finiteness condition excludes interpreting infinite KL as zero through `ENNReal.toReal`.
* **Parameters.** The analytic lower bound uses $γ\le σc/2$. The additional restrictions $α\le 1$ and $γ\le\min(1/2,L/2^α)$ in the paper ensure the concrete costs lie in the prescribed Hölder class. The abstract implication does not need those restrictions. On the paper's disjoint tent interiors the sum in the bill equals the maximum in the original cost.

## Proof and comparison targets

All ten names in `comparator.json` have the prefix `BanditOT.`.

| Lean declaration | Checked conclusion |
| --- | --- |
| `boundedTestKL` | For a measurable test in $[0,1]$, twice the squared expectation difference is at most the finite KL. The proof uses exponential tilting and Mathlib's Hoeffding lemma. |
| `occupancy_sum` | Over all $q^q$ labelings the mean number of occupied targets equals $q[1-(1-1/q)^q]$. |
| `aggregate_lower`, `located_lower` | A deterministic label realization gives the finite bound below, with the exact occupancy factor and respective information exponents 3 and 2. |
| `aggregate_power`, `located_power` | The rounded grid yields the stated horizon power with its explicit constant for the projected comparator gap. These two lemmas also allow $α=0$. |
| `exponent_gap` | The aggregate lower exponent exceeds the located lower exponent by $αd/[(2d+2α)(3d+2α)]$ for $α>0$. |
| `exact_comparator` | The maximum integrated reward is $κD_J/q$, where $D_J$ counts occupied columns. One representative per occupied column extends to a permutation. |
| `tent_regret_power` | The projected bound gives expected regret against an optimal feasible action under the integrated matrix hypotheses. |
| `coupling_regret_power` | The preceding result applies to the actual integrals and fixed-marginal couplings in the statement above. |

For any positive $q,T$ before grid calibration, the finite projected bound is

$$
AT\left[κ\{1-(1-1/q)^q\}-1/q-\frac A{2σ}\sqrt{T/q^η}\right].
$$

The proof tests the normalized committed bump mass $(q/T)\sum_t\int w_{ij}\,dp_t$ directly. Its row sum is at most one even for a singular coupling. It never imposes that pathwise bound on the realized count of sampled pairs. Resampling one coordinate preserves the uniform sum over labelings. This connects the deleted-law estimates to the deterministic hard instance.

## Scope and reproduction

The formalization leaves open the construction and regularity of the concrete cube tents, verification of the envelope and translation hypotheses for that construction, and derivation of the two transcript identities from nonanticipating Gaussian observation kernels. It treats the population cost of each committed coupling. It does not formalize the sampling-to-population reduction, the minimax upper bounds, the full oracle separation, or the Sobolev phase transition. A difference of lower-bound exponents alone cannot prove a separation of minimax rates.

The pinned compiler is Lean 4.37.0-rc2 with Mathlib commit `4ff82958b7858075a295783dd7afde928a214438`. From a project with these dependencies available, run

```sh
lake build Solution Challenge
```

To inspect any proof, use `import Solution` and e.g. `#print axioms BanditOT.coupling_regret_power` in a separate Lean file.
The ten comparison statements in `Challenge.lean` use placeholders. The ten proofs in `Solution.lean` depend only on `propext`, `Classical.choice` and `Quot.sound`.

The Lean development and accompanying documentation in this snapshot use Apache-2.0. The cited paper is distributed separately.
