# Research · 王钟瀚 / Zhonghan Wang

[ORCID 0009-0005-0318-3804](https://orcid.org/0009-0005-0318-3804)

[A fixed-trace criterion for the symmetric nonnegative inverse eigenvalue problem of order five](https://wangzhonghan311.github.io/research/sniep5/) · [Lean 4](https://github.com/Wangzhonghan311/sniep5)

## When Is Bandit Optimal Transport Learnable?

**Smoothness and Feedback under Fixed Marginals**  
Zhonghan Wang · Preprint · 20 December 2026 · Zenodo v1.0.1

The paper studies minimax regret for optimal transport with fixed marginals and unknown costs. It identifies a Sobolev smoothness threshold for aggregate feedback and compares the regret rates under aggregate and located feedback.

本文研究固定边际和未知成本下的最优传输，给出聚合反馈下的 Sobolev 光滑度临界条件，并比较聚合反馈与可定位反馈的最小最大遗憾速率。

- [Zenodo record and DOI](https://doi.org/10.5281/zenodo.25440950)
- [Paper page](https://wangzhonghan311.github.io/research/) with the abstract and full-text PDF.
- [Preprint PDF](https://zenodo.org/records/25440950/files/Bandit_OT_author_revision.pdf?download=1)
- [Reproducibility archive](https://zenodo.org/records/25440950/files/bandit_ot_reproducibility_v2.3.2.zip?download=1) with experiment and plotting scripts, frozen results, checksums, and rerun instructions.
- [GitHub Release v1.0.1](https://github.com/Wangzhonghan311/research/releases/tag/v1.0.1) with the PDF, reproducibility archive, LaTeX sources, and SHA-256 checksums.
- [Lean 4 supplement](formalization/) verifies the two mean KL bounds given the Gaussian transcript KL identities.

### Contributions

Zhonghan Wang led this research, set its objectives and verification requirements, and takes responsibility for the paper. Language models assisted with developing and checking the mathematical arguments and drafting the manuscript. A separate model family checked four components of the derivations.

The [original preprint](https://doi.org/10.5281/zenodo.24869808) appeared on 6 December 2026. Version 1.0.1 clarifies the research contributions. The mathematics, figures and reproducibility archive are unchanged.

### Research question and main results

This preprint studies minimax regret in bandit optimal transport with fixed marginals and unknown costs, comparing a noisy plan integral (aggregate feedback) with a noisy cost at a revealed pair (located feedback).

- For periodic uniform (Haar) marginals on a d-dimensional torus, the aggregate-feedback Sobolev learnability threshold is s = d/2. Worst-case cumulative regret is linear for smooth amplitude-capped Sobolev costs at or below the threshold; above it, for a = s − d/2 in (0, 2], the minimax regret exponent is 1 − a/(3d + 2a), up to logarithmic factors.
- For a common bounded α-Hölder cost class with uniform cube marginals, equal fixed positive Gaussian sensor-noise variance and equal paid-label budgets, the aggregate and located minimax regret exponents are 1 − α/(3d + 2α) and 1 − α/(2d + 2α), respectively. The located policy also uses uncharged marginal samples and batch assignment. For d = 2 and α = 1, the exponents are 7/8 and 5/6.
- Under exact plan-mean measurements with independent sensor noise and no extra design noise, averaging q_T ≍ T^[d/(2d+2α)] measurements per bill recovers the located-feedback exponent in the paper's comparison.

The precise assumptions, definitions, proofs, and scope are given in the linked preprint. The rates concern the specified statistical feedback models, not unrestricted optimal transport or practical wall-clock performance. This is a preprint, not a claim of peer-reviewed acceptance.

**中文概述：** 在周期均匀边际和聚合反馈的 Sobolev 模型中，论文研究光滑度临界点 $s=d/2$，并刻画临界点附近的 minimax regret 速率。在共同的有界 Hölder 成本类、均匀立方体边际与相同高斯传感噪声及付费标签预算下，论文比较聚合反馈和可定位反馈的遗憾指数；二维 Lipschitz 情形分别为 $7/8$ 和 $5/6$。具体条件及证明以公开论文为准。

**Keywords:** bandit optimal transport, minimax regret, learnability, fixed marginals, Sobolev smoothness, Hölder costs, aggregate feedback, located feedback, singular couplings, online learning, continuum bandits, learning theory.

### Citation

Wang, Z. (2026). *When Is Bandit Optimal Transport Learnable? Smoothness and Feedback under Fixed Marginals* (Version 1.0.1) [Preprint]. Zenodo. [10.5281/zenodo.25440950](https://doi.org/10.5281/zenodo.25440950)

```bibtex
@misc{wang2026banditot,
  author = {Wang, Zhonghan},
  title = {When Is Bandit Optimal Transport Learnable? Smoothness and Feedback under Fixed Marginals},
  year = {2026},
  month = dec,
  howpublished = {Zenodo preprint, version 1.0.1},
  doi = {10.5281/zenodo.25440950},
  url = {https://doi.org/10.5281/zenodo.25440950}
}
```

Machine-readable citation metadata: [CITATION.cff](CITATION.cff).

Academic landing page source: [docs/index.html](docs/index.html).
