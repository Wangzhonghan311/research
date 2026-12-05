# Lean 4 supplement · Deleted-row information bounds

This supplement corresponds to “Information Lower Bounds and the Hölder Comparison” in the [v1.0.0 preprint](https://doi.org/10.5281/zenodo.24869808).

| Lean theorem | Mathematical claim |
| --- | --- |
| `rowSquareSum_le` | A nonnegative finite row of mass at most \(m\) has sum of squares at most \(m^2\). |
| `aggregateMeanKL_le` | A row-mass bound of \(1/q\) gives mean transcript KL at most \(A^2T/(2\sigma^2q^3)\) under aggregate feedback. |
| `locatedMeanKL_le` | A row bound of \(1/q\) for the integrated squared tent gives mean transcript KL at most \(A^2T/(2\sigma^2q^2)\) under located feedback. |

The probability space for the common deleted-row transcript is arbitrary. The proofs take the Gaussian transcript KL identities and integrability as hypotheses. They cover the averaging and row-budget step of the lower bound. The Gaussian KL chain rule, the passage from KL to regret, and the full minimax results remain in the paper proof.

## Check the proof

With Lean 4 and Lake installed, run these commands from the `formalization` directory.

```sh
lake update
lake exe cache get DeletedRow.lean
lake build
```

Lean 4.36.0 checked the file in the [official Lean Playground](https://live.lean-lang.org/) with zero errors and warnings. Both KL theorems report the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
