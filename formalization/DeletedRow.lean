import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The deleted-row information bound in bandit optimal transport

This file formalizes the finite time/column bounds in “Information Lower
Bounds and the Hölder Comparison” of DOI 10.5281/zenodo.24869808.
The transcript space is arbitrary. The Gaussian transcript KL identity is a
hypothesis of the two KL-bound theorems.
-/

open scoped BigOperators
open MeasureTheory

namespace BanditOT

/-- A nonnegative row of mass at most `m` has squared mass at most `m²`. -/
theorem rowSquareSum_le {q : ℕ} (u : Fin q → ℝ) (m : ℝ)
    (hu : ∀ j, 0 ≤ u j) (hrow : (∑ j, u j) ≤ m) :
    (∑ j, u j ^ 2) ≤ m ^ 2 := by
  have hm : 0 ≤ m := (Finset.sum_nonneg (fun j _ => hu j)).trans hrow
  calc
    (∑ j, u j ^ 2) ≤ ∑ j, m * u j := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hentry : u j ≤ ∑ k, u k := Finset.single_le_sum (fun k _ => hu k) hj
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hentry.trans hrow) (hu j)
    _ = m * (∑ j, u j) := (Finset.mul_sum ..).symm
    _ ≤ m * m := mul_le_mul_of_nonneg_left hrow hm
    _ = m ^ 2 := (pow_two m).symm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A pathwise per-round budget also bounds the summed column expectations in
the common deleted-row probability measure. -/
theorem sumExpectedColumnCharges_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q T : ℕ} (charge : Ω → Fin T → Fin q → ℝ) (budget : ℝ)
    (hIntegrable : ∀ j, Integrable (fun ω => ∑ t, charge ω t j) μ)
    (hRow : ∀ ω t, (∑ j, charge ω t j) ≤ budget) :
    (∑ j, ∫ ω, (∑ t, charge ω t j) ∂μ) ≤ (T : ℝ) * budget := by
  have hSum := integral_finsetSum (μ := μ) (Finset.univ : Finset (Fin q))
    (f := fun j ω => ∑ t, charge ω t j) (fun j _ => hIntegrable j)
  have hInt : Integrable (fun ω => ∑ j, ∑ t, charge ω t j) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hIntegrable j)
  calc
    (∑ j, ∫ ω, (∑ t, charge ω t j) ∂μ) = ∫ ω, (∑ j, ∑ t, charge ω t j) ∂μ :=
      hSum.symm
    _ ≤ ∫ _ω : Ω, (T : ℝ) * budget ∂μ := by
      apply integral_mono hInt (integrable_const _)
      intro ω
      change (∑ j : Fin q, ∑ t : Fin T, charge ω t j) ≤ (T : ℝ) * budget
      rw [Finset.sum_comm]
      calc
        (∑ t, ∑ j, charge ω t j) ≤ ∑ _t : Fin T, budget :=
          Finset.sum_le_sum (fun t _ => hRow ω t)
        _ = (T : ℝ) * budget := by simp [nsmul_eq_mul]
    _ = (T : ℝ) * budget := by simp

/-- Average a column-wise information identity after applying the common-null law. -/
private theorem meanInformation_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q T : ℕ} (charge : Ω → Fin T → Fin q → ℝ) (budget c : ℝ) (K : Fin q → ℝ)
    (hc : 0 ≤ c)
    (hIntegrable : ∀ j, Integrable (fun ω => ∑ t, charge ω t j) μ)
    (hRow : ∀ ω t, (∑ j, charge ω t j) ≤ budget)
    (hIdentity : ∀ j, K j = c * (∫ ω, (∑ t, charge ω t j) ∂μ)) :
    (∑ j, K j) / (q : ℝ) ≤ c * ((T : ℝ) * budget) / (q : ℝ) := by
  have hTotal := sumExpectedColumnCharges_le μ charge budget hIntegrable hRow
  have hSum : (∑ j, K j) = c * ∑ j, ∫ ω, (∑ t, charge ω t j) ∂μ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hIdentity j)
  rw [hSum]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTotal hc)
    (Nat.cast_nonneg q)

/-- Mean KL under aggregate feedback. Here `u` is the row's integrated bump
or tent mass in each column, and `K j` is the deleted-to-restored transcript KL. -/
theorem aggregateMeanKL_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q T : ℕ} (hq : 0 < q) (A σ : ℝ) (hσ : 0 < σ)
    (u : Ω → Fin T → Fin q → ℝ) (K : Fin q → ℝ)
    (hu : ∀ ω t j, 0 ≤ u ω t j)
    (hRow : ∀ ω t, (∑ j, u ω t j) ≤ (1 : ℝ) / q)
    (hIntegrable : ∀ j, Integrable (fun ω => ∑ t, u ω t j ^ 2) μ)
    (hKL : ∀ j, K j = (A ^ 2 / (2 * σ ^ 2)) * (∫ ω, (∑ t, u ω t j ^ 2) ∂μ)) :
    (∑ j, K j) / (q : ℝ) ≤ A ^ 2 * (T : ℝ) / (2 * σ ^ 2 * (q : ℝ) ^ 3) := by
  have hq₀ : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  have hBudget := fun ω t => rowSquareSum_le (u ω t) ((1 : ℝ) / q) (hu ω t) (hRow ω t)
  calc
    (∑ j, K j) / (q : ℝ) ≤
        (A ^ 2 / (2 * σ ^ 2)) * ((T : ℝ) * ((1 : ℝ) / q) ^ 2) / (q : ℝ) :=
      meanInformation_le μ (fun ω t j => u ω t j ^ 2) _ _ K (by positivity)
        hIntegrable hBudget hKL
    _ = A ^ 2 * (T : ℝ) / (2 * σ ^ 2 * (q : ℝ) ^ 3) := by
      field_simp [hq₀, ne_of_gt hσ]

/-- Mean KL under located feedback. The charge is the per-column integral of
the squared tent. Its row sum is bounded by the row mass `1/q`. -/
theorem locatedMeanKL_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q T : ℕ} (hq : 0 < q) (A σ : ℝ) (hσ : 0 < σ)
    (v : Ω → Fin T → Fin q → ℝ) (K : Fin q → ℝ)
    (hRow : ∀ ω t, (∑ j, v ω t j) ≤ (1 : ℝ) / q)
    (hIntegrable : ∀ j, Integrable (fun ω => ∑ t, v ω t j) μ)
    (hKL : ∀ j, K j = (A ^ 2 / (2 * σ ^ 2)) * (∫ ω, (∑ t, v ω t j) ∂μ)) :
    (∑ j, K j) / (q : ℝ) ≤ A ^ 2 * (T : ℝ) / (2 * σ ^ 2 * (q : ℝ) ^ 2) := by
  have hq₀ : (q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
  calc
    (∑ j, K j) / (q : ℝ) ≤
        (A ^ 2 / (2 * σ ^ 2)) * ((T : ℝ) * ((1 : ℝ) / q)) / (q : ℝ) :=
      meanInformation_le μ v _ _ K (by positivity) hIntegrable hRow hKL
    _ = A ^ 2 * (T : ℝ) / (2 * σ ^ 2 * (q : ℝ) ^ 2) := by
      field_simp [hq₀, ne_of_gt hσ]

end BanditOT

#print axioms BanditOT.aggregateMeanKL_le
#print axioms BanditOT.locatedMeanKL_le
#eval Lean.versionString
