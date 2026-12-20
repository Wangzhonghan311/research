module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Bandit optimal transport under aggregate and located feedback

Finite-horizon lower bounds following "Information Lower Bounds and the
Hölder Comparison" of DOI 10.5281/zenodo.25440950. A projected action
model is applied to all probability couplings with fixed marginals.
The Gaussian transcript identities and the pointwise envelope and
alignment properties of the bump family are hypotheses. The final
theorem compares expected cumulative cost with an optimal coupling.
The construction of the cube tents and upper bounds are outside this file.
-/

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory InformationTheory ProbabilityTheory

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

/-- The bounded-test version of Pinsker in the deleted-to-restored direction.
We tilt the restored measure and apply Hoeffding to its centered test. -/
theorem boundedTestKL (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (hm : Measurable X) (hb : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hfin : klDiv μ ν ≠ ∞) :
    2 * ((∫ ω, X ω ∂ν) - ∫ ω, X ω ∂μ) ^ 2 ≤ (klDiv μ ν).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  let t := 4 * ((∫ ω, X ω ∂μ) - ∫ ω, X ω ∂ν)
  let f := fun ω => t * (X ω - ∫ x, X x ∂ν)
  have hX : Integrable X μ :=
    Integrable.of_mem_Icc 0 1 hm.aemeasurable (Filter.Eventually.of_forall hb)
  have hf : Integrable f μ := (hX.sub (integrable_const _)).const_mul t
  have hg := hasSubgaussianMGF_of_mem_Icc (μ := ν) hm.aemeasurable
    (Filter.Eventually.of_forall hb)
  have he : Integrable (fun x => Real.exp (f x)) ν := hg.integrable_exp_mul t
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted he
  have hlog : Real.log (∫ x, Real.exp (f x) ∂ν) ≤ t ^ 2 / 8 := by
    apply (Real.log_le_iff_le_exp (integral_exp_pos he)).mpr
    have h := hg.mgf_le t
    norm_num [mgf] at h
    convert h using 2
    ring
  have hpos := ENNReal.toReal_nonneg (a := klDiv μ (ν.tilted f))
  rw [toReal_klDiv_of_measure_eq (hac.trans (absolutelyContinuous_tilted he)) (by simp),
    integral_llr_tilted_right hac hf he hint] at hpos
  have hmean : (∫ x, f x ∂μ) = t * ((∫ x, X x ∂μ) - ∫ x, X x ∂ν) := by
    unfold f
    rw [integral_const_mul, integral_sub hX (integrable_const _)]
    simp
  rw [hmean] at hpos
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  unfold t at hpos hlog
  linarith only [hpos, hlog]

/-- A common deleted law, q restored laws and a row of [0,1] tests.
All expectations on the left use the corresponding restored law. -/
theorem restoredRow_le {q : ℕ} (hq : 0 < q)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Fin q → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)]
    (X : Fin q → Ω → ℝ) (hm : ∀ j, Measurable (X j))
    (hx : ∀ j ω, 0 ≤ X j ω) (hr : ∀ ω, ∑ j, X j ω ≤ 1)
    (hf : ∀ j, klDiv μ (ν j) ≠ ∞)
    (e : ℝ) (he : 0 ≤ e)
    (hk : (∑ j, (klDiv μ (ν j)).toReal) / q ≤ 2 * e ^ 2) :
    (∑ j, ∫ ω, X j ω ∂ν j) ≤ 1 + q * e := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hb (j : Fin q) (ω : Ω) : X j ω ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx j ω, (Finset.single_le_sum (f := fun k => X k ω)
      (fun k _ => hx k ω) (Finset.mem_univ j)).trans (hr ω)⟩
  have hi (j : Fin q) : Integrable (X j) μ :=
    Integrable.of_mem_Icc 0 1 (hm j).aemeasurable (Filter.Eventually.of_forall (hb j))
  have hzero : (∑ j, ∫ ω, X j ω ∂μ) ≤ 1 := by
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    simpa using integral_mono (integrable_finsetSum Finset.univ (fun j _ => hi j))
      (integrable_const (1 : ℝ)) (show (fun ω => ∑ j, X j ω) ≤ fun _ => 1 from hr)
  let d := fun j => (∫ ω, X j ω ∂ν j) - ∫ ω, X j ω ∂μ
  have hsum : 2 * (∑ j, d j ^ 2) ≤ 2 * e ^ 2 * q := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      boundedTestKL μ (ν j) (X j) (hm j) (hb j) (hf j))).trans ((div_le_iff₀ hq').mp hk)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : (∑ j, d j) ^ 2 ≤ ((q : ℝ) * e) ^ 2 := by
    linarith only [hcs, mul_le_mul_of_nonneg_left hsum hq'.le]
  have hle := le_of_sq_le_sq hs (mul_nonneg hq'.le he)
  unfold d at hle
  rw [Finset.sum_sub_distrib] at hle
  linarith only [hzero, hle]

/-- The unrestricted hidden labels, allowing target collisions. -/
abbrev Labels (q : ℕ) := Fin q → Fin q

/-- Number of occupied columns, written as a sum of occupancy indicators. -/
def occupied {q : ℕ} (J : Labels q) : ℝ :=
  ∑ j, (1 - ∏ i, if J i = j then (0 : ℝ) else 1)

/-- Uniform prior over all q^q labelings, without an injectivity restriction. -/
theorem occupancy_sum {q : ℕ} (hq : 0 < q) :
    (∑ J : Labels q, occupied J) =
      (q : ℝ) ^ q * q * (1 - (1 - 1 / (q : ℝ)) ^ q) := by
  have hq' : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hmiss (j : Fin q) :
      (∑ J : Labels q, ∏ i, if J i = j then (0 : ℝ) else 1) = ((q : ℝ) - 1) ^ q := by
    have hcol : (∑ k : Fin q, if k = j then (0 : ℝ) else 1) = (q : ℝ) - 1 := by
      calc
        _ = ∑ k : Fin q, (1 - if k = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          by_cases hk : k = j <;> simp [hk]
        _ = _ := by simp [Finset.sum_sub_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin q) (k : Fin q) => if k = j then (0 : ℝ) else 1)]
    simp [hcol]
  unfold occupied
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib, hmiss]
  simp [Labels, nsmul_eq_mul]
  rw [show 1 - (q : ℝ)⁻¹ = (q - 1 : ℝ) / q by field_simp, div_pow]
  field_simp

/-- Resampling one coordinate preserves the uniform sum. -/
theorem resample_sum {q : ℕ} (i : Fin q) (F : Labels q → ℝ) :
    (∑ J : Labels q, ∑ j, F (Function.update J i j)) = q * ∑ J, F J := by
  let swap : Labels q × Fin q → Labels q × Fin q :=
    fun x => (Function.update x.1 i x.2, x.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨J, j⟩
    simp [swap, Function.update_idem]
  have h := Fintype.sum_equiv (inv.toPerm swap)
    (fun x => F (Function.update x.1 i x.2)) (fun x => F x.1) (fun _ => rfl)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  exact h

/-- Averaging the row estimates over the remaining labels and then over rows. -/
theorem learner_sum_le {q : ℕ} (hq : 0 < q) (R : Fin q → Labels q → ℝ) (e : ℝ)
    (hr : ∀ i J, (∑ j, R i (Function.update J i j)) ≤ 1 + q * e) :
    (∑ J, ∑ i, R i J) ≤ (q : ℝ) ^ q * (1 + q * e) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hrow (i : Fin q) : (q : ℝ) * (∑ J, R i J) ≤ (q : ℝ) ^ q * (1 + q * e) := by
    rw [← resample_sum i]
    simpa [Labels, nsmul_eq_mul, mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun J _ => hr i J)
  rw [Finset.sum_comm]
  apply (mul_le_mul_iff_right₀ hq').mp
  rw [Finset.mul_sum]
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)

/-- A single deterministic labeling realizes at least the prior-average bound. -/
theorem deterministic_gap {q : ℕ} (hq : 0 < q) (R : Fin q → Labels q → ℝ) (κ e : ℝ)
    (hr : ∀ i J, (∑ j, R i (Function.update J i j)) ≤ 1 + q * e) :
    ∃ J, κ * occupied J / q - (∑ i, R i J) / q ≥
      κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - e := by
  let b := κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - e
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs : (∑ _J : Labels q, (q : ℝ) * b) ≤ ∑ J, (κ * occupied J - ∑ i, R i J) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum _ _ κ, occupancy_sum hq]
    have hc : (∑ _J : Labels q, (q : ℝ) * b) = (q : ℝ) ^ q * (q * b) := by
      simp [Labels, nsmul_eq_mul]
    rw [hc]
    have hb : (q : ℝ) * b = κ * q * (1 - (1 - 1 / (q : ℝ)) ^ q) - (1 + q * e) := by
      unfold b
      field_simp
      ring
    rw [hb]
    linarith only [learner_sum_le hq R e hr]
  have : Nonempty (Labels q) := ⟨id⟩
  obtain ⟨J, _, hJ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hs
  refine ⟨J, ?_⟩
  rw [← sub_div]
  exact (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hJ)

/-- The familiar occupancy constant, with exact finite occupancy kept separately. -/
theorem occupancy_fraction {q : ℕ} (hq : 0 < q) :
    1 - Real.exp (-1) ≤ 1 - (1 - 1 / (q : ℝ)) ^ q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hq').mpr (by simpa))
  have hh : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / (q : ℝ))) := by
    linarith only [Real.add_one_le_exp (-(1 / (q : ℝ)))]
  apply sub_le_sub_left
  calc
    _ ≤ Real.exp (-(1 / (q : ℝ))) ^ q := pow_le_pow_left₀ h0 hh q
    _ = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; congr 1; field_simp

/-- The row's integrated bump mass at a given transcript, time and target. -/
abbrev Probe (Ω : Type*) (q T : ℕ) := Fin q → Ω → Fin T → Fin q → ℝ

/-- Feasibility and measurability of the projected probe. -/
def Feasible {q T : ℕ} (u : Probe Ω q T) : Prop :=
  (∀ i t j, Measurable fun ω => u i ω t j) ∧
  (∀ i ω t j, 0 ≤ u i ω t j) ∧
  (∀ i ω t, (∑ j, u i ω t j) ≤ (1 : ℝ) / q)

/-- The normalized time-average of a committed plan's hidden-edge mass. -/
def test {q T : ℕ} (u : Probe Ω q T) (i j : Fin q) (ω : Ω) : ℝ :=
  ((q : ℝ) / T) * ∑ t, u i ω t j

/-- Expected normalized reduction on row i when the hidden labels are J. -/
def gain {q T : ℕ} (ν : Labels q → Measure Ω) (u : Probe Ω q T)
    (i : Fin q) (J : Labels q) : ℝ :=
  ∫ ω, test u i (J i) ω ∂ν J

/-- Comparator reduction minus the learner's expected reduction, in cost units.
For the tents this is exact. For smooth products it is a lower bound. -/
def regretBound {q T : ℕ} (ν : Labels q → Measure Ω) (u : Probe Ω q T)
    (A κ : ℝ) (J : Labels q) : ℝ :=
  A * T * (κ * occupied J / q - (∑ i, gain ν u i J) / q)

/-- The input from the adaptive Gaussian experiment. A single probability law
works for every restoration of the specified row at the other fixed labels.
The finite-divergence clause rules out toReal of infinity. -/
def GaussianIdentity {q T : ℕ} (ν : Labels q → Measure Ω) (charge : Probe Ω q T)
    (A σ : ℝ) : Prop :=
  ∀ (i : Fin q) (J : Labels q), ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
    ∀ j : Fin q, klDiv μ (ν (Function.update J i j)) ≠ ∞ ∧
      (klDiv μ (ν (Function.update J i j))).toReal =
        (A ^ 2 / (2 * σ ^ 2)) * (∫ ω, (∑ t, charge i ω t j) ∂μ)

/-- Information loss term for feedback exponent η. -/
def penalty (q T η : ℕ) (A σ : ℝ) : ℝ :=
  A / (2 * σ) * Real.sqrt ((T : ℝ) / (q : ℝ) ^ η)

private theorem test_ok {q T : ℕ} (hq : 0 < q) (hT : 0 < T) (u : Probe Ω q T)
    (hu : Feasible u) (i : Fin q) :
    (∀ j, Measurable (test u i j)) ∧ (∀ j ω, 0 ≤ test u i j ω) ∧
      ∀ ω, (∑ j, test u i j ω) ≤ 1 := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨fun j => measurable_const.mul (Finset.measurable_fun_sum _ (fun t _ => hu.1 i t j)),
    fun j ω => mul_nonneg (by positivity) (Finset.sum_nonneg (fun t _ => hu.2.1 i ω t j)), ?_⟩
  intro ω
  unfold test
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc
    _ ≤ ((q : ℝ) / T) * ∑ _t : Fin T, (1 : ℝ) / q :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => hu.2.2 i ω t)) (by positivity)
    _ = 1 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp

private theorem charge_integrable {q T : ℕ} (v : Probe Ω q T) (hv : Feasible v)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (i j : Fin q) :
    Integrable (fun ω => ∑ t, v i ω t j) μ := by
  refine integrable_finsetSum Finset.univ (fun t _ => ?_)
  refine Integrable.of_mem_Icc 0 ((1 : ℝ) / q) (hv.1 i t j).aemeasurable ?_
  exact Filter.Eventually.of_forall fun ω => ⟨hv.2.1 i ω t j,
    (Finset.single_le_sum (f := v i ω t) (fun k _ => hv.2.1 i ω t k)
      (Finset.mem_univ j)).trans (hv.2.2 i ω t)⟩

private theorem square_feasible {q T : ℕ} (hq : 0 < q) (u : Probe Ω q T)
    (hu : Feasible u) : Feasible (fun i ω t j => u i ω t j ^ 2) := by
  refine ⟨fun i t j => (hu.1 i t j).pow_const 2, fun i ω t j => sq_nonneg _, ?_⟩
  intro i ω t
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (rowSquareSum_le _ _ (hu.2.1 i ω t) (hu.2.2 i ω t)).trans
    (by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      h1 |>.trans (by simp)))

private theorem penalty_sq {q T : ℕ} (η : ℕ) (A σ : ℝ) :
    A ^ 2 * (T : ℝ) / (2 * σ ^ 2 * (q : ℝ) ^ η) = 2 * penalty q T η A σ ^ 2 := by
  rw [penalty, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem assemble {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u : Probe Ω q T) (hu : Feasible u)
    (A κ e : ℝ) (hA : 0 ≤ A) (he : 0 ≤ e)
    (hmean : ∀ i J, ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
      (∀ j, klDiv μ (ν (Function.update J i j)) ≠ ∞) ∧
      (∑ j, (klDiv μ (ν (Function.update J i j))).toReal) / q ≤ 2 * e ^ 2) :
    ∃ J, A * T * (κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - e) ≤
      regretBound ν u A κ J := by
  have hr (i : Fin q) (J : Labels q) :
      (∑ j, gain ν u i (Function.update J i j)) ≤ 1 + q * e := by
    obtain ⟨μ, hμ, hf, hk⟩ := hmean i J
    obtain ⟨hm, hx, hs⟩ := test_ok hq hT u hu i
    simp only [gain, Function.update_self]
    exact restoredRow_le hq μ (fun j => ν (Function.update J i j)) (test u i)
      hm hx hs hf e he hk
  obtain ⟨J, hJ⟩ := deterministic_gap hq (gain ν u) κ e hr
  exact ⟨J, mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ A * (T : ℝ))⟩

/-- Aggregate observations. The conditional Gaussian identity charges the square
of the integrated bump mass. The bound uses the exact occupancy constant. -/
theorem aggregate_lower {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u : Probe Ω q T) (hu : Feasible u)
    (A σ κ : ℝ) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hG : GaussianIdentity ν (fun i ω t j => u i ω t j ^ 2) A σ) :
    ∃ J, A * T * (κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - penalty q T 3 A σ) ≤
      regretBound ν u A κ J := by
  apply assemble hq hT ν u hu A κ _ hA (by unfold penalty; positivity)
  intro i J
  obtain ⟨μ, hμ, h⟩ := hG i J
  refine ⟨μ, hμ, fun j => (h j).1, ?_⟩
  rw [← penalty_sq]
  exact aggregateMeanKL_le μ hq A σ hσ (u i) _ (hu.2.1 i) (hu.2.2 i)
    (charge_integrable _ (square_feasible hq u hu) μ i) (fun j => (h j).2)

/-- Located observations. The charge v represents the integrated squared bump.
The test uses u, the integrated bump, under the committed action. -/
theorem located_lower {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u v : Probe Ω q T) (hu : Feasible u) (hv : Feasible v)
    (A σ κ : ℝ) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hP : GaussianIdentity ν v A σ) :
    ∃ J, A * T * (κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - penalty q T 2 A σ) ≤
      regretBound ν u A κ J := by
  apply assemble hq hT ν u hu A κ _ hA (by unfold penalty; positivity)
  intro i J
  obtain ⟨μ, hμ, h⟩ := hP i J
  refine ⟨μ, hμ, fun j => (h j).1, ?_⟩
  rw [← penalty_sq]
  exact locatedMeanKL_le μ hq A σ hσ (v i) _ (hv.2.2 i)
    (charge_integrable _ hv μ i) (fun j => (h j).2)

/-- Uniform lower estimate for the expected comparator reduction per unit amplitude. -/
def occConst (κ : ℝ) : ℝ := κ * (1 - Real.exp (-1))

/-- Grid multiplier in the Hölder lower bound. -/
def gridConst (d : ℕ) (κ : ℝ) : ℝ :=
  max 1 ((4 / occConst κ) ^ ((d : ℝ)⁻¹))

/-- The rounded side count, for the indicated information exponent. -/
def grid (T d η : ℕ) (α κ : ℝ) : ℕ :=
  ⌈gridConst d κ * (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹)⌉₊

/-- Amplitude at side count m. -/
def amplitude (m : ℕ) (γ α : ℝ) : ℝ := γ / (m : ℝ) ^ α

/-- Exponent of the time horizon in the lower bound. -/
def exponent (d η : ℕ) (α : ℝ) : ℝ := 1 - α / ((η : ℝ) * d + 2 * α)

/-- Lower bound at the rounded grid, including its leading constant. -/
def powerBound (T d η : ℕ) (γ α κ : ℝ) : ℝ :=
  γ * occConst κ / (2 * (gridConst d κ + 1) ^ α) * (T : ℝ) ^ exponent d η α

private theorem occConst_pos {κ : ℝ} (hκ : 0 < κ) : 0 < occConst κ :=
  mul_pos hκ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))

private theorem grid_bounds {T d η m : ℕ} {α κ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hη : 0 < η) (hα : 0 ≤ α)
    (hm : m = grid T d η α κ) :
    0 < m ∧ gridConst d κ ≤ m ∧
      (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹) ≤ m ∧
      (m : ℝ) ≤ (gridConst d κ + 1) * (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹) := by
  let x := (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹)
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx : 1 ≤ x := Real.one_le_rpow h1 (by positivity)
  have hc : 1 ≤ gridConst d κ := le_max_left _ _
  have hc' : 0 < gridConst d κ := lt_of_lt_of_le zero_lt_one hc
  have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hmx : m = ⌈gridConst d κ * x⌉₊ := hm
  have hlow : gridConst d κ * x ≤ (m : ℝ) := by rw [hmx]; exact Nat.le_ceil _
  have hupp : (m : ℝ) < gridConst d κ * x + 1 := by
    rw [hmx]
    exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.cast_pos (α := ℝ) |>.mp ((mul_pos hc' hx').trans_le hlow), ?_, ?_, ?_⟩
  · exact (le_mul_of_one_le_right hc'.le hx).trans hlow
  · exact (le_mul_of_one_le_left hx'.le hc).trans hlow
  · rw [add_mul, one_mul]
    exact hupp.le.trans (add_le_add_right hx _)

private theorem cell_loss {m d : ℕ} {κ : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (hl : gridConst d κ ≤ (m : ℝ)) :
    1 / ((m ^ d : ℕ) : ℝ) ≤ occConst κ / 4 := by
  have hc := occConst_pos hκ
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : (4 / occConst κ) ^ ((d : ℝ)⁻¹) ≤ m := (le_max_right _ _).trans hl
  have hp := pow_le_pow_left₀ (by positivity) hx d
  rw [← Real.rpow_natCast _ d, Real.rpow_inv_rpow (by positivity) hd'.ne'] at hp
  rw [Nat.cast_pow]
  have hm : (0 : ℝ) < (m : ℝ) ^ d := (by positivity : 0 < 4 / occConst κ).trans_le hp
  rw [div_le_div_iff₀ hm (by norm_num), one_mul, mul_comm]
  exact (div_le_iff₀ hc).mp hp

private theorem information_loss {T d η m : ℕ} {γ α κ σ : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hm : 0 < m) (hσ : 0 < σ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hs : γ ≤ σ * occConst κ / 2)
    (hl : (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹) ≤ m) :
    penalty (m ^ d) T η (amplitude m γ α) σ ≤ occConst κ / 4 := by
  have hD : 0 < (η : ℝ) * d + 2 * α := by positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp := Real.rpow_le_rpow (by positivity) hl hD.le
  rw [Real.rpow_inv_rpow (by positivity) hD.ne', Real.rpow_add hm',
    mul_comm (η : ℝ) (d : ℝ), Real.rpow_mul_natCast hm'.le, Real.rpow_natCast,
    mul_comm (2 : ℝ) α, Real.rpow_mul hm'.le, Real.rpow_two] at hp
  have hroot : Real.sqrt ((T : ℝ) / ((m : ℝ) ^ d) ^ η) ≤ (m : ℝ) ^ α := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm]
    exact hp
  unfold penalty amplitude
  rw [Nat.cast_pow]
  calc
    _ ≤ γ / (m : ℝ) ^ α / (2 * σ) * (m : ℝ) ^ α :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = γ / (2 * σ) := by field_simp
    _ ≤ occConst κ / 4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hs]

private theorem amplitude_gain {T d η m : ℕ} {γ α κ : ℝ}
    (hT : 0 < T) (hm : 0 < m) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hu : (m : ℝ) ≤ (gridConst d κ + 1) * (T : ℝ) ^ (((η : ℝ) * d + 2 * α)⁻¹)) :
    powerBound T d η γ α κ ≤ amplitude m γ α * T * (occConst κ / 2) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hC : 0 < gridConst d κ := zero_lt_one.trans_le (le_max_left _ _)
  have hc := occConst_pos hκ
  have h := div_le_div_of_nonneg_left hγ (by positivity) (Real.rpow_le_rpow (by positivity) hu hα)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hT'.le) (half_pos hc).le
  refine le_trans (le_of_eq ?_) h'
  unfold powerBound exponent
  rw [Real.rpow_sub hT', Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hT'.le, inv_mul_eq_div]
  ring

private theorem calibrated {T d η m : ℕ} {γ α κ σ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hη : 0 < η)
    (hσ : 0 < σ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hκ : 0 < κ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d η α κ) :
    powerBound T d η γ α κ ≤ amplitude m γ α * T *
      (κ * (1 - (1 - 1 / ((m ^ d : ℕ) : ℝ)) ^ (m ^ d)) - 1 / ((m ^ d : ℕ) : ℝ) -
        penalty (m ^ d) T η (amplitude m γ α) σ) := by
  obtain ⟨hm', hc, hl, hu⟩ := grid_bounds hT hd hη hα hm
  have hocc : occConst κ ≤ κ * (1 - (1 - 1 / ((m ^ d : ℕ) : ℝ)) ^ (m ^ d)) :=
    mul_le_mul_of_nonneg_left (occupancy_fraction (pow_pos hm' d)) hκ.le
  apply (amplitude_gain hT hm' hα hγ hκ hu).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold amplitude; positivity)
  linarith only [hocc, cell_loss hd hκ hc, information_loss hd hη hm' hσ hα hγ hs hl]

/-- The aggregate finite-horizon power lower bound at the rounded grid.
The parameter choice allows α = 0, giving a linear lower bound. -/
theorem aggregate_power {T d m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 ≤ α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d 3 α κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u : Probe Ω (m ^ d) T) (hu : Feasible u)
    (hG : GaussianIdentity ν (fun i ω t j => u i ω t j ^ 2) (amplitude m γ α) σ) :
    ∃ J, powerBound T d 3 γ α κ ≤ regretBound ν u (amplitude m γ α) κ J := by
  have hm' := (grid_bounds hT hd (by decide : 0 < 3) hα hm).1
  obtain ⟨J, hJ⟩ := aggregate_lower (pow_pos hm' d) hT ν u hu (amplitude m γ α) σ κ
    (by unfold amplitude; positivity) hσ hG
  exact ⟨J, (calibrated hT hd (by decide : 0 < 3) hσ hα hγ.le hκ hs hm).trans hJ⟩

/-- The located finite-horizon power lower bound at the rounded grid. -/
theorem located_power {T d m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 ≤ α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d 2 α κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u v : Probe Ω (m ^ d) T) (hu : Feasible u) (hv : Feasible v)
    (hP : GaussianIdentity ν v (amplitude m γ α) σ) :
    ∃ J, powerBound T d 2 γ α κ ≤ regretBound ν u (amplitude m γ α) κ J := by
  have hm' := (grid_bounds hT hd (by decide : 0 < 2) hα hm).1
  obtain ⟨J, hJ⟩ := located_lower (pow_pos hm' d) hT ν u v hu hv (amplitude m γ α) σ κ
    (by unfold amplitude; positivity) hσ hP
  exact ⟨J, (calibrated hT hd (by decide : 0 < 2) hσ hα hγ.le hκ hs hm).trans hJ⟩

/-- At positive regularity the aggregate lower exponent exceeds the located
lower exponent by this amount. No upper bound is part of this comparison. -/
theorem exponent_gap {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α) :
    exponent d 3 α - exponent d 2 α =
      α * d / ((2 * d + 2 * α) * (3 * d + 2 * α)) ∧
    exponent d 2 α < exponent d 3 α := by
  have h : exponent d 3 α - exponent d 2 α =
      α * d / ((2 * d + 2 * α) * (3 * d + 2 * α)) := by
    norm_num [exponent]
    field_simp
    ring
  exact ⟨h, sub_pos.mp (h.symm ▸ (by positivity :
    0 < α * d / ((2 * d + 2 * α) * (3 * d + 2 * α))))⟩

variable {P : Type*}

/-- Hidden-label reward from the integrated bump matrix of a single action. -/
def reward {q : ℕ} (W : P → Fin q → Fin q → ℝ) (J : Labels q) (p : P) : ℝ :=
  ∑ i, W p i (J i)

/-- Every permutation has a feasible witness with matching local coordinates.
The target-column budget is the integrated upper envelope of the tents. -/
def TentGeometry {q : ℕ} (W : P → Fin q → Fin q → ℝ) (κ : ℝ) : Prop :=
  (∀ p i j, 0 ≤ W p i j) ∧
  (∀ p j, (∑ i, W p i j) ≤ κ / q) ∧
  ∀ π : Equiv.Perm (Fin q), ∃ p, ∀ i, κ / q ≤ W p i (π i)

/-- The projected decisions in the full transcript. -/
def project {q T : ℕ} (W : P → Fin q → Fin q → ℝ) (policy : Ω → Fin T → P) :
    Probe Ω q T := fun i ω t j => W (policy ω t) i j

/-- Expected cumulative population cost in excess of a fixed feasible action.
The common cost offset cancels round by round. -/
def regret {q T : ℕ} (W : P → Fin q → Fin q → ℝ) (policy : Ω → Fin T → P)
    (ν : Labels q → Measure Ω) (A : ℝ) (J : Labels q) (p : P) : ℝ :=
  ∫ ω, ∑ t, ((1 / 2 - A * reward W J (policy ω t)) -
    (1 / 2 - A * reward W J p)) ∂ν J

/-- One row for every occupied column, extended to a permutation. -/
theorem covering_permutation {q : ℕ} (J : Labels q) :
    ∃ π : Equiv.Perm (Fin q), ∀ j ∈ Set.range J, J (π.symm j) = j := by
  have hin : Function.Injective (Set.rangeSplitting J) := by
    intro a b hab
    apply Subtype.ext
    rw [← Set.apply_rangeSplitting J a, ← Set.apply_rangeSplitting J b, hab]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (Set.rangeSplitting J) (fun j : Set.range J => j.val) hin Subtype.val_injective
  refine ⟨π, fun j hj => ?_⟩
  have hx : π.symm j = Set.rangeSplitting J ⟨j, hj⟩ := π.symm_apply_eq.mpr (hπ ⟨j, hj⟩).symm
  rw [hx, Set.apply_rangeSplitting J ⟨j, hj⟩]

/-- A feasible comparator attaining the occupied-column value, with an upper
bound against every action, including fractional actions. -/
theorem exact_comparator {q : ℕ} (W : P → Fin q → Fin q → ℝ) (κ : ℝ)
    (hw : TentGeometry W κ) (J : Labels q) :
    ∃ p, reward W J p = κ * occupied J / q ∧ ∀ p', reward W J p' ≤ reward W J p := by
  let occ := fun j => (1 - ∏ i, if J i = j then (0 : ℝ) else 1)
  have yes (j) (hj : j ∈ Set.range J) : occ j = 1 := by
    obtain ⟨i, hi⟩ := hj
    unfold occ
    rw [Finset.prod_eq_zero (f := fun k => if J k = j then (0 : ℝ) else 1)
      (Finset.mem_univ i) (by simp [hi]), sub_zero]
  have no (j) (hj : j ∉ Set.range J) : occ j = 0 := by
    unfold occ
    rw [Finset.prod_eq_one (fun i _ => ite_eq_right (fun h => hj ⟨i, h⟩)), sub_self]
  have heq : κ * occupied J / q = ∑ j, (κ / q * occ j) := by
    rw [← Finset.mul_sum]
    change κ * occupied J / q = κ / q * occupied J
    ring
  have upper (p : P) : reward W J p ≤ κ * occupied J / q := by
    rw [heq]
    calc
      _ = ∑ j, ∑ i, if J i = j then W p i j else 0 := by
        rw [Finset.sum_comm]
        simp [reward]
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        by_cases hj : j ∈ Set.range J
        · rw [yes j hj, mul_one]
          apply le_trans _ (hw.2.1 p j)
          refine Finset.sum_le_sum (fun i _ => ?_)
          split
          · exact le_rfl
          · exact hw.1 p i j
        · have hj' : ∀ i, J i ≠ j := fun i h => hj ⟨i, h⟩
          simp [hj', no j hj]
  obtain ⟨π, hπ⟩ := covering_permutation J
  obtain ⟨p, hp⟩ := hw.2.2 π
  have lower : κ * occupied J / q ≤ reward W J p := by
    rw [heq, reward, ← π.symm.sum_comp (fun i => W p i (J i))]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : j ∈ Set.range J
    · rw [yes j hj, mul_one, hπ j hj]
      simpa using hp (π.symm j)
    · rw [no j hj, mul_zero]
      exact hw.1 _ _ _
  exact ⟨p, le_antisymm (upper p) lower, fun p' => (upper p').trans lower⟩

private theorem regret_eq {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (W : P → Fin q → Fin q → ℝ) (policy : Ω → Fin T → P)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (hu : Feasible (project W policy)) (A κ : ℝ) (J : Labels q) (p : P)
    (hp : reward W J p = κ * occupied J / q) :
    regret W policy ν A J p = regretBound ν (project W policy) A κ J := by
  let u := project W policy
  let X := fun i ω => ∑ t, u i ω t (J i)
  have hi (i : Fin q) : Integrable (X i) (ν J) :=
    charge_integrable u hu (ν J) i (J i)
  have hg : (∑ i, gain ν u i J) =
      (q : ℝ) / T * ∑ i, ∫ ω, X i ω ∂ν J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold gain test
    rw [integral_const_mul]
  have he (ω : Ω) : (∑ t, ((1 / 2 - A * reward W J (policy ω t)) -
      (1 / 2 - A * reward W J p))) =
      (T : ℝ) * (A * (κ * occupied J / q)) - A * ∑ i, X i ω := by
    simp_rw [sub_sub_sub_cancel_left, hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold X
    rw [Finset.sum_comm, mul_left_comm A (T : ℝ)]
    rfl
  unfold regret regretBound
  simp_rw [he]
  rw [integral_sub (integrable_const _)
    ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul A),
    integral_const_mul A, integral_finsetSum Finset.univ (fun i _ => hi i),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  change _ = A * T * (κ * occupied J / q - (∑ i, gain ν u i J) / q)
  rw [hg]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  field_simp

/-- Conditional finite-horizon lower bound against an optimal action.
The two alternatives use the same action model with their respective
Gaussian information identities. No transcript construction is assumed
to follow from feasibility alone. -/
theorem tent_regret_power {T d η m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 < α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d η α κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (W : P → Fin (m ^ d) → Fin (m ^ d) → ℝ) (hw : TentGeometry W κ)
    (policy : Ω → Fin T → P) (hu : Feasible (project W policy))
    (hfeedback :
      (η = 3 ∧ GaussianIdentity ν (fun i ω t j => W (policy ω t) i j ^ 2)
        (amplitude m γ α) σ) ∨
      (η = 2 ∧ ∃ v : Probe Ω (m ^ d) T, Feasible v ∧
        GaussianIdentity ν v (amplitude m γ α) σ)) :
    ∃ J p, (∀ p', reward W J p' ≤ reward W J p) ∧
      powerBound T d η γ α κ ≤ regret W policy ν (amplitude m γ α) J p := by
  have hη : 0 < η := by rcases hfeedback with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hm' := (grid_bounds hT hd hη hα.le hm).1
  have h : ∃ J, powerBound T d η γ α κ ≤
      regretBound ν (project W policy) (amplitude m γ α) κ J := by
    rcases hfeedback with ⟨rfl, hG⟩ | ⟨rfl, v, hv, hP⟩
    · exact aggregate_power hT hd γ α κ σ hγ hα.le hκ hσ hs hm ν _ hu hG
    · exact located_power hT hd γ α κ σ hγ hα.le hκ hσ hs hm ν _ v hu hv hP
  obtain ⟨J, hJ⟩ := h
  obtain ⟨p, hp, hmax⟩ := exact_comparator W κ hw J
  exact ⟨J, p, hmax, (regret_eq (pow_pos hm' d) hT W policy ν hu _ κ J p hp).symm ▸ hJ⟩

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- All probability couplings with the two specified marginals. -/
abbrev Plan (a : Measure X) (b : Measure Y) :=
  {p : Measure (X × Y) // IsProbabilityMeasure p ∧ p.map Prod.fst = a ∧ p.map Prod.snd = b}

/-- Integral of each bump against a committed coupling. -/
def matrix {q : ℕ} {a : Measure X} {b : Measure Y}
    (w : Fin q → Fin q → X × Y → ℝ) (p : Plan a b) (i j : Fin q) : ℝ :=
  ∫ z, w i j z ∂p.val

/-- Source and target envelopes and the local alignment witnesses. -/
def Envelopes {q : ℕ} (a : Measure X) (b : Measure Y)
    (w : Fin q → Fin q → X × Y → ℝ) (r : Fin q → X → ℝ) (g : Fin q → Y → ℝ)
    (κ : ℝ) : Prop :=
  (∀ i j, Measurable (w i j) ∧ ∀ z, w i j z ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i, Measurable (r i) ∧ Integrable (r i) a ∧ (∫ x, r i x ∂a) = 1 / q) ∧
  (∀ j, Measurable (g j) ∧ Integrable (g j) b ∧ (∫ y, g j y ∂b) = κ / q) ∧
  (∀ i z, (∑ j, w i j z) ≤ r i z.1) ∧
  (∀ j z, (∑ i, w i j z) ≤ g j z.2) ∧
  ∀ π : Equiv.Perm (Fin q), ∃ p : Plan a b, ∀ i, ∀ᵐ z ∂p.val, g (π i) z.2 ≤ w i (π i) z

/-- Population bill on a plan, with the hidden targets fixed. -/
def bill {q : ℕ} {a : Measure X} {b : Measure Y}
    (w : Fin q → Fin q → X × Y → ℝ) (A : ℝ) (J : Labels q) (p : Plan a b) : ℝ :=
  ∫ z, (1 / 2 - A * ∑ i, w i (J i) z) ∂p.val

private theorem bounded_integrable {a : Measure X} {b : Measure Y} (p : Plan a b)
    {f : X × Y → ℝ} (hf : Measurable f ∧ ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f p.val := by
  have : IsProbabilityMeasure p.val := p.property.1
  exact Integrable.of_mem_Icc 0 1 hf.1.aemeasurable (Filter.Eventually.of_forall hf.2)

private theorem matrix_feasible {q T : ℕ} {a : Measure X} {b : Measure Y}
    (w : Fin q → Fin q → X × Y → ℝ) (r : Fin q → X → ℝ)
    (hw : ∀ i j, Measurable (w i j) ∧ ∀ z, w i j z ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ i, Measurable (r i) ∧ Integrable (r i) a ∧ (∫ x, r i x ∂a) = 1 / q)
    (hs : ∀ i z, (∑ j, w i j z) ≤ r i z.1)
    (policy : Ω → Fin T → Plan a b) (hp : ∀ t, Measurable fun ω => (policy ω t).val) :
    Feasible (project (matrix w) policy) := by
  refine ⟨fun i t j => ?_, fun i ω t j => ?_, fun i ω t => ?_⟩
  · let K : Kernel Ω (X × Y) := ⟨_, hp t⟩
    exact ((hw i j).1.stronglyMeasurable.integral_kernel (κ := K)).measurable
  · exact integral_nonneg (fun z => ((hw i j).2 z).1)
  · let p := policy ω t
    have hri : Integrable (r i) (p.val.map Prod.fst) := by
      rw [p.property.2.1]
      exact (hr i).2.1
    change (∑ j, ∫ z, w i j z ∂p.val) ≤ (1 : ℝ) / q
    rw [← integral_finsetSum _ (fun j _ => bounded_integrable p (hw i j))]
    calc
      _ ≤ ∫ z, r i z.1 ∂p.val :=
        integral_mono (integrable_finsetSum _ (fun j _ => bounded_integrable p (hw i j)))
          (hri.comp_measurable measurable_fst) (hs i)
      _ = _ := by
        rw [← integral_map_of_stronglyMeasurable measurable_fst (hr i).1.stronglyMeasurable,
          p.property.2.1, (hr i).2.2]

private theorem matrix_geometry {q : ℕ} {a : Measure X} {b : Measure Y}
    {w : Fin q → Fin q → X × Y → ℝ} {r : Fin q → X → ℝ} {g : Fin q → Y → ℝ} {κ : ℝ}
    (h : Envelopes a b w r g κ) : TentGeometry (matrix (a := a) (b := b) w) κ := by
  obtain ⟨hw, _, hg, _, hu, hπ⟩ := h
  have gi (p : Plan a b) (j) : Integrable (fun z => g j z.2) p.val := by
    have hgi : Integrable (g j) (p.val.map Prod.snd) := by
      rw [p.property.2.2]
      exact (hg j).2.1
    exact hgi.comp_measurable measurable_snd
  have ge (p : Plan a b) (j) : (∫ z, g j z.2 ∂p.val) = κ / q := by
    rw [← integral_map_of_stronglyMeasurable measurable_snd (hg j).1.stronglyMeasurable,
      p.property.2.2, (hg j).2.2]
  refine ⟨fun p i j => integral_nonneg (fun z => ((hw i j).2 z).1), ?_, ?_⟩
  · intro p j
    unfold matrix
    rw [← integral_finsetSum _ (fun i _ => bounded_integrable p (hw i j)), ← ge p j]
    exact integral_mono (integrable_finsetSum _ (fun i _ => bounded_integrable p (hw i j)))
      (gi p j) (hu j)
  · intro π
    obtain ⟨p, hp⟩ := hπ π
    refine ⟨p, fun i => ?_⟩
    rw [← ge p (π i)]
    exact integral_mono_ae (gi p _) (bounded_integrable p (hw i _)) (hp i)

private theorem bill_eq {q : ℕ} {a : Measure X} {b : Measure Y}
    {w : Fin q → Fin q → X × Y → ℝ}
    (hw : ∀ i j, Measurable (w i j) ∧ ∀ z, w i j z ∈ Set.Icc (0 : ℝ) 1)
    (A : ℝ) (J : Labels q) (p : Plan a b) :
    bill w A J p = 1 / 2 - A * reward (matrix w) J p := by
  have : IsProbabilityMeasure p.val := p.property.1
  have hi (i) := bounded_integrable p (hw i (J i))
  unfold bill reward matrix
  rw [integral_sub (integrable_const _)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul A),
    integral_const_mul A, integral_finsetSum _ (fun i _ => hi i)]
  simp

/-- Fixed-marginal version. The two feedback identities charge the square of
an integral and the integral of a square respectively. The conclusion compares
population bills with a single best coupling among all plans. -/
theorem coupling_regret_power {T d η m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 < α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d η α κ)
    (a : Measure X) (b : Measure Y)
    (w : Fin (m ^ d) → Fin (m ^ d) → X × Y → ℝ)
    (r : Fin (m ^ d) → X → ℝ) (g : Fin (m ^ d) → Y → ℝ)
    (henv : Envelopes a b w r g κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (policy : Ω → Fin T → Plan a b)
    (hp : ∀ t, Measurable fun ω => (policy ω t).val)
    (hfeedback :
      (η = 3 ∧ GaussianIdentity ν
        (fun i ω t j => (∫ z, w i j z ∂(policy ω t).val) ^ 2) (amplitude m γ α) σ) ∨
      (η = 2 ∧ GaussianIdentity ν
        (fun i ω t j => ∫ z, w i j z ^ 2 ∂(policy ω t).val) (amplitude m γ α) σ)) :
    ∃ (J : Labels (m ^ d)) (p : Plan a b),
      (∀ p' : Plan a b, bill w (amplitude m γ α) J p ≤ bill w (amplitude m γ α) J p') ∧
      powerBound T d η γ α κ ≤
        ∫ ω, ∑ t, (bill w (amplitude m γ α) J (policy ω t) -
          bill w (amplitude m γ α) J p) ∂ν J := by
  have geom := matrix_geometry henv
  obtain ⟨hw, hr, _, hrow, _, _⟩ := henv
  have hu := matrix_feasible w r hw hr hrow policy hp
  have hsquare (i j z) : w i j z ^ 2 ≤ w i j z := by
    rw [pow_two]
    exact mul_le_of_le_one_right ((hw i j).2 z).1 ((hw i j).2 z).2
  have hv : Feasible (project (matrix (fun i j z => w i j z ^ 2)) policy) := by
    apply matrix_feasible _ r _ hr _ policy hp
    · exact fun i j => ⟨(hw i j).1.pow_const 2, fun z =>
        ⟨sq_nonneg _, (hsquare i j z).trans ((hw i j).2 z).2⟩⟩
    · exact fun i z => (Finset.sum_le_sum (fun j _ => hsquare i j z)).trans (hrow i z)
  have h := tent_regret_power hT hd γ α κ σ hγ hα hκ hσ hs hm ν (matrix w) geom policy hu
    (hfeedback.imp id (fun h => ⟨h.1, _, hv, h.2⟩))
  obtain ⟨J, p, hbest, hl⟩ := h
  refine ⟨J, p, fun p' => ?_, ?_⟩
  · rw [bill_eq hw, bill_eq hw]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hbest p') (by unfold amplitude; positivity)) _
  · simp_rw [bill_eq hw]
    exact hl

end BanditOT
end
end
