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

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bounded-test version of Pinsker in the deleted-to-restored direction.
We tilt the restored measure and apply Hoeffding to its centered test. -/
theorem boundedTestKL (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (hm : Measurable X) (hb : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1)
    (hfin : klDiv μ ν ≠ ∞) :
    2 * ((∫ ω, X ω ∂ν) - ∫ ω, X ω ∂μ) ^ 2 ≤ (klDiv μ ν).toReal := by sorry

/-- The unrestricted hidden labels, allowing target collisions. -/
abbrev Labels (q : ℕ) := Fin q → Fin q

/-- Number of occupied columns, written as a sum of occupancy indicators. -/
def occupied {q : ℕ} (J : Labels q) : ℝ :=
  ∑ j, (1 - ∏ i, if J i = j then (0 : ℝ) else 1)

/-- Uniform prior over all q^q labelings, without an injectivity restriction. -/
theorem occupancy_sum {q : ℕ} (hq : 0 < q) :
    (∑ J : Labels q, occupied J) =
      (q : ℝ) ^ q * q * (1 - (1 - 1 / (q : ℝ)) ^ q) := by sorry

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

/-- Aggregate observations. The conditional Gaussian identity charges the square
of the integrated bump mass. The bound uses the exact occupancy constant. -/
theorem aggregate_lower {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u : Probe Ω q T) (hu : Feasible u)
    (A σ κ : ℝ) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hG : GaussianIdentity ν (fun i ω t j => u i ω t j ^ 2) A σ) :
    ∃ J, A * T * (κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - penalty q T 3 A σ) ≤
      regretBound ν u A κ J := by sorry

/-- Located observations. The charge v represents the integrated squared bump.
The test uses u, the integrated bump, under the committed action. -/
theorem located_lower {q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (ν : Labels q → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u v : Probe Ω q T) (hu : Feasible u) (hv : Feasible v)
    (A σ κ : ℝ) (hA : 0 ≤ A) (hσ : 0 < σ)
    (hP : GaussianIdentity ν v A σ) :
    ∃ J, A * T * (κ * (1 - (1 - 1 / (q : ℝ)) ^ q) - 1 / q - penalty q T 2 A σ) ≤
      regretBound ν u A κ J := by sorry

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

/-- The aggregate finite-horizon power lower bound at the rounded grid.
The parameter choice allows α = 0, giving a linear lower bound. -/
theorem aggregate_power {T d m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 ≤ α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d 3 α κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u : Probe Ω (m ^ d) T) (hu : Feasible u)
    (hG : GaussianIdentity ν (fun i ω t j => u i ω t j ^ 2) (amplitude m γ α) σ) :
    ∃ J, powerBound T d 3 γ α κ ≤ regretBound ν u (amplitude m γ α) κ J := by sorry

/-- The located finite-horizon power lower bound at the rounded grid. -/
theorem located_power {T d m : ℕ} (hT : 0 < T) (hd : 0 < d)
    (γ α κ σ : ℝ) (hγ : 0 < γ) (hα : 0 ≤ α) (hκ : 0 < κ) (hσ : 0 < σ)
    (hs : γ ≤ σ * occConst κ / 2) (hm : m = grid T d 2 α κ)
    (ν : Labels (m ^ d) → Measure Ω) [∀ J, IsProbabilityMeasure (ν J)]
    (u v : Probe Ω (m ^ d) T) (hu : Feasible u) (hv : Feasible v)
    (hP : GaussianIdentity ν v (amplitude m γ α) σ) :
    ∃ J, powerBound T d 2 γ α κ ≤ regretBound ν u (amplitude m γ α) κ J := by sorry

/-- At positive regularity the aggregate lower exponent exceeds the located
lower exponent by this amount. No upper bound is part of this comparison. -/
theorem exponent_gap {d : ℕ} {α : ℝ} (hd : 0 < d) (hα : 0 < α) :
    exponent d 3 α - exponent d 2 α =
      α * d / ((2 * d + 2 * α) * (3 * d + 2 * α)) ∧
    exponent d 2 α < exponent d 3 α := by sorry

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

/-- A feasible comparator attaining the occupied-column value, with an upper
bound against every action, including fractional actions. -/
theorem exact_comparator {q : ℕ} (W : P → Fin q → Fin q → ℝ) (κ : ℝ)
    (hw : TentGeometry W κ) (J : Labels q) :
    ∃ p, reward W J p = κ * occupied J / q ∧ ∀ p', reward W J p' ≤ reward W J p := by sorry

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
      powerBound T d η γ α κ ≤ regret W policy ν (amplitude m γ α) J p := by sorry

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
          bill w (amplitude m γ α) J p) ∂ν J := by sorry

end BanditOT
end
end
