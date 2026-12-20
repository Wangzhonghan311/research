module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Complete histogram likelihood on the pure-parity family

All blocks are released. The index type `Fin k` includes untouched blocks.
The number called k in Proposition 3.1 is `T.card` in this file.
`Pure T f` requires a balanced sign on every touched alphabet and one
on all other alphabets. The binary specialization proves this condition.
The equalities extend polynomially to real parameters. Probability and
information claims use the parameter bounds stated in each theorem.
-/

noncomputable section
open Finset
namespace BlockHistograms
open scoped Classical

/-- Uniform mean over a finite type. -/
def avg {X : Type} [Fintype X] (g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, g x

/-- One local table keeps every symbol with its multiplicity. -/
def table {b : ℕ} {A : Type} (x : Fin b → A) : Multiset A :=
  univ.val.map x

/-- Full unlinked release. Each block can have a different alphabet. -/
def release {b k : ℕ} {A : Fin k → Type} (x : (h : Fin k) → Fin b → A h) :
    (h : Fin k) → Multiset (A h) := fun h => table (x h)

/-- Ordered density relative to the uniform product distribution. -/
def ordered {b k : ℕ} {A : Fin k → Type} (f : (h : Fin k) → A h → ℝ) (t : ℝ)
    (x : (h : Fin k) → Fin b → A h) : ℝ :=
  ∏ i, (1 + t * ∏ h, f h (x h i))

/-- The exact mass of an observed tuple of tables, summed over its entire fiber. -/
def mass (b : ℕ) {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ) (t : ℝ) (y : (h : Fin k) → Multiset (A h)) : ℝ :=
  avg fun x : (h : Fin k) → Fin b → A h => if release x = y then ordered f t x else 0

/-- All feasible observations, without duplicate tables. -/
def outcomes (b : ℕ) {k : ℕ} (A : Fin k → Type) [∀ h, Fintype (A h)] :
    Finset ((h : Fin k) → Multiset (A h)) :=
  univ.image (release (b := b))

/-- Normalized elementary symmetric function of the signs on the full multiset. -/
def localMean (b m : ℕ) {A : Type} (f : A → ℝ) (y : Multiset A) : ℝ :=
  (b.choose m : ℝ)⁻¹ * (((y.map f).powersetCard m).map Multiset.prod).sum

/-- Degree-m coefficient of the histogram likelihood. -/
def coeff (b m : ℕ) {k : ℕ} {A : Fin k → Type} (f : (h : Fin k) → A h → ℝ)
    (y : (h : Fin k) → Multiset (A h)) : ℝ :=
  (b.choose m : ℝ) * ∏ h, localMean b m (f h) (y h)

/-- Balanced signs on a finite alphabet, under its uniform null. -/
def Balanced {X : Type} [Fintype X] (g : X → ℝ) : Prop :=
  (∀ a, g a * g a = 1) ∧ ∑ a, g a = 0

section Experiments
variable {b k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ)

/-- Every feasible tuple has positive null mass and the stated likelihood ratio. -/
theorem likelihood (t : ℝ) {y : (h : Fin k) → Multiset (A h)} (hy : y ∈ outcomes b A) :
    0 < mass b f 0 y ∧
      mass b f t y / mass b f 0 y = ∑ m ∈ range (b + 1), t ^ m * coeff b m f y := by sorry

end Experiments

/-- The factor c^(2-k), written without truncated subtraction. -/
def scale (k : ℕ) (c : ℝ) : ℝ := c ^ 2 * (c⁻¹) ^ k

/-- Pearson divergence on the finite set of all full tables. -/
def chiSq (b : ℕ) {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ outcomes b A, mass b f 0 y * (mass b f t y / mass b f 0 y - 1) ^ 2

/-- Active pieces have a balanced sign. Every untouched piece has the constant factor one. -/
def Pure {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (T : Finset (Fin k)) (f : (h : Fin k) → A h → ℝ) : Prop :=
  (∀ h ∈ T, Balanced (f h)) ∧ (∀ h ∉ T, ∀ a, f h a = 1)

section Moments
variable {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)] [∀ h, Nonempty (A h)]
    (f : (h : Fin k) → A h → ℝ) {T : Finset (Fin k)}
    (hk : 0 < T.card) (hf : Pure T f)

include hk hf in
/-- Exact null inner products. The exponent counts only the touched blocks. -/
theorem orthogonality (b m n : ℕ) :
    ∑ y ∈ outcomes b A, mass b f 0 y * (coeff b m f y * coeff b n f y) =
      if m = n then scale T.card (b.choose m) else 0 := by sorry

include hk hf in
/-- Normalization on the whole finite release space. -/
theorem total_mass (b : ℕ) (t : ℝ) :
    ∑ y ∈ outcomes b A, mass b f t y = 1 := by sorry

include hk hf in
/-- Exact finite sum for Pearson divergence, including the top degree. -/
theorem chiSq_exact (b : ℕ) (t : ℝ) :
    chiSq b f t = ∑ m ∈ (range (b + 1)).erase 0, t ^ (2 * m) * scale T.card (b.choose m) := by sorry

end Moments

/-- Directed Kullback–Leibler divergence to the uniform-null release. -/
def kl (b : ℕ) {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ outcomes b A, mass b f t y * Real.log (mass b f t y / mass b f 0 y)

section Entropy
variable {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ) {T : Finset (Fin k)} (hf : Pure T f)

include hf in
/-- On the closed parameter interval the release masses are nonnegative. -/
theorem mass_nonneg (b : ℕ) {t : ℝ} (ht : |t| ≤ 1) (y : (h : Fin k) → Multiset (A h)) :
    0 ≤ mass b f t y := by sorry

end Entropy

section Information
variable {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)] [∀ h, Nonempty (A h)]
    (f : (h : Fin k) → A h → ℝ) {T : Finset (Fin k)}
    (hk : 0 < T.card) (hf : Pure T f)
include hk hf

/-- Finite-sample information bound with the manuscript's constant. -/
theorem kl_bound {b s : ℕ} (hb : 0 < b) (hs : T.card ≤ s) {t : ℝ} (ht : |t| ≤ 1/2) :
    kl b f t ≤ (4/3 + 4 * ((s - 2).factorial : ℝ)) * t ^ 2 * scale T.card b := by sorry

end Information

section BinaryCube

/-- Walsh character of the chosen fields in one binary block. -/
def parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)

variable {k : ℕ} {d : Fin k → ℕ} (S : (h : Fin k) → Finset (Fin (d h)))

/-- The set of touched blocks among all released tables. -/
def touched : Finset (Fin k) := univ.filter (fun h => (S h).Nonempty)

/-- The binary model satisfies the sign hypotheses even with untouched blocks. -/
theorem cube_pure : Pure (touched S) (fun h => parity (S h)) := by sorry

/-- Specialization to arbitrary binary block widths and query support. -/
theorem cube_kl_bound {b : ℕ} (hb : 0 < b) (hS : (touched S).Nonempty)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    kl b (fun h => parity (S h)) t ≤
      (4/3 + 4 * (((∑ h, (S h).card) - 2).factorial : ℝ)) * t ^ 2 *
        scale (touched S).card b := by sorry

end BinaryCube
end BlockHistograms
end
end
