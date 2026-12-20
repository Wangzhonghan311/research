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

section Means
variable {X : Type} [Fintype X]

lemma avg_sum {I : Type} (s : Finset I) (g : I → X → ℝ) :
    (avg fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [sum_comm, mul_sum]

lemma avg_mul (g : X → ℝ) (c : ℝ) :
    (avg fun x => c * g x) = c * avg g := by
  unfold avg
  rw [← mul_sum, mul_left_comm]

lemma avg_const [Nonempty X] (c : ℝ) : (avg fun _ : X => c) = c := by
  simp [avg, Fintype.card_ne_zero]

lemma avg_pi {I : Type} [Fintype I] [DecidableEq I] {B : I → Type} [∀ i, Fintype (B i)]
    (g : (i : I) → B i → ℝ) :
    (avg fun x : (i : I) → B i => ∏ i, g i (x i)) = ∏ i, avg (g i) := by
  have hc : (Fintype.card ((i : I) → B i) : ℝ) = ∏ i, (Fintype.card (B i) : ℝ) := by
    simp
  unfold avg
  rw [hc, prod_mul_distrib, prod_inv_distrib, Fintype.prod_sum]
end Means

section Column
variable {b m n : ℕ} {X : Type} (g : X → ℝ)

def mon (S : Finset (Fin b)) (x : Fin b → X) : ℝ := ∏ i ∈ S, g (x i)

lemma localMean_table (x : Fin b → X) :
    localMean b m g (table x) =
    (b.choose m : ℝ)⁻¹ * ∑ S ∈ powersetCard m univ, mon g S x := by
  simp only [localMean, table, Multiset.map_map, Multiset.powersetCard_map,
    ← Finset.map_val_val_powersetCard, Function.comp_apply, Finset.prod_map_val,
    Finset.sum_map_val, mon]

lemma table_perm (p : Equiv.Perm (Fin b)) (x : Fin b → X) : table (x ∘ p) = table x := by
  have e := congrArg (fun S : Finset (Fin b) => S.val.map x) (map_univ_equiv p)
  simpa only [table, map_val, Multiset.map_map, Equiv.coe_toEmbedding] using e

variable [Fintype X]

lemma exchange (y : Multiset X) (S T : Finset (Fin b)) (h : S.card = T.card) :
    (avg fun x => if table x = y then mon g S x else 0) =
    (avg fun x => if table x = y then mon g T x else 0) := by
  obtain ⟨p, rfl⟩ := Equiv.Perm.exists_map_finset_eq S T h
  unfold avg
  rw [← (p.symm.arrowCongr (Equiv.refl X)).sum_comp
    (fun x => if table x = y then mon g S x else 0)]
  congr 1
  apply sum_congr rfl
  intro x _
  change (if table (x ∘ p) = y then mon g S (x ∘ p) else 0) = _
  simp only [table_perm, mon, prod_map, Function.comp_apply, Equiv.coe_toEmbedding]

lemma conditional (y : Multiset X) {S : Finset (Fin b)} (h : S.card = m) :
    (avg fun x => if table x = y then mon g S x else 0) =
    localMean b m g y * (avg fun x : Fin b → X => if table x = y then 1 else 0) := by
  have hm : m ≤ b := by simpa [h] using S.card_le_univ
  have hc : (b.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  let P := powersetCard m (univ : Finset (Fin b))
  calc
    _ = (b.choose m : ℝ)⁻¹ * ∑ T ∈ P,
          (avg fun x => if table x = y then mon g T x else 0) := by
      rw [sum_congr (s₂ := P) rfl (g := fun _ => avg fun x =>
        if table x = y then mon g S x else 0)
        (fun T hT => exchange g y T S ((mem_powersetCard.mp hT).2.trans h.symm))]
      simp [P, card_powersetCard, hc]
    _ = _ := by
      rw [← avg_sum, ← avg_mul, ← avg_mul]
      apply congrArg avg
      funext x
      by_cases hx : table x = y
      · subst y
        simp [localMean_table, P]
      · simp [hx]
end Column

section Orthogonality
variable {b m n : ℕ} {X : Type} [Fintype X] [Nonempty X] {g : X → ℝ}

lemma basis_inner (hg : Balanced g) (S T : Finset (Fin b)) :
    (avg fun x => mon g S x * mon g T x) = if S = T then 1 else 0 := by
  let u := fun (U : Finset (Fin b)) (i : Fin b) (a : X) => if i ∈ U then g a else 1
  have ue (U : Finset (Fin b)) (x : Fin b → X) : mon g U x = ∏ i, u U i (x i) := by
    simp [u, prod_ite_mem, mon]
  simp_rw [ue, ← prod_mul_distrib]
  rw [avg_pi (fun i a => u S i a * u T i a)]
  by_cases h : S = T
  · subst T
    rw [ite_eq_left rfl]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ S <;> simp [u, hi, hg.1, avg_const]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra! e
      exact h (Finset.ext e)
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ S
    · have ht : i ∉ T := fun ht => hi (iff_of_true hs ht)
      simp [u, hs, ht, avg, hg.2]
    · have ht : i ∈ T := by by_contra ht; exact hi (iff_of_false hs ht)
      simp [u, hs, ht, avg, hg.2]

lemma local_inner (hg : Balanced g) :
    (avg fun x : Fin b → X => localMean b m g (table x) * localMean b n g (table x)) =
      if m = n then (b.choose m : ℝ)⁻¹ else 0 := by
  let P (j : ℕ) := powersetCard j (univ : Finset (Fin b))
  have diag (S : Finset (Fin b)) (hS : S ∈ P m) :
      ∑ T ∈ P n, (avg fun x => mon g S x * mon g T x) = if m = n then 1 else 0 := by
    simp [basis_inner hg, P, mem_powersetCard, (mem_powersetCard.mp hS).2]
  simp_rw [localMean_table, mul_mul_mul_comm (b.choose m : ℝ)⁻¹ _ (b.choose n : ℝ)⁻¹,
    sum_mul_sum]
  rw [avg_mul, avg_sum]
  simp_rw [avg_sum]
  rw [sum_congr rfl diag]
  by_cases h : m = n
  · subst n
    by_cases hc : (b.choose m : ℝ) = 0
    · simp [hc]
    · simp only [P, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ite_true, mul_one, inv_mul_cancel_right₀ hc]
  · simp [h]
end Orthogonality

section Experiments
variable {b k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)]
    (f : (h : Fin k) → A h → ℝ)

lemma zero_mass (y : (h : Fin k) → Multiset (A h)) :
    mass b f 0 y = avg fun x : (h : Fin k) → Fin b → A h =>
      if release x = y then 1 else 0 := by
  simp [mass, ordered]

lemma split_event (y : (h : Fin k) → Multiset (A h)) (g : (h : Fin k) → (Fin b → A h) → ℝ) :
    (avg fun x : (h : Fin k) → Fin b → A h =>
      if release x = y then ∏ h, g h (x h) else 0) =
      ∏ h, (avg fun z : Fin b → A h => if table z = y h then g h z else 0) := by
  rw [← avg_pi (fun h z => if table z = y h then g h z else 0)]
  simp only [Fintype.prod_ite_zero, release, funext_iff]
  apply congrArg avg
  funext x
  by_cases hx : ∀ i, table (x i) = y i <;> simp [hx]

lemma term_on_fiber (y : (h : Fin k) → Multiset (A h)) (S : Finset (Fin b)) :
    (avg fun x : (h : Fin k) → Fin b → A h =>
      if release x = y then ∏ h, mon (f h) S (x h) else 0) =
      (∏ h, localMean b S.card (f h) (y h)) * mass b f 0 y := by
  rw [split_event y (fun h => mon (f h) S), zero_mass]
  simp_rw [conditional _ _ (S := S) rfl, prod_mul_distrib]
  have e := split_event y (b := b) (fun _ _ => 1)
  simp only [prod_const_one] at e
  rw [e]

omit [∀ h, Fintype (A h)] in
lemma ordered_expansion (t : ℝ) (x : (h : Fin k) → Fin b → A h) :
    ordered f t x = ∑ S ∈ (univ : Finset (Fin b)).powerset,
      t ^ S.card * ∏ h, mon (f h) S (x h) := by
  unfold ordered
  rw [prod_one_add]
  apply sum_congr rfl
  intro S _
  rw [prod_mul_distrib, prod_const, prod_comm]
  rfl

lemma mass_expansion (b : ℕ) (t : ℝ) (y : (h : Fin k) → Multiset (A h)) :
    mass b f t y = (∑ m ∈ range (b + 1), t ^ m * coeff b m f y) * mass b f 0 y := by
  have e (x : (h : Fin k) → Fin b → A h) :
      (if release x = y then ordered f t x else 0) =
      ∑ S ∈ (univ : Finset (Fin b)).powerset,
        t ^ S.card * (if release x = y then ∏ h, mon (f h) S (x h) else 0) := by
    by_cases hx : release x = y <;> simp [hx, ordered_expansion]
  conv_lhs => unfold mass
  simp_rw [e, avg_sum, avg_mul, term_on_fiber]
  rw [sum_powerset, sum_mul]
  simp only [card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro m _
  rw [sum_powersetCard m univ (fun j => t ^ j *
    ((∏ h, localMean b j (f h) (y h)) * mass b f 0 y))]
  simp only [card_univ, Fintype.card_fin, coeff, nsmul_eq_mul]
  ring

lemma mass_pos {y : (h : Fin k) → Multiset (A h)} (hy : y ∈ outcomes b A) :
    0 < mass b f 0 y := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  rw [zero_mass, avg]
  let : Nonempty ((h : Fin k) → Fin b → A h) := ⟨x⟩
  apply mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  exact sum_pos' (fun _ _ => by split <;> simp) ⟨x, mem_univ x, by simp⟩

/-- Every feasible tuple has positive null mass and the stated likelihood ratio. -/
theorem likelihood (t : ℝ) {y : (h : Fin k) → Multiset (A h)} (hy : y ∈ outcomes b A) :
    0 < mass b f 0 y ∧
      mass b f t y / mass b f 0 y = ∑ m ∈ range (b + 1), t ^ m * coeff b m f y := by
  refine ⟨mass_pos f hy, ?_⟩
  rw [mass_expansion f b t y, mul_div_cancel_right₀ _ (mass_pos f hy).ne']

lemma null_push (b : ℕ) (G : ((h : Fin k) → Multiset (A h)) → ℝ) :
    ∑ y ∈ outcomes b A, mass b f 0 y * G y =
      (avg fun x : (h : Fin k) → Fin b → A h => G (release x)) := by
  simp_rw [zero_mass, avg, mul_assoc, sum_mul, ite_mul, one_mul, zero_mul]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [sum_ite_eq, outcomes, ite_eq_left (mem_image_of_mem release (mem_univ x))]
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

lemma constant_local {X : Type} {g : X → ℝ} (h : ∀ a, g a = 1)
    {b m : ℕ} (hm : m ≤ b) (x : Fin b → X) : localMean b m g (table x) = 1 := by
  have hc : (b.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  simp [localMean_table, mon, h, card_powersetCard, hc]

section Moments
variable {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)] [∀ h, Nonempty (A h)]
    (f : (h : Fin k) → A h → ℝ) {T : Finset (Fin k)}
    (hk : 0 < T.card) (hf : Pure T f)

omit [∀ h, Fintype (A h)] [∀ h, Nonempty (A h)] in
lemma coeff_zero (b : ℕ) (y : (h : Fin k) → Multiset (A h)) : coeff b 0 f y = 1 := by
  simp [coeff, localMean]

include hk hf in
/-- Exact null inner products. The exponent counts only the touched blocks. -/
theorem orthogonality (b m n : ℕ) :
    ∑ y ∈ outcomes b A, mass b f 0 y * (coeff b m f y * coeff b n f y) =
      if m = n then scale T.card (b.choose m) else 0 := by
  by_cases hm : m ≤ b
  swap
  · simp [coeff, Nat.choose_eq_zero_of_lt (lt_of_not_ge hm), scale]
  by_cases hn : n ≤ b
  swap
  · have hne : m ≠ n := by omega
    simp [coeff, Nat.choose_eq_zero_of_lt (lt_of_not_ge hn), hne]
  have hl (h : Fin k) :
      (avg fun z : Fin b → A h => localMean b m (f h) (table z) *
        localMean b n (f h) (table z)) =
      if h ∈ T then (if m = n then (b.choose m : ℝ)⁻¹ else 0) else 1 := by
    by_cases ha : h ∈ T
    · rw [ite_eq_left ha, local_inner (hf.1 h ha)]
    · simp [ha, constant_local (hf.2 h ha) hm, constant_local (hf.2 h ha) hn, avg_const]
  rw [null_push f b (fun y => coeff b m f y * coeff b n f y)]
  simp only [coeff, release, mul_mul_mul_comm (b.choose m : ℝ) _ (b.choose n : ℝ),
    ← prod_mul_distrib]
  rw [avg_mul, avg_pi (fun h z => localMean b m (f h) (table z) *
    localMean b n (f h) (table z))]
  simp_rw [hl]
  rw [prod_ite_mem univ T (fun _ => if m = n then (b.choose m : ℝ)⁻¹ else 0), univ_inter]
  by_cases h : m = n
  · subst n
    simp [scale, sq]
  · simp [h, prod_const, zero_pow hk.ne']

include hk hf in
/-- Normalization on the whole finite release space. -/
theorem total_mass (b : ℕ) (t : ℝ) :
    ∑ y ∈ outcomes b A, mass b f t y = 1 := by
  have h (m : ℕ) :
      ∑ y ∈ outcomes b A, coeff b m f y * mass b f 0 y = if m = 0 then 1 else 0 := by
    have e := orthogonality f hk hf b m 0
    by_cases hm : m = 0
    · subst m
      simpa [coeff_zero, scale] using e
    · simpa [coeff_zero, hm, mul_comm] using e
  simp_rw [mass_expansion f b t, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, h]
  simp [mul_ite]

include hk hf in
/-- Exact finite sum for Pearson divergence, including the top degree. -/
theorem chiSq_exact (b : ℕ) (t : ℝ) :
    chiSq b f t = ∑ m ∈ (range (b + 1)).erase 0, t ^ (2 * m) * scale T.card (b.choose m) := by
  let J := (range (b + 1)).erase 0
  have hL (y : (h : Fin k) → Multiset (A h)) (hy : y ∈ outcomes b A) :
      mass b f t y / mass b f 0 y - 1 = ∑ m ∈ J, t ^ m * coeff b m f y := by
    rw [(likelihood f t hy).2, ← sum_erase_add _ _ (show 0 ∈ range (b+1) by simp)]
    simp [coeff_zero, J]
  have hD (m n : ℕ) :
      ∑ y ∈ outcomes b A, mass b f 0 y *
        (t ^ m * coeff b m f y * (t ^ n * coeff b n f y)) =
        t ^ m * t ^ n * (if m = n then scale T.card (b.choose m) else 0) := by
    rw [← orthogonality f hk hf b m n, mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  unfold chiSq
  rw [sum_congr rfl (g := fun y => mass b f 0 y * (∑ m ∈ J, t ^ m * coeff b m f y) ^ 2)
    (fun y hy => by rw [hL y hy])]
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  simp_rw [hD]
  simp [mul_ite, hm, J, two_mul, pow_add]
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
    0 ≤ mass b f t y := by
  have hsign (h : Fin k) (a : A h) : |f h a| = 1 := by
    have hsq : |f h a| ^ 2 = 1 := by
      by_cases ha : h ∈ T
      · rw [sq_abs, sq, (hf.1 h ha).1]
      · simp [hf.2 h ha]
    nlinarith [abs_nonneg (f h a)]
  unfold mass avg
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro x _
  split
  · apply prod_nonneg
    intro i _
    have he : |t * ∏ h, f h (x h i)| ≤ 1 := by
      simpa [abs_mul, abs_prod, hsign] using ht
    linarith only [(abs_le.mp he).1]
  · exact le_rfl

variable [∀ h, Nonempty (A h)] (hk : 0 < T.card)

lemma tangent {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hc : 0 < c) :
    p * Real.log (p / q) ≤
      p * Real.log c + (q * (p / q - 1)^2 + 2 * p - q) * c⁻¹ - p := by
  have e : q * (p / q - 1)^2 + 2 * p - q = p * (p / q) := by
    field_simp
    ring
  rw [e]
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    simp
  have hx := div_pos h hq
  have ht := Real.log_le_sub_one_of_pos (div_pos hx hc)
  rw [Real.log_div hx.ne' hc.ne', div_eq_mul_inv (p / q) c] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hp]

omit [∀ h, Nonempty (A h)] in
lemma chi_nonneg (b : ℕ) (t : ℝ) : 0 ≤ chiSq b f t :=
  sum_nonneg (fun _ hy => mul_nonneg (mass_pos f hy).le (sq_nonneg _))

include hk hf in
lemma kl_le_log (b : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    kl b f t ≤ Real.log (1 + chiSq b f t) := by
  let c := 1 + chiSq b f t
  have hc : 0 < c := add_pos_of_pos_of_nonneg zero_lt_one (chi_nonneg f b t)
  unfold kl
  refine le_trans (sum_le_sum fun y hy =>
    tangent (mass_nonneg f hf b ht y) (mass_pos f hy) hc) ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib,
    sum_add_distrib, ← mul_sum, total_mass f hk hf, total_mass f hk hf]
  change 1 * Real.log c + (chiSq b f t + 2 * 1 - 1) * c⁻¹ - 1 ≤ Real.log c
  rw [show chiSq b f t + 2 * 1 - 1 = c by unfold c; ring, mul_inv_cancel₀ hc.ne']
  simp
end Entropy

section Bounds

lemma choose_interior {b m : ℕ} (h : 0 < m) (hb : m < b) : b ≤ b.choose m := by
  induction b generalizing m with
  | zero => omega
  | succ b ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hm : m = 0
      · simp [hm]
      rw [Nat.choose_succ_succ]
      exact Nat.add_le_add (ih (by omega) (by omega)) (Nat.choose_pos (by omega))

lemma scale_one (c : ℝ) : scale 1 c = c := by
  by_cases hc : c = 0
  · simp [scale, hc]
  · simp [scale, sq, hc]

lemma scale_many (p : ℕ) {c : ℝ} (hc : 0 < c) :
    scale (p + 2) c = (c⁻¹) ^ p := by
  unfold scale
  rw [pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, mul_one]

lemma geometric_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) (b : ℕ) :
    ∑ m ∈ (range b).erase 0, x^m ≤ (4/3) * x := by
  cases b with
  | zero => simp [hx]
  | succ n =>
    rw [sum_erase_eq_sub (by simp), sum_range_succ', add_sub_cancel_right]
    simp_rw [pow_succ]
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ hx
    have hg := geom_sum_mul_of_le_one (show x ≤ 1 by linarith) n
    have h0 : 0 ≤ ∑ m ∈ range n, x ^ m := sum_nonneg fun _ _ => by positivity
    nlinarith only [hg, pow_nonneg hx n, mul_le_mul_of_nonneg_left hx' h0]

lemma tail_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) {b : ℕ} (hb : 0 < b) (p : ℕ) :
    x ^ b ≤ 4 * (p.factorial : ℝ) * x * (b : ℝ)⁻¹ ^ p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have he : ((n.succ : ℕ) : ℝ) ^ p ≤ 4 ^ n.succ * (p.factorial : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (n.succ : ℝ) (by positivity) p
    have h2 : Real.exp (n.succ : ℝ) ≤ 4 ^ n.succ := by
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le
        (show Real.exp 1 ≤ 4 by linarith [Real.exp_one_lt_three]) n.succ
      rwa [← Real.exp_natCast_mul, mul_one] at h3
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < p.factorial)).mp (h1.trans h2)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_succ]
  calc
    _ ≤ ((1/4 : ℝ)^n * x) * (4 ^ n.succ * (p.factorial : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' n) hx) he
        (by positivity) (by positivity)
    _ = _ := by
      rw [one_div, inv_pow, pow_succ]
      field_simp

lemma scale_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/4) {b : ℕ} (hb : 0 < b) (p : ℕ) :
    ∑ m ∈ (range (b+1)).erase 0, x^m * scale (p+2) (b.choose m) ≤
    (4/3 + 4 * (p.factorial : ℝ)) * x * scale (p+2) b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let g := fun m => x^m * scale (p+2) (b.choose m)
  have hsplit : ∑ m ∈ (range (b+1)).erase 0, g m =
      (∑ m ∈ (range b).erase 0, g m) + x^b := by
    rw [sum_erase_eq_sub (by simp), sum_range_succ, sum_erase_eq_sub (by simpa using hb)]
    simp only [g, Nat.choose_self, Nat.cast_one, scale, one_pow, inv_one, mul_one]
    ring
  rw [hsplit, scale_many p hb']
  have hi : ∑ m ∈ (range b).erase 0, g m ≤ (4/3) * x * (b : ℝ)⁻¹ ^ p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (geometric_bound hx hx' b)
        (show 0 ≤ (b : ℝ)⁻¹ ^ p by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro m hm
    obtain ⟨hm0,hmb⟩ := mem_erase.mp hm
    have hc : (b : ℝ) ≤ b.choose m := by
      exact_mod_cast choose_interior (Nat.pos_of_ne_zero hm0) (mem_range.mp hmb)
    dsimp only [g]
    rw [scale_many p (hb'.trans_le hc)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hb' hc) p)
      (by positivity)
  linarith only [hi, tail_bound hx hx' hb p]
end Bounds

section Information
variable {k : ℕ} {A : Fin k → Type} [∀ h, Fintype (A h)] [∀ h, Nonempty (A h)]
    (f : (h : Fin k) → A h → ℝ) {T : Finset (Fin k)}
    (hk : 0 < T.card) (hf : Pure T f)
include hk hf

/-- The logarithmic bound is needed when only one block is touched. -/
lemma one_block (h : T.card = 1) (b : ℕ) (t : ℝ) :
    1 + chiSq b f t = (1 + t ^ 2) ^ b := by
  rw [chiSq_exact f hk hf]
  simp_rw [h, scale_one, pow_mul]
  rw [add_comm (1 : ℝ) (t ^ 2), add_pow, sum_erase_eq_sub (by simp)]
  simp

/-- Finite-sample information bound with the manuscript's constant. -/
theorem kl_bound {b s : ℕ} (hb : 0 < b) (hs : T.card ≤ s) {t : ℝ} (ht : |t| ≤ 1/2) :
    kl b f t ≤ (4/3 + 4 * ((s - 2).factorial : ℝ)) * t ^ 2 * scale T.card b := by
  refine (kl_le_log f hf hk b (show |t| ≤ 1 by linarith)).trans ?_
  have h0 : 0 ≤ t ^ 2 := sq_nonneg t
  have h1 : t ^ 2 ≤ 1/4 := by nlinarith [sq_abs t, abs_nonneg t]
  by_cases h : T.card = 1
  · rw [one_block f hk hf h b t, Real.log_pow, h, scale_one]
    have hl := Real.log_one_add_le_self (show -1 < t ^ 2 by linarith)
    have ha : (1 : ℝ) ≤ 4/3 + 4 * ((s - 2).factorial : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) (s - 2).factorial
      linarith
    calc
      _ ≤ (b : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 1 * t ^ 2 * (b : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha h0) (by positivity)
  · refine (Real.log_one_add_le_self (show -1 < chiSq b f t by
      linarith [chi_nonneg f b t])).trans ?_
    rw [chiSq_exact f hk hf]
    let p := T.card - 2
    have hp : T.card = p + 2 := by unfold p; omega
    simp_rw [hp, pow_mul]
    apply (scale_bound h0 h1 hb p).trans
    have hfac : (p.factorial : ℝ) ≤ (s - 2).factorial := by
      exact_mod_cast Nat.factorial_le (show p ≤ s - 2 by omega)
    have hscl : 0 ≤ scale (p+2) b := by unfold scale; positivity
    apply mul_le_mul_of_nonneg_right _ hscl
    apply mul_le_mul_of_nonneg_right _ h0
    linarith only [hfac]
end Information

section BinaryCube

/-- Walsh character of the chosen fields in one binary block. -/
def parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)

lemma parity_balanced {d : ℕ} {S : Finset (Fin d)} (h : S.Nonempty) :
    Balanced (parity S) := by
  let g : Bool → ℝ := fun v => if v then -1 else 1
  have hg : Balanced g := by
    constructor
    · intro a
      cases a <;> simp [g]
    · simp [g]
  constructor
  · intro x
    change mon g S x * mon g S x = 1
    simp [mon, ← prod_mul_distrib, hg.1]
  · have hu := basis_inner hg S ∅
    rw [ite_eq_right h.ne_empty] at hu
    have hn : (Fintype.card (Fin d → Bool) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    change ∑ x : Fin d → Bool, mon g S x = 0
    simpa [mon, avg, hn] using hu

variable {k : ℕ} {d : Fin k → ℕ} (S : (h : Fin k) → Finset (Fin (d h)))

/-- The set of touched blocks among all released tables. -/
def touched : Finset (Fin k) := univ.filter (fun h => (S h).Nonempty)

/-- The binary model satisfies the sign hypotheses even with untouched blocks. -/
theorem cube_pure : Pure (touched S) (fun h => parity (S h)) := by
  constructor
  · intro h hh
    exact parity_balanced (mem_filter.mp hh).2
  · intro h hh x
    have he : S h = ∅ := by simpa [touched] using hh
    simp [parity, he]

lemma touched_le_support : (touched S).card ≤ ∑ h, (S h).card := by
  calc
    _ = ∑ _h ∈ touched S, 1 := by simp
    _ ≤ ∑ h ∈ touched S, (S h).card :=
      sum_le_sum fun _ hh => one_le_card.mpr (mem_filter.mp hh).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Specialization to arbitrary binary block widths and query support. -/
theorem cube_kl_bound {b : ℕ} (hb : 0 < b) (hS : (touched S).Nonempty)
    {t : ℝ} (ht : |t| ≤ 1/2) :
    kl b (fun h => parity (S h)) t ≤
      (4/3 + 4 * (((∑ h, (S h).card) - 2).factorial : ℝ)) * t ^ 2 *
        scale (touched S).card b :=
  kl_bound _ (card_pos.mpr hS) (cube_pure S) hb (touched_le_support S) ht
end BinaryCube
end BlockHistograms
end
end
