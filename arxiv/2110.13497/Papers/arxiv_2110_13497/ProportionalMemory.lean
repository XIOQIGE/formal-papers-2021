module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13497.MartingaleLimits

/-!
# Proportional Increasing Memory: Moment and Variance Asymptotics

This module formalizes Section 6 (Proposition 6.1) of Allan Gut and Ulrich Stadtmüller,
"The Elephant random walk with gradually increasing memory", for a triangular array of ordinary
elephant random walks with initial-segment memory `initMem (m n)` where `m n / n → α ∈ (0, 1]`.

Main contents:
* `prop_6_1_coeff_sq`: algebraic equivalence between the expanded and factored variance
  coefficients `((2 * p - 1) * (1 - α) + α) ^ 2`.
* `proposition_6_1_a` and `proposition_6_1_a_half`: subcritical regime `0 < p < 3 / 4` (and the
  symmetric case `p = 1 / 2`) for `S_n * √(m n) / n` and `S_n / √n`.
* `proposition_6_1_b`: critical regime `p = 3 / 4` for `S_n * √(m n / log (m n)) / n`.
* `proposition_6_1_c`: supercritical regime `3 / 4 < p < 1` for `S_n * (m n) ^ (2 * (1 - p)) / n`,
  giving the repaired nonzero mean limit (together with its strict positivity) and the variance
  limit.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

section Helpers

/-- If `(m n : ℝ) / n → α > 0`, then `m n → ∞`. -/
private lemma tendsto_atTop_of_div_tendsto_pos {m : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto m atTop atTop := by
  have hhalf : ∀ᶠ n : ℕ in atTop, α / 2 ≤ (m n : ℝ) / (n : ℝ) :=
    hm_ratio.eventually (le_mem_nhds (half_lt_self hα))
  have hlin : Tendsto (fun n : ℕ ↦ (α / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hα)
  rw [tendsto_atTop_atTop]
  intro M
  have hM : ∀ᶠ n : ℕ in atTop, (M : ℝ) ≤ (α / 2) * (n : ℝ) :=
    hlin.eventually (eventually_ge_atTop (M : ℝ))
  have hge : ∀ᶠ n : ℕ in atTop, M ≤ m n := by
    filter_upwards [hhalf, hM, eventually_ge_atTop 1] with n hn1 hn2 hn_pos
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (α / 2) * (n : ℝ) ≤ (m n : ℝ) := (le_div_iff₀ hn0).mp hn1
    exact Nat.cast_le.mp (hn2.trans hmul)
  exact eventually_atTop.mp hge

/-- Exact rescaled mean identity for an ordinary ERW with initial memory `initMem m`. -/
private lemma integral_partialSum_mul_div_of_initMem_erw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p a : ℝ} {m n : ℕ} (h : IsERWWithMemory p (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, partialSum X n ω * a / (n : ℝ) ∂P =
      ((2 * p - 1) + 2 * (1 - p) * ((m : ℝ) / (n : ℝ))) *
        ((a / (m : ℝ)) * ∫ ω, partialSum X m ω ∂P) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_div, integral_mul_const, h.integral_partialSum_of_initMem hm hmn]
  field_simp [hm0, hn0]; ring

/-- Exact rescaled variance identity for an ordinary ERW with initial memory `initMem m`. -/
private lemma variance_partialSum_mul_div_of_initMem_erw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p a : ℝ} {m n : ℕ} (h : IsERWWithMemory p (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      ((2 * p - 1) * (1 - (m : ℝ) / (n : ℝ)) + (m : ℝ) / (n : ℝ)) ^ 2 *
        ((a / (m : ℝ)) ^ 2 * Var[partialSum X m; P]) +
      (a ^ 2 / (n : ℝ)) * (1 - (m : ℝ) / (n : ℝ)) *
        (1 - (2 * p - 1) ^ 2 * ((∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_scale : Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      Var[partialSum X n; P] * (a / (n : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ partialSum X n ω * a / (n : ℝ)) =
        fun ω ↦ partialSum X n ω * (a / (n : ℝ)) := by ext ω; ring
    rw [heq, variance_mul_const]
  have hN : ∫ ω, nonZeroCount X m ω ∂P = (m : ℝ) := by
    rw [integral_congr_ae (h.ae_nonZeroCount_eq m), integral_const]; simp
  rw [hvar_scale, h.variance_partialSum_of_initMem hm hmn, hN]
  field_simp [hm0, hn0]; ring

/-- Elementary bound `0 ≤ E[S_m^2] / m^2 ≤ 1` for any delayed (or ordinary) ERW at `1 ≤ m`. -/
private lemma integral_partialSum_sq_div_sq_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p q r : ℝ} {mem : ℕ → Finset ℕ}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2 ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hall : ∀ᵐ ω ∂P, ∀ k < m, |X k ω| ≤ 1 := by
    have hball : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |X k ω| ≤ 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
    filter_upwards [hball] with ω hω k hk
    exact hω k (Finset.mem_range.mpr hk)
  have hae_le : (fun ω ↦ partialSum X m ω ^ 2) ≤ᵐ[P] fun _ ↦ (m : ℝ) ^ 2 := by
    filter_upwards [hall] with ω hω
    have habs : |partialSum X m ω| ≤ (m : ℝ) := abs_partialSum_le X m ω hω
    rw [← sq_abs]
    nlinarith [abs_nonneg (partialSum X m ω)]
  have hint_le : ∫ ω, partialSum X m ω ^ 2 ∂P ≤ (m : ℝ) ^ 2 := by
    calc ∫ ω, partialSum X m ω ^ 2 ∂P
        ≤ ∫ _ω, (m : ℝ) ^ 2 ∂P :=
          integral_mono_ae (h.memLp_partialSum m 2).integrable_sq (integrable_const _) hae_le
      _ = (m : ℝ) ^ 2 := by simp
  exact (div_le_one (sq_pos_of_pos hm_pos)).mpr hint_le

/-- The linear drift factor `(2p - 1)(1 - m/n) + m/n` converges to `(2p - 1)(1 - α) + α`. -/
private lemma tendsto_prop_6_1_coeff {m : ℕ → ℕ} {p α : ℝ}
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (2 * p - 1) * (1 - (m n : ℝ) / (n : ℝ)) + (m n : ℝ) / (n : ℝ))
      atTop (𝓝 ((2 * p - 1) * (1 - α) + α)) :=
  ((tendsto_const_nhds.sub hm_ratio).const_mul (2 * p - 1)).add hm_ratio

/-- The equivalent form `(2p - 1) + 2(1 - p)(m/n)` converges to `(2p - 1) + 2α(1 - p)`. -/
private lemma tendsto_prop_6_1_mean_coeff {m : ℕ → ℕ} {p α : ℝ}
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ (2 * p - 1) + 2 * (1 - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 ((2 * p - 1) + 2 * α * (1 - p))) := by
  have h := (tendsto_const_nhds (x := 2 * p - 1)).add (hm_ratio.const_mul (2 * (1 - p)))
  rwa [show (2 * p - 1) + 2 * (1 - p) * α = (2 * p - 1) + 2 * α * (1 - p) by ring] at h

end Helpers

/-! ## Section 1: Proposition 6.1 (Proportional Initial Memory) -/

/-- Algebraic equivalence of the two forms of the squared variance coefficient in
Proposition 6.1(a) and (c). -/
theorem prop_6_1_coeff_sq (p α : ℝ) :
    ((2 * p - 1) * (1 - α) + α) ^ 2 =
      (2 * p - 1) ^ 2 * (1 - α) ^ 2 + 2 * (2 * p - 1) * α * (1 - α) + α ^ 2 := by
  ring

section Proposition61

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p α : ℝ} {m : ℕ → ℕ}

/-- **Proposition 6.1(a)** (`0 < p < 3 / 4`, `m n / n → α ∈ (0, 1]`): mean and variance
asymptotics of `S_n * √(m n) / n`. -/
theorem proposition_6_1_a
    (hp0 : 0 < p) (hp34 : p < 3 / 4) (hα_pos : 0 < α)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 (1 / (3 - 4 * p) * ((2 * p - 1) * (1 - α) + α) ^ 2 + α * (1 - α))) := by
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_of_div_tendsto_pos hα_pos hm_ratio
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p hp0.le (by linarith)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hmean0 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ∂P₀) / Real.sqrt (m n : ℝ))
      atTop (𝓝 0) :=
    (tendsto_integral_partialSum_div_sqrt_erw_subcrit h₀ hp0 hp34).comp hm_top
  have hvar0 : Tendsto (fun n : ℕ ↦ Var[partialSum X₀ (m n); P₀] / (m n : ℝ))
      atTop (𝓝 (1 / (3 - 4 * p))) :=
    (tendsto_variance_partialSum_div_erw_subcrit h₀ hp0 hp34).comp hm_top
  have hsq0 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ))
      atTop (𝓝 (1 / (3 - 4 * p))) := by
    have h1 := (tendsto_integral_partialSum_sq_div_rpow_subcrit h₀ (by linarith) (by linarith)
      (by norm_num)).comp hm_top
    rw [show (p + (1 - p)) / ((3 * (1 - p) - p) * Real.Gamma (p + (1 - p))) = 1 / (3 - 4 * p) by
      rw [show p + (1 - p) = 1 by ring, Real.Gamma_one, mul_one]; ring_nf] at h1
    exact h1.congr fun n ↦ by simp only [Function.comp_apply, sub_zero, Real.rpow_one]
  have hmean : Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
    have hprod := (tendsto_prop_6_1_mean_coeff (p := p) hm_ratio).mul hmean0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn hmp hml,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (m n : ℝ) / (m n : ℝ) = (Real.sqrt (m n : ℝ))⁻¹ := by
      have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
      rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]
    rw [hsq, inv_mul_eq_div]
  have hvar : Tendsto
      (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 (1 / (3 - 4 * p) * ((2 * p - 1) * (1 - α) + α) ^ 2 + α * (1 - α))) := by
    have hsq_div : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
      have hmul := hsq0.mul hinv
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by ring
    have hterm1 : Tendsto (fun n : ℕ ↦
        ((2 * p - 1) * (1 - (m n : ℝ) / (n : ℝ)) + (m n : ℝ) / (n : ℝ)) ^ 2 *
          (Var[partialSum X₀ (m n); P₀] / (m n : ℝ)))
        atTop (𝓝 (((2 * p - 1) * (1 - α) + α) ^ 2 * (1 / (3 - 4 * p)))) :=
      ((tendsto_prop_6_1_coeff (p := p) hm_ratio).pow 2).mul hvar0
    have hterm2 : Tendsto (fun n : ℕ ↦
        ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
          (1 - (2 * p - 1) ^ 2 * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2)))
        atTop (𝓝 (α * (1 - α))) := by
      have h2 := (hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hsq_div.const_mul ((2 * p - 1) ^ 2)))
      simpa using h2
    have hsum := hterm1.add hterm2
    rw [mul_comm (((2 * p - 1) * (1 - α) + α) ^ 2) (1 / (3 - 4 * p))] at hsum
    refine hsum.congr' ?_
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [variance_partialSum_mul_div_of_initMem_erw hXn hmp hml,
      variance_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
      integral_partialSum_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, Real.sq_sqrt hm_pos'.le]
    field_simp [hm_pos'.ne']
  exact ⟨hmean, hvar⟩

/-- **Proposition 6.1(a), symmetric case `p = 1 / 2`**: `Var[S_n * √(m n) / n] → α` and
equivalently `Var[S_n / √n] → 1`. -/
theorem proposition_6_1_a_half
    (hα_pos : 0 < α)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory (1 / 2) (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 α) ∧
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n])
      atTop (𝓝 1) := by
  have h1 := (proposition_6_1_a (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 3 / 4) hα_pos hm_pos hm_le hm_ratio hX).2
  have hlim : 1 / (3 - 4 * (1 / 2 : ℝ)) * ((2 * (1 / 2 : ℝ) - 1) * (1 - α) + α) ^ 2 +
      α * (1 - α) = α := by ring
  rw [hlim] at h1
  have h2 : Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n])
      atTop (𝓝 1) := by
    have hdiv := h1.div hm_ratio hα_pos.ne'
    rw [div_self hα_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hm_pos, hm_le] with n hmp hml
    dsimp only [Pi.div_apply]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv1 : Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n] =
        Var[partialSum (X n) n; P n] * (Real.sqrt (m n : ℝ) / (n : ℝ)) ^ 2 := by
      have heq : (fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ)) =
          fun ω ↦ partialSum (X n) n ω * (Real.sqrt (m n : ℝ) / (n : ℝ)) := by ext ω; ring
      rw [heq, variance_mul_const]
    have hv2 : Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n] =
        Var[partialSum (X n) n; P n] * ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
      simpa only [div_eq_mul_inv] using
        variance_mul_const ((Real.sqrt (n : ℝ))⁻¹) (partialSum (X n) n) (P n)
    rw [hv1, hv2, div_pow, inv_pow, Real.sq_sqrt hm_pos'.le, Real.sq_sqrt hn_pos'.le]
    field_simp [hm_pos'.ne', hn_pos'.ne']
  exact ⟨h1, h2⟩

/-- **Proposition 6.1(b)** (`p = 3 / 4`, `m n / n → α ∈ (0, 1]`): mean and variance asymptotics
of `S_n * √(m n / log (m n)) / n`. -/
theorem proposition_6_1_b
    (hα_pos : 0 < α)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory (3 / 4) (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω *
          Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
      atTop (𝓝 ((1 / 4) * (1 - α) ^ 2 + α)) := by
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_of_div_tendsto_pos hα_pos hm_ratio
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory (3 / 4) (by norm_num) (by norm_num)
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hmean0 : Tendsto
      (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ∂P₀) / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))
      atTop (𝓝 0) := (tendsto_integral_partialSum_div_erw_crit h₀).comp hm_top
  have hvar0 : Tendsto
      (fun n : ℕ ↦ Var[partialSum X₀ (m n); P₀] / ((m n : ℝ) * Real.log (m n : ℝ)))
      atTop (𝓝 1) := (tendsto_variance_partialSum_div_erw_crit h₀).comp hm_top
  have hmean : Tendsto (fun n : ℕ ↦
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
    have hprod := (tendsto_prop_6_1_mean_coeff (p := 3 / 4) hm_ratio).mul hmean0
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm2, hm_le, hX] with n hm2n hml hXn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn (by omega) hml,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    have hsqrt_eq : Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (m n : ℝ) =
        (Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)))⁻¹ := by
      rw [Real.sqrt_div hm_pos'.le, Real.sqrt_mul hm_pos'.le]
      have hs1 : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
      have hs2 : Real.sqrt (Real.log (m n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, div_eq_div_iff hs2 (mul_ne_zero hs1 hs2)]
      calc Real.sqrt (m n : ℝ) * (Real.sqrt (m n : ℝ) * Real.sqrt (Real.log (m n : ℝ)))
          = (Real.sqrt (m n : ℝ) * Real.sqrt (m n : ℝ)) * Real.sqrt (Real.log (m n : ℝ)) := by ring
        _ = (m n : ℝ) * Real.sqrt (Real.log (m n : ℝ)) := by rw [Real.mul_self_sqrt hm_pos'.le]
    rw [hsqrt_eq, inv_mul_eq_div]
  have hvar : Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ partialSum (X n) n ω *
        Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ); P n])
      atTop (𝓝 ((1 / 4) * (1 - α) ^ 2 + α)) := by
    have hterm1 : Tendsto (fun n : ℕ ↦
        ((2 * (3 / 4 : ℝ) - 1) * (1 - (m n : ℝ) / (n : ℝ)) + (m n : ℝ) / (n : ℝ)) ^ 2 *
          (Var[partialSum X₀ (m n); P₀] / ((m n : ℝ) * Real.log (m n : ℝ))))
        atTop (𝓝 ((1 / 4) * (1 - α) ^ 2 + α)) := by
      have h1 := ((tendsto_prop_6_1_coeff (p := 3 / 4) hm_ratio).pow 2).mul hvar0
      rw [mul_one, show ((2 * (3 / 4 : ℝ) - 1) * (1 - α) + α) ^ 2 = (1 / 4) * (1 - α) ^ 2 + α by
        ring] at h1
      exact h1
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    have hterm2 : Tendsto (fun n : ℕ ↦
        (((m n : ℝ) / (n : ℝ)) / Real.log (m n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
          (1 - (2 * (3 / 4 : ℝ) - 1) ^ 2 *
            ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun n : ℕ ↦
          (((m n : ℝ) / (n : ℝ)) / Real.log (m n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hm_ratio.div_atTop hlog_top).mul (tendsto_const_nhds.sub hm_ratio)
      have hupper : Tendsto (fun n : ℕ ↦
          ‖(((m n : ℝ) / (n : ℝ)) / Real.log (m n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ))‖ * (2 : ℝ))
          atTop (𝓝 0) := by
        simpa using hzero.norm.mul_const (2 : ℝ)
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hm_pos] with n hmp
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h0 : 0 ≤ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 :=
        div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      have h1 : (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 ≤ 1 :=
        integral_partialSum_sq_div_sq_le_one h₀ hmp
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hm2, hm_le, hX] with n hm2n hml hXn
    rw [variance_partialSum_mul_div_of_initMem_erw hXn (by omega) hml,
      variance_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
      integral_partialSum_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
    rw [div_pow, Real.sq_sqrt (div_nonneg hm_pos'.le hlog_pos.le)]
    field_simp [hm_pos'.ne', hlog_pos.ne']
  exact ⟨hmean, hvar⟩

/-- **Proposition 6.1(c)** (`3 / 4 < p < 1`, `m n / n → α ∈ (0, 1]`): repaired nonzero mean
asymptotic (with strict positivity) and variance asymptotic of `S_n * (m n) ^ (2 * (1 - p)) / n`. -/
theorem proposition_6_1_c
    (hp34 : 3 / 4 < p) (hp1 : p < 1) (hα_pos : 0 < α)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hX : ∀ᶠ n in atTop, IsERWWithMemory p (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
      atTop (𝓝 (((2 * p - 1) / Real.Gamma (2 * p)) * ((2 * p - 1) + 2 * α * (1 - p)))) ∧
    0 < ((2 * p - 1) / Real.Gamma (2 * p)) * ((2 * p - 1) + 2 * α * (1 - p)) ∧
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      atTop (𝓝 ((1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2) * ((2 * p - 1) * (1 - α) + α) ^ 2)) := by
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_of_div_tendsto_pos hα_pos hm_ratio
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_isERWWithMemory p (by linarith) hp1.le
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)
  have hmean0 : Tendsto (fun n : ℕ ↦ (∫ ω, partialSum X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (2 * p - 1))
      atTop (𝓝 ((2 * p - 1) / Real.Gamma (2 * p))) := by
    have h1 := (tendsto_integral_partialSum_div_erw_supercrit h₀ hp34).comp hm_top
    exact h1.congr fun n ↦ integral_div _ _
  have hvar0 : Tendsto (fun n : ℕ ↦ Var[partialSum X₀ (m n); P₀] / (m n : ℝ) ^ (2 * (2 * p - 1)))
      atTop (𝓝 (1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2)) := by
    have h1 := (tendsto_variance_partialSum_div_supercrit h₀ (by linarith) (by norm_num)).comp
      hm_top
    rw [show p + (1 - p) = 1 by ring, show p - 3 * (1 - p) = 4 * p - 3 by ring,
      show 1 + (p - (1 - p)) = 2 * p by ring, show p - (1 - p) = 2 * p - 1 by ring] at h1
    exact h1
  have hmean : Tendsto
      (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ) ∂P n)
      atTop (𝓝 (((2 * p - 1) / Real.Gamma (2 * p)) * ((2 * p - 1) + 2 * α * (1 - p)))) := by
    have hprod := (tendsto_prop_6_1_mean_coeff (p := p) hm_ratio).mul hmean0
    rw [mul_comm ((2 * p - 1) + 2 * α * (1 - p))] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [integral_partialSum_mul_div_of_initMem_erw hXn hmp hml,
      integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : (m n : ℝ) ^ (2 * (1 - p)) / (m n : ℝ) = ((m n : ℝ) ^ (2 * p - 1))⁻¹ := by
      rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
      congr 1; ring
    rw [hrpow, inv_mul_eq_div]
  have hmean_pos : 0 < ((2 * p - 1) / Real.Gamma (2 * p)) * ((2 * p - 1) + 2 * α * (1 - p)) :=
    mul_pos (div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (by nlinarith)
  have hvar : Tendsto (fun n : ℕ ↦
      Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (2 * (1 - p)) / (n : ℝ); P n])
      atTop (𝓝 ((1 / ((4 * p - 3) * Real.Gamma (2 * (2 * p - 1))) -
        (2 * p - 1) ^ 2 / Real.Gamma (2 * p) ^ 2) * ((2 * p - 1) * (1 - α) + α) ^ 2)) := by
    have hterm1 := ((tendsto_prop_6_1_coeff (p := p) hm_ratio).pow 2).mul hvar0
    rw [mul_comm (((2 * p - 1) * (1 - α) + α) ^ 2)] at hterm1
    have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 - 4 * p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 4 * p - 3)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hterm2 : Tendsto (fun n : ℕ ↦
        ((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (3 - 4 * p) * (1 - (m n : ℝ) / (n : ℝ)) *
          (1 - (2 * p - 1) ^ 2 * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun n : ℕ ↦
          ((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (3 - 4 * p) * (1 - (m n : ℝ) / (n : ℝ)))
          atTop (𝓝 0) := by
        simpa using (hm_ratio.mul hpow_neg).mul (tendsto_const_nhds.sub hm_ratio)
      have hupper : Tendsto (fun n : ℕ ↦
          ‖((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (3 - 4 * p) * (1 - (m n : ℝ) / (n : ℝ))‖ * (2 : ℝ))
          atTop (𝓝 0) := by
        simpa using hzero.norm.mul_const (2 : ℝ)
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hm_pos] with n hmp
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h0 : 0 ≤ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 :=
        div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      have h1 : (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 ≤ 1 :=
        integral_partialSum_sq_div_sq_le_one h₀ hmp
      have h2p : (2 * p - 1) ^ 2 ≤ 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [variance_partialSum_mul_div_of_initMem_erw hXn hmp hml,
      variance_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
      integral_partialSum_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : ((m n : ℝ) ^ (2 * (1 - p)) / (m n : ℝ)) ^ 2 =
        ((m n : ℝ) ^ (2 * (2 * p - 1)))⁻¹ := by
      rw [div_pow, ← Real.rpow_mul_natCast hm_pos'.le, ← Real.rpow_two,
        ← Real.rpow_sub hm_pos', ← Real.rpow_neg hm_pos'.le]
      congr 1; push_cast; ring
    have h2 : ((m n : ℝ) ^ (2 * (1 - p))) ^ 2 / (n : ℝ) =
        ((m n : ℝ) / (n : ℝ)) * (m n : ℝ) ^ (3 - 4 * p) := by
      rw [← Real.rpow_mul_natCast hm_pos'.le, div_mul_eq_mul_div,
        mul_comm (m n : ℝ) ((m n : ℝ) ^ (3 - 4 * p)), ← Real.rpow_add_one hm_pos'.ne']
      congr 2; push_cast; ring
    rw [h1, h2, inv_mul_eq_div]
  exact ⟨hmean, hmean_pos, hvar⟩

end Proposition61

end Papers.arxiv_2110_13497
