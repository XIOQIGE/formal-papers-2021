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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2110_13497.MartingaleLimits

import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg

/-!
# Delayed ERW with Gradually Increasing Memory: Moments, Supercritical Limit, and Zero Counts

This module formalizes Section 4.1 (Proposition 4.1, Remark 4.1, and Theorem 4.1(c)) and
Section 4.2 (Proposition 4.2 and Theorem 4.2) of Allan Gut and Ulrich Stadtmüller, "The Elephant
random walk with gradually increasing memory", for a triangular array of delayed elephant random
walks with initial-segment memory `initMem (m n)` where `m n → ∞` and `m n / n → 0`.

Main contents:
* **Proposition 4.1 (means)**: exact identities and limits `proposition_4_1_a_mean`,
  `proposition_4_1_b_mean`, and `proposition_4_1_c_mean`.
* **Proposition 4.1 (repaired variances)** and **Remark 4.1 (repaired)**: sharp variance
  asymptotics across the true phase transition at `p = 3 * q` (`proposition_4_1_a_var_repaired`,
  `proposition_4_1_b_var_repaired`, `proposition_4_1_c_var_repaired`, `remark_4_1_repaired`),
  together with vanishing of the unrepaired scalings (`proposition_4_1_a_var_unrepaired_zero`,
  `remark_4_1_unrepaired_zero`) when `0 < r < 1`.
* **Theorem 4.1(c)**: convergence in distribution `theorem_4_1_c` of
  `S_n * (m n) ^ (1 + q - p) / n` to `(p - q) * L'` in the full supercritical regime `3 * q < p`.
* **Section 4.2 (nonzero/zero counts)**: `proposition_4_2_mean`, `proposition_4_2_second_moment`
  (with quantitative `O(m/n + 1/m)` and repaired `O(m/n + m^(r - 1))` error bounds), and
  `theorem_4_2` (convergence in distribution of `N_n^* * (m n) ^ r / n` to `Y / Γ(1 - r)`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Moment Scaling, Markov, and Distributional Transfer Helpers -/

section Helpers

/-- Exact rescaled mean identity for a delayed ERW with initial memory `initMem m`. -/
private lemma integral_partialSum_mul_div_of_initMem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p q r a : ℝ} {m n : ℕ} (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∫ ω, partialSum X n ω * a / (n : ℝ) ∂P =
      ((p - q) + (1 + q - p) * ((m : ℝ) / (n : ℝ))) *
        ((a / (m : ℝ)) * ∫ ω, partialSum X m ω ∂P) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_div, integral_mul_const, h.integral_partialSum_of_initMem hm hmn]
  field_simp [hm0, hn0]; ring

/-- Exact rescaled variance identity for a delayed ERW with initial memory `initMem m`. -/
private lemma variance_partialSum_mul_div_of_initMem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {p q r a : ℝ} {m n : ℕ} (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      ((p - q) + (1 + q - p) * ((m : ℝ) / (n : ℝ))) ^ 2 *
        ((a / (m : ℝ)) ^ 2 * Var[partialSum X m; P]) +
      (a ^ 2 / (n : ℝ)) * (1 - (m : ℝ) / (n : ℝ)) *
        ((p + q) * ((∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ)) -
          (p - q) ^ 2 * ((∫ ω, partialSum X m ω ^ 2 ∂P) / (m : ℝ) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar_scale : Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      Var[partialSum X n; P] * (a / (n : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ partialSum X n ω * a / (n : ℝ)) =
        fun ω ↦ partialSum X n ω * (a / (n : ℝ)) := by ext ω; ring
    rw [heq, variance_mul_const]
  rw [hvar_scale, h.variance_partialSum_of_initMem hm hmn]
  field_simp [hm0, hn0]; ring

/-- Rescaled variance identity for `initMem m` expressed directly in terms of a full-memory
delayed ERW `(X₀, P₀)` with the same `(p, q, r)`. -/
private lemma variance_partialSum_mul_div_eq_fullMem
    {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
    {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {ℱ : Filtration ℕ mΩ} {ℱ₀ : Filtration ℕ mΩ₀}
    {X : ℕ → Ω → ℝ} {X₀ : ℕ → Ω₀ → ℝ} {p q r a : ℝ} {m n : ℕ}
    (h : IsDelayedERWWithMemory p q r (initMem m) ℱ X P)
    (h₀ : IsDelayedERWWithMemory p q r fullMem ℱ₀ X₀ P₀)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    Var[fun ω ↦ partialSum X n ω * a / (n : ℝ); P] =
      ((p - q) + (1 + q - p) * ((m : ℝ) / (n : ℝ))) ^ 2 *
        ((a / (m : ℝ)) ^ 2 * Var[partialSum X₀ m; P₀]) +
      (a ^ 2 / (n : ℝ)) * (1 - (m : ℝ) / (n : ℝ)) *
        ((p + q) * ((∫ ω, nonZeroCount X₀ m ω ∂P₀) / (m : ℝ)) -
          (p - q) ^ 2 * ((∫ ω, partialSum X₀ m ω ^ 2 ∂P₀) / (m : ℝ) ^ 2)) := by
  rw [variance_partialSum_mul_div_of_initMem h hm hmn,
    variance_partialSum_eq_of_eq_mem h h₀ (fun k _ hk ↦ initMem_of_le hk.le),
    integral_nonZeroCount_eq_of_eq_mem h h₀ (fun k _ hk ↦ initMem_of_le hk.le),
    integral_partialSum_sq_eq_of_eq_mem h h₀ (fun k _ hk ↦ initMem_of_le hk.le)]

/-- First-moment asymptotic of `nonZeroCount` under full memory (`r < 1`):
`E[N_m^*] / m ^ (1 - r) → 1 / Γ(1 - r)`. -/
private lemma tendsto_integral_nonZeroCount_div_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p q r : ℝ}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r fullMem ℱ X P) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) ^ (1 - r))
      atTop (𝓝 (1 / Real.Gamma (1 - r))) := by
  have h1 := (tendsto_gamma_add_div_gamma_mul_rpow (1 - r)).div_const (Real.Gamma (1 - r))
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_nonZeroCount_fullMem h hr1 hm, show (m : ℝ) + 1 - r = (m : ℝ) + (1 - r) by ring]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne']

/-- Elementary bound `E[N_m^*] / m ≤ 1` for `1 ≤ m`. -/
private lemma integral_nonZeroCount_div_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {p q r : ℝ} {mem : ℕ → Finset ℕ}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, nonZeroCount X m ω ∂P) / (m : ℝ) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hall : ∀ᵐ ω ∂P, ∀ k < m, |X k ω| ≤ 1 := by
    have hball : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range m, |X k ω| ≤ 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
    filter_upwards [hball] with ω hω k hk
    exact hω k (Finset.mem_range.mpr hk)
  have hae_le : nonZeroCount X m ≤ᵐ[P] fun _ ↦ (m : ℝ) := by
    filter_upwards [hall] with ω hω
    exact nonZeroCount_le X m ω hω
  have hint_le : ∫ ω, nonZeroCount X m ω ∂P ≤ (m : ℝ) := by
    calc ∫ ω, nonZeroCount X m ω ∂P
        ≤ ∫ _ω, (m : ℝ) ∂P :=
          integral_mono_ae (h.integrable_nonZeroCount m) (integrable_const _) hae_le
      _ = (m : ℝ) := by simp
  exact (div_le_one hm_pos).mpr hint_le

/-- Elementary bound `E[S_m^2] / m^2 ≤ 1` for `1 ≤ m`. -/
private lemma integral_partialSum_sq_div_sq_le_one_del {Ω : Type*} {mΩ : MeasurableSpace Ω}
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

/-- Chebyshev / Markov bound: `L²` convergence to `0` across varying probability spaces implies
convergence in measure to `0`. -/
private lemma tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → ℝ}
    (hW_meas : ∀ n, Measurable (W n))
    (hW_lp : ∀ n, MemLp (W n) 2 (P n))
    (hL2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖W n ω‖}) atTop (𝓝 0) := by
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hL2.div_const (ε ^ 2))
  let s : Set (Ω n) := {ω | ε ≤ ‖W n ω‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const (hW_meas n).norm
  have hmul : ε ^ 2 * (P n).real s ≤ ∫ ω, W n ω ^ 2 ∂P n := by
    have h1 : ε ^ 2 * (P n).real s = ∫ _ω in s, ε ^ 2 ∂P n := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ω in s, ε ^ 2 ∂P n ≤ ∫ ω in s, W n ω ^ 2 ∂P n := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top (P n) s))
        (hW_lp n).integrable_sq.integrableOn hs fun ω hω ↦ ?_
      have habs : ε ≤ |W n ω| := by simpa [s, Real.norm_eq_abs] using hω
      rw [← sq_abs (W n ω)]
      nlinarith [abs_nonneg (W n ω)]
    have h3 : ∫ ω in s, W n ω ^ 2 ∂P n ≤ ∫ ω, W n ω ^ 2 ∂P n :=
      setIntegral_le_integral (hW_lp n).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith
  exact (le_div_iff₀ hε2).mpr (by linarith)

/-- Distributional convergence transfer: if `A n` has the same law under `P n` as `B n` under `P'`
and `B n → Z` almost everywhere under `P'`, then `A n → Z` in distribution. -/
private lemma tendstoInDistribution_of_identDistrib_ae
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {A : (n : ℕ) → Ω n → ℝ} {B : ℕ → Ω' → ℝ} {Z : Ω' → ℝ}
    (hid : ∀ n, IdentDistrib (A n) (B n) (P n) P')
    (hZ : AEMeasurable Z P')
    (hae : ∀ᵐ ω' ∂P', Tendsto (fun n ↦ B n ω') atTop (𝓝 (Z ω'))) :
    TendstoInDistribution A atTop Z P P' := by
  have hB : TendstoInDistribution B atTop Z (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hid n).aemeasurable_snd) hZ hae
  refine ⟨fun n ↦ (hid n).aemeasurable_fst, hZ, ?_⟩
  refine hB.tendsto.congr fun n ↦ ?_
  exact Subtype.ext (hid n).map_eq.symm

/-- Extract valid parameters `(p, q, r)` and a canonical full-memory delayed ERW from an
eventually-delayed-ERW triangular array. -/
private lemma exists_fullMem_of_eventually
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {p q r : ℝ} {m : ℕ → ℕ}
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (ℱ₀ : Filtration ℕ mΩ₀) (X₀ : ℕ → Ω₀ → ℝ),
      IsDelayedERWWithMemory p q r fullMem ℱ₀ X₀ P₀ := by
  obtain ⟨_, h0⟩ := hX.exists
  exact exists_isDelayedERWWithMemory p q r h0.hp h0.hq h0.hr h0.hpqr
    fullMem (fun _ _ ↦ fullMem_subset_range _) (fun _ hk ↦ fullMem_nonempty hk)

end Helpers

/-! ## Section 2: Proposition 4.1 and Remark 4.1 -/

section Proposition41

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p q r : ℝ} {m : ℕ → ℕ}

/-- Shared mean-limit transfer from an eventually valid delayed ERW linear identity and a
full-memory mean limit. -/
private lemma tendsto_delayed_mean_of_id
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ℱ₀ : Filtration ℕ mΩ₀} {X₀ : ℕ → Ω₀ → ℝ}
    {p q r L : ℝ} {m : ℕ → ℕ} {a b : ℕ → ℝ}
    (h₀ : IsDelayedERWWithMemory p q r fullMem ℱ₀ X₀ P₀)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (hid : ∀ᶠ n in atTop,
      a n = (p - q) * (∫ ω, partialSum (X n) (m n) ω / b (m n) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / b (m n) ∂P n))
    (hmean0 : Tendsto (fun k : ℕ ↦ (∫ ω, partialSum X₀ k ω ∂P₀) / b k) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 ((p - q) * L)) := by
  have hcoeff : Tendsto (fun n : ℕ ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 + q - p)))
  refine (hcoeff.mul (hmean0.comp hm_top)).congr' ?_
  filter_upwards [hid, hX] with n hn hXn
  rw [hn, integral_div,
    integral_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
  dsimp only [Function.comp_apply]; ring

/-- **Proposition 4.1(a), mean**: for `p - q < 1 / 2` and `q < 1`,
`E[S_n √(m n) / n] = (p - q) E[S_{m n} / √(m n)] + (1 + q - p) (m n / n) E[S_{m n} / √(m n)] → 0`.
-/
theorem proposition_4_1_a_mean
    (hpq : p - q < 1 / 2) (hq1 : q < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n =
        (p - q) * (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ) ∂P n =
        (p - q) * (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt (m n : ℝ) ∂P n) := by
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [integral_partialSum_mul_div_of_initMem hXn hmp hml, integral_div]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : Real.sqrt (m n : ℝ) / (m n : ℝ) = (Real.sqrt (m n : ℝ))⁻¹ := by
      have hne : Real.sqrt (m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos').ne'
      rw [div_eq_iff hm_pos'.ne', inv_mul_eq_div, eq_div_iff hne, Real.mul_self_sqrt hm_pos'.le]
    rw [hsq, inv_mul_eq_div]; ring
  have hmean0 : Tendsto (fun k : ℕ ↦ (∫ ω, partialSum X₀ k ω ∂P₀) / Real.sqrt (k : ℝ))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((p - q) - 1 / 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 / 2 - (p - q))).comp
        tendsto_natCast_atTop_atTop).congr fun k ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hprod : Tendsto (fun k : ℕ ↦
        ((p - q) / Real.Gamma (1 + (p - q))) *
          (Real.Gamma ((k : ℝ) + (p - q)) / (Real.Gamma (k : ℝ) * (k : ℝ) ^ (p - q))) *
          (k : ℝ) ^ ((p - q) - 1 / 2)) atTop (𝓝 0) := by
      simpa using (((tendsto_gamma_add_div_gamma_mul_rpow (p - q)).const_mul _).mul hpow)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (k : ℝ) ^ ((p - q) - 1 / 2) = (k : ℝ) ^ (p - q) / Real.sqrt (k : ℝ) := by
      rw [Real.rpow_sub hk_pos, Real.sqrt_eq_rpow]
    rw [integral_partialSum_fullMem h₀ hq1 hk, hsub]
    field_simp [(Real.rpow_pos_of_pos hk_pos _).ne']
  exact ⟨hid, by simpa using tendsto_delayed_mean_of_id h₀ hm_top hm_ratio hX hid hmean0⟩

/-- **Proposition 4.1(b), mean**: for `p - q = 1 / 2`, exact identity and convergence to `0` of
`E[S_n √(m n / log (m n)) / n]`. -/
theorem proposition_4_1_b_mean
    (hpq : p - q = 1 / 2)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n =
        (p - q) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦
        ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n)
      atTop (𝓝 0) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hq1 : q < 1 := by linarith [h₀.hp, h₀.hr, h₀.hpqr]
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * Real.sqrt ((m n : ℝ) / Real.log (m n : ℝ)) / (n : ℝ) ∂P n =
        (p - q) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / Real.sqrt ((m n : ℝ) * Real.log (m n : ℝ)) ∂P n) := by
    filter_upwards [hm2, hm_le, hX] with n hm2n hml hXn
    rw [integral_partialSum_mul_div_of_initMem hXn (by omega) hml, integral_div]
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
    rw [hsqrt_eq, inv_mul_eq_div]; ring
  have hmean0 : Tendsto (fun k : ℕ ↦
      (∫ ω, partialSum X₀ k ω ∂P₀) / Real.sqrt ((k : ℝ) * Real.log (k : ℝ))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k : ℕ ↦ (∫ ω, partialSum X₀ k ω ∂P₀) / Real.sqrt (k : ℝ))
        atTop (𝓝 ((p - q) / Real.Gamma (1 + (p - q)))) := by
      have h1 := (tendsto_gamma_add_div_gamma_mul_rpow (p - q)).const_mul
        ((p - q) / Real.Gamma (1 + (p - q)))
      rw [mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [integral_partialSum_fullMem h₀ hq1 hk, hpq, ← Real.sqrt_eq_rpow]; ring
    have hden : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ))) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) ((max b 0) ^ 2)
        exact ⟨N, fun k hk ↦ (le_max_left b 0).trans
          ((Real.le_sqrt (le_max_right b 0) (by positivity)).mpr (hN k hk))⟩
    refine (hnum.div_atTop hden).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.sqrt_mul hk_pos.le, div_div]
  exact ⟨hid, by simpa using tendsto_delayed_mean_of_id h₀ hm_top hm_ratio hX hid hmean0⟩

/-- **Proposition 4.1(c), mean** (generalized to the full supercritical regime `3 * q < p`, which
includes all `1 / 2 < p - q`): exact identity and convergence to
`(p - q) * ((p - q) / Γ(1 + (p - q)))`. -/
theorem proposition_4_1_c_mean
    (hsup : 3 * q < p)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ) ∂P n =
        (p - q) * (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q) ∂P n)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ) ∂P n)
      atTop (𝓝 ((p - q) * ((p - q) / Real.Gamma (1 + (p - q))))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hid : ∀ᶠ n in atTop,
      ∫ ω, partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ) ∂P n =
        (p - q) * (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q) ∂P n) +
        (1 + q - p) * ((m n : ℝ) / (n : ℝ)) *
          (∫ ω, partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q) ∂P n) := by
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    rw [integral_partialSum_mul_div_of_initMem hXn hmp hml, integral_div]
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow : (m n : ℝ) ^ (1 + q - p) / (m n : ℝ) = ((m n : ℝ) ^ (p - q))⁻¹ := by
      rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
      congr 1; ring
    rw [hrpow, inv_mul_eq_div]; ring
  exact ⟨hid, tendsto_delayed_mean_of_id h₀ hm_top hm_ratio hX hid
    (tendsto_integral_partialSum_div_supercrit h₀ hsup)⟩

/-- **Proposition 4.1(a), repaired variance** in the true subcritical regime `p < 3 * q`
(`q < 1`, `r < 1`):
`Var[S_n * (m n) ^ ((1 + r) / 2) / n] → (p - q) ^ 2 * (p + q) / ((3 * q - p) * Γ(p + q))`. -/
theorem proposition_4_1_a_var_repaired
    (hsub : p < 3 * q) (hq1 : q < 1) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) / (n : ℝ); P n])
      atTop (𝓝 ((p - q) ^ 2 * (p + q) / ((3 * q - p) * Real.Gamma (p + q)))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hcoeff : Tendsto (fun n : ℕ ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 + q - p)))
  have hvar0 := (tendsto_variance_partialSum_div_rpow_subcrit h₀ hsub hq1 hr1).comp hm_top
  have hsq0 := (tendsto_integral_partialSum_sq_div_rpow_subcrit h₀ hsub hq1 hr1).comp hm_top
  have hN0 := (tendsto_integral_nonZeroCount_div_rpow h₀ hr1).comp hm_top
  have hterm1 : Tendsto (fun n : ℕ ↦
      ((p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))) ^ 2 *
        (Var[partialSum X₀ (m n); P₀] / (m n : ℝ) ^ (1 - r)))
      atTop (𝓝 ((p - q) ^ 2 * (p + q) / ((3 * q - p) * Real.Gamma (p + q)))) := by
    have h1 := (hcoeff.pow 2).mul hvar0
    rwa [← mul_div_assoc] at h1
  have hinv_m : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
        ((p + q) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)) -
          (p - q) ^ 2 *
            (((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ (1 - r)) * ((m n : ℝ))⁻¹)))
      atTop (𝓝 0) := by
    have hinner := (hN0.const_mul (p + q)).sub ((hsq0.mul hinv_m).const_mul ((p - q) ^ 2))
    simpa using (hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)).mul hinner
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
  rw [variance_partialSum_mul_div_eq_fullMem hXn h₀ hmp hml]
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
  have hr_eq : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := by
    rw [eq_div_iff h1r_ne, ← Real.rpow_add hm_pos']; simp
  have hsq_a : ((m n : ℝ) ^ ((1 + r) / 2)) ^ 2 = (m n : ℝ) * (m n : ℝ) ^ r := by
    rw [← Real.rpow_mul_natCast hm_pos'.le, mul_comm (m n : ℝ), ← Real.rpow_add_one hm_pos'.ne']
    congr 1; push_cast; ring
  rw [div_pow, hsq_a, hr_eq]
  field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]

/-- **Vanishing of the unrepaired Proposition 4.1(a) variance scaling**: whenever `0 < r < 1` and
`p - q < 1 / 2`, `Var[S_n * √(m n) / n] → 0`. -/
theorem proposition_4_1_a_var_unrepaired_zero
    (hr0 : 0 < r) (hr1 : r < 1) (hpq : p - q < 1 / 2)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω * Real.sqrt (m n : ℝ) / (n : ℝ); P n])
      atTop (𝓝 0) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hq1 : q < 1 := by linarith [h₀.hp, h₀.hpqr]
  have hsq_div_m : Tendsto (fun k : ℕ ↦ (∫ ω, partialSum X₀ k ω ^ 2 ∂P₀) / (k : ℝ))
      atTop (𝓝 0) := by
    rcases lt_trichotomy p (3 * q) with hlt | heq | hgt
    · have h1 := tendsto_integral_partialSum_sq_div_rpow_subcrit h₀ hlt hq1 hr1
      have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-r)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hr0).comp tendsto_natCast_atTop_atTop
      have hprod := h1.mul hpow
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrp : (k : ℝ) ^ (1 - r) * (k : ℝ) ^ r = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; simp
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, div_div, hrp]
    · have h1 := tendsto_integral_partialSum_sq_div_crit h₀ heq hr1
      have hlog : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / (k : ℝ) ^ r) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop hr0).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hprod := h1.mul hlog
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      have hrp : (k : ℝ) ^ (1 - r) * (k : ℝ) ^ r = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; simp
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', hlog_pos.ne', hk_pos.ne']
      rw [mul_assoc, hrp]
    · have h1 := tendsto_integral_partialSum_sq_div_supercrit h₀ hgt hr1
      have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (2 * (p - q) - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - 2 * (p - q))).comp
          tendsto_natCast_atTop_atTop).congr fun k ↦ by
            dsimp only [Function.comp_apply]; congr 1; ring
      have hprod := h1.mul hpow
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_sub hk_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hk_pos _).ne', hk_pos.ne']
  have hvar_div_m : Tendsto (fun k : ℕ ↦ Var[partialSum X₀ k; P₀] / (k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg k))
      ?_ hsq_div_m
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [variance_eq_sub (h₀.memLp_partialSum k 2)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hk_pos.le
  have hcoeff : Tendsto (fun n : ℕ ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 + q - p)))
  have hterm1 : Tendsto (fun n : ℕ ↦
      ((p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))) ^ 2 *
        (Var[partialSum X₀ (m n); P₀] / (m n : ℝ))) atTop (𝓝 0) := by
    simpa using (hcoeff.pow 2).mul (hvar_div_m.comp hm_top)
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
        ((p + q) * ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ)) -
          (p - q) ^ 2 * ((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)
    have hupper : Tendsto (fun n : ℕ ↦
        ‖((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ))‖ * (2 : ℝ)) atTop (𝓝 0) := by
      simpa using hzero.norm.mul_const (2 : ℝ)
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hm_pos] with n hmp
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hN0 : 0 ≤ (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) :=
      div_nonneg (integral_nonneg fun ω ↦ nonZeroCount_nonneg X₀ (m n) ω) (Nat.cast_nonneg _)
    have hN1 : (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ≤ 1 :=
      integral_nonZeroCount_div_le_one h₀ hmp
    have hS0 : 0 ≤ (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 :=
      div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hS1 : (∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2 ≤ 1 :=
      integral_partialSum_sq_div_sq_le_one_del h₀ hmp
    have hpq1 : p + q ≤ 1 := by linarith [h₀.hr, h₀.hpqr]
    have hdiff2 : (p - q) ^ 2 ≤ 1 := by nlinarith [h₀.hp, h₀.hq]
    rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [h₀.hp, h₀.hq]
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
  rw [variance_partialSum_mul_div_eq_fullMem hXn h₀ hmp hml]
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_pow, Real.sq_sqrt hm_pos'.le]
  field_simp [hm_pos'.ne']

/-- **Proposition 4.1(b), repaired variance** at the true critical boundary `p = 3 * q` (`r < 1`):
`Var[S_n * (m n) ^ ((1 + r) / 2) / (n * √(log (m n)))] → (p - q) ^ 2 * (1 - r) / Γ(1 - r)`. -/
theorem proposition_4_1_b_var_repaired
    (hcrit : p = 3 * q) (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
          ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ))); P n])
      atTop (𝓝 ((p - q) ^ 2 * (1 - r) / Real.Gamma (1 - r))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hm2 : ∀ᶠ n in atTop, 2 ≤ m n := hm_top.eventually (eventually_ge_atTop 2)
  have hcoeff : Tendsto (fun n : ℕ ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 + q - p)))
  have hvar0 := (tendsto_variance_partialSum_div_crit h₀ hcrit hr1).comp hm_top
  have hsq0 := (tendsto_integral_partialSum_sq_div_crit h₀ hcrit hr1).comp hm_top
  have hN0 := (tendsto_integral_nonZeroCount_div_rpow h₀ hr1).comp hm_top
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (m n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hinv_m : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hterm1 : Tendsto (fun n : ℕ ↦
      ((p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))) ^ 2 *
        (Var[partialSum X₀ (m n); P₀] / ((m n : ℝ) ^ (1 - r) * Real.log (m n : ℝ))))
      atTop (𝓝 ((p - q) ^ 2 * (1 - r) / Real.Gamma (1 - r))) := by
    have h1 := (hcoeff.pow 2).mul hvar0
    rwa [← mul_div_assoc] at h1
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
        ((p + q) * (((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)) /
            Real.log (m n : ℝ)) -
          (p - q) ^ 2 *
            (((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) /
              ((m n : ℝ) ^ (1 - r) * Real.log (m n : ℝ))) * ((m n : ℝ))⁻¹)))
      atTop (𝓝 0) := by
    have hN_log : Tendsto (fun n : ℕ ↦
        ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)) / Real.log (m n : ℝ))
        atTop (𝓝 0) := hN0.div_atTop hlog_top
    have hinner := (hN_log.const_mul (p + q)).sub ((hsq0.mul hinv_m).const_mul ((p - q) ^ 2))
    simpa using (hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)).mul hinner
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hm2, hm_le, hX] with n hm2n hml hXn
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (m n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m n))
  have hfn_eq : (fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ ((1 + r) / 2) /
        ((n : ℝ) * Real.sqrt (Real.log (m n : ℝ)))) =
      fun ω ↦ partialSum (X n) n ω *
        ((m n : ℝ) ^ ((1 + r) / 2) / Real.sqrt (Real.log (m n : ℝ))) / (n : ℝ) := by
    ext ω; ring
  rw [hfn_eq, variance_partialSum_mul_div_eq_fullMem hXn h₀ (by omega) hml]
  have hsq_a : ((m n : ℝ) ^ ((1 + r) / 2)) ^ 2 = (m n : ℝ) * (m n : ℝ) ^ r := by
    rw [← Real.rpow_mul_natCast hm_pos'.le, mul_comm (m n : ℝ), ← Real.rpow_add_one hm_pos'.ne']
    congr 1; push_cast; ring
  have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
  have hr_eq : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := by
    rw [eq_div_iff h1r_ne, ← Real.rpow_add hm_pos']; simp
  rw [div_pow, div_pow, hsq_a, Real.sq_sqrt hlog_pos.le, hr_eq]
  field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne, hlog_pos.ne']

/-- **Proposition 4.1(c), repaired variance** in the full supercritical regime `3 * q < p`
(`r < 1`, covering all `1 / 2 < p - q`):
`Var[S_n * (m n) ^ (1 + q - p) / n] → (p - q)^2 * Var(L)`. -/
theorem proposition_4_1_c_var_repaired
    (hsup : 3 * q < p) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ); P n])
      atTop (𝓝 ((p - q) ^ 2 *
        ((p + q) / ((p - 3 * q) * Real.Gamma (2 * (p - q))) -
          (p - q) ^ 2 / Real.Gamma (1 + (p - q)) ^ 2))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hcoeff : Tendsto (fun n : ℕ ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ)))
      atTop (𝓝 (p - q)) := by
    simpa using (tendsto_const_nhds.add (hm_ratio.const_mul (1 + q - p)))
  have hvar0 := (tendsto_variance_partialSum_div_supercrit h₀ hsup hr1).comp hm_top
  have hsq0 := (tendsto_integral_partialSum_sq_div_supercrit h₀ hsup hr1).comp hm_top
  have hN0 := (tendsto_integral_nonZeroCount_div_rpow h₀ hr1).comp hm_top
  have hterm1 := (hcoeff.pow 2).mul hvar0
  have hinv_m : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 * q - p)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p - 3 * q)).comp
      (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; congr 1; ring
  have hterm2 : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
        ((p + q) * (((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)) *
            (m n : ℝ) ^ (3 * q - p)) -
          (p - q) ^ 2 *
            (((∫ ω, partialSum X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ (2 * (p - q))) *
              ((m n : ℝ))⁻¹)))
      atTop (𝓝 0) := by
    have hinner := ((hN0.mul hpow_neg).const_mul (p + q)).sub
      ((hsq0.mul hinv_m).const_mul ((p - q) ^ 2))
    simpa using (hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)).mul hinner
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
  dsimp only [Function.comp_apply]
  rw [variance_partialSum_mul_div_eq_fullMem hXn h₀ hmp hml]
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pq_ne : (m n : ℝ) ^ (2 * (p - q)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
  have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
  have hsq_a : ((m n : ℝ) ^ (1 + q - p)) ^ 2 = (m n : ℝ) ^ 2 / (m n : ℝ) ^ (2 * (p - q)) := by
    rw [← Real.rpow_mul_natCast hm_pos'.le, eq_div_iff h2pq_ne, ← Real.rpow_add hm_pos',
      ← Real.rpow_two]
    congr 1; push_cast; ring
  have hN_pow : (m n : ℝ) ^ (3 * q - p) =
      (m n : ℝ) ^ (1 - r) / (m n : ℝ) ^ (2 * (p - q)) := by
    rw [eq_div_iff h2pq_ne, ← Real.rpow_add hm_pos']
    congr 1; linarith [h₀.hpqr]
  rw [div_pow, hsq_a, hN_pow]
  field_simp [hm_pos'.ne', hn_pos'.ne', h2pq_ne, h1r_ne]

/-- **Remark 4.1, repaired**: when `p = q` (`r < 1`),
`Var[S_n * (m n) ^ (r / 2) / √n] → (1 - r) / Γ(1 - r)`. -/
theorem remark_4_1_repaired
    (hpq_eq : p = q) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦
        Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ); P n])
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hsub : p < 3 * q := by linarith [h₀.hp, h₀.hq, h₀.hpqr]
  have hq1 : q < 1 := by linarith [h₀.hp, h₀.hr, h₀.hpqr]
  have hpq1r : p + q = 1 - r := by linarith [h₀.hpqr]
  have hvar0 := (tendsto_variance_partialSum_div_rpow_subcrit h₀ hsub hq1 hr1).comp hm_top
  have hN0 := (tendsto_integral_nonZeroCount_div_rpow h₀ hr1).comp hm_top
  have hterm1 : Tendsto (fun n : ℕ ↦
      ((m n : ℝ) / (n : ℝ)) * (Var[partialSum X₀ (m n); P₀] / (m n : ℝ) ^ (1 - r)))
      atTop (𝓝 0) := by
    simpa using hm_ratio.mul hvar0
  have hterm2 : Tendsto (fun n : ℕ ↦
      (1 - (m n : ℝ) / (n : ℝ)) * (1 - r) *
        ((∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)))
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio).mul_const (1 - r)).mul hN0
    simpa [div_eq_mul_inv] using h1
  have hsum := hterm1.add hterm2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvar_scale : Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ);
        P n] =
      Var[partialSum (X n) n; P n] * ((m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) =
        fun ω ↦ partialSum (X n) n ω * ((m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) := by ext ω; ring
    rw [heq, variance_mul_const]
  rw [hvar_scale, hXn.variance_partialSum_of_initMem hmp hml,
    variance_partialSum_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
    integral_nonZeroCount_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
    hpq_eq, sub_self, mul_zero, zero_add, sub_zero, mul_one,
    div_self hm_pos'.ne', one_pow, one_mul, zero_pow two_ne_zero, zero_mul, zero_div, sub_zero,
    show q + q = 1 - r by linarith [hpq1r, hpq_eq]]
  have hsq_mr : ((m n : ℝ) ^ (r / 2)) ^ 2 = (m n : ℝ) ^ r := by
    rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
  have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
  have hr_eq : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := by
    rw [eq_div_iff h1r_ne, ← Real.rpow_add hm_pos']; simp
  rw [div_pow, hsq_mr, Real.sq_sqrt hn_pos'.le, hr_eq]
  field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]

/-- **Remark 4.1, unrepaired scaling vanishes for `0 < r < 1`**: when `p = q` and `0 < r < 1`,
`Var[S_n / √n] → 0`. -/
theorem remark_4_1_unrepaired_zero
    (hpq_eq : p = q) (hr0 : 0 < r) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n])
      atTop (𝓝 0) := by
  have h1 := remark_4_1_repaired hpq_eq hr1 hm_pos hm_le hm_top hm_ratio hX
  have hpow : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (-r)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr0).comp (tendsto_natCast_atTop_atTop.comp hm_top)
  have hprod := h1.mul hpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_pos, hm_le] with n hmp hml
  have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv1 : Var[fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ); P n] =
      Var[partialSum (X n) n; P n] * ((m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) ^ 2 := by
    have heq : (fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) =
        fun ω ↦ partialSum (X n) n ω * ((m n : ℝ) ^ (r / 2) / Real.sqrt (n : ℝ)) := by ext ω; ring
    rw [heq, variance_mul_const]
  have hv2 : Var[fun ω ↦ partialSum (X n) n ω / Real.sqrt (n : ℝ); P n] =
      Var[partialSum (X n) n; P n] * ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
    simpa only [div_eq_mul_inv] using
      variance_mul_const ((Real.sqrt (n : ℝ))⁻¹) (partialSum (X n) n) (P n)
  have hsq_mr : ((m n : ℝ) ^ (r / 2)) ^ 2 = (m n : ℝ) ^ r := by
    rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
  rw [hv1, hv2, div_pow, inv_pow, hsq_mr, Real.rpow_neg hm_pos'.le]
  field_simp [(Real.rpow_pos_of_pos hm_pos' r).ne']

end Proposition41

/-! ## Section 3: Theorem 4.1(c) (Supercritical Limit Distribution) -/

section Theorem41c

/-- **Theorem 4.1(c)** (generalized to the full supercritical regime `3 * q < p`, `r < 1`, which
includes all `1 / 2 < p - q`): for any full-memory delayed ERW `(X', P')` with superdiffusive limit
`L' = superdiffusiveLimit p q r ℱ' X' P'`,
`S_n * (m n) ^ (1 + q - p) / n → (p - q) * L'` in distribution. -/
theorem theorem_4_1_c
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → ℝ}
    {p q r : ℝ} {m : ℕ → ℕ}
    (hsup : 3 * q < p) (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h' : IsDelayedERWWithMemory p q r fullMem ℱ' X' P') :
    TendstoInDistribution
      (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ))
      atTop
      (fun ω' ↦ (p - q) * superdiffusiveLimit p q r ℱ' X' P' ω')
      P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ by
    have hne := (hX n).mem_nonempty 1 le_rfl
    rw [initMem_def] at hne
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_range] at hj
    omega
  let c : ℕ → ℝ := fun n ↦ (p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ (p - q) * (partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q))
  let A' : ℕ → Ω' → ℝ :=
    fun n ω' ↦ (p - q) * (partialSum X' (m n) ω' / (m n : ℝ) ^ (p - q))
  let W₁ : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ ((1 + q - p) * ((m n : ℝ) / (n : ℝ))) *
      (partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q))
  let W₂ : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ) -
      c n * (partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q))
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ W₁ n ω + W₂ n ω
  have hdecomp : (fun n ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ)) =
      fun n ω ↦ A n ω + W n ω := by
    funext n ω; dsimp only [A, W, W₁, W₂, c]; ring
  have hA_dist : TendstoInDistribution A atTop
      (fun ω' ↦ (p - q) * superdiffusiveLimit p q r ℱ' X' P' ω') P P' := by
    refine tendstoInDistribution_of_identDistrib_ae (B := A') ?_
      (((memLp_superdiffusiveLimit h' hsup hr1).aestronglyMeasurable.aemeasurable).const_mul _) ?_
    · intro n
      exact (identDistrib_partialSum_of_eq_mem (hX n) h'
        (fun k _ hk ↦ initMem_of_le hk.le)).comp
        ((measurable_id.div_const ((m n : ℝ) ^ (p - q))).const_mul (p - q))
    · filter_upwards [ae_tendsto_superdiffusiveLimit h' hsup hr1] with ω' hω'
      exact (hω'.comp hm_top).const_mul (p - q)
  have hW₁_L2 : Tendsto (fun n ↦ ∫ ω, W₁ n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hsq0 := (tendsto_integral_partialSum_sq_div_supercrit h' hsup hr1).comp hm_top
    have hpref : Tendsto (fun n : ℕ ↦ ((1 + q - p) * ((m n : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 0) := by
      simpa using (hm_ratio.const_mul (1 + q - p)).pow 2
    have hprod := hpref.mul hsq0
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards with n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm_pos n; omega)
    have hpow : ((m n : ℝ) ^ (p - q)) ^ 2 = (m n : ℝ) ^ (2 * (p - q)) := by
      rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
    have heq : (fun ω ↦ W₁ n ω ^ 2) = fun ω ↦
        (((1 + q - p) * ((m n : ℝ) / (n : ℝ))) ^ 2 / (m n : ℝ) ^ (2 * (p - q))) *
          partialSum (X n) (m n) ω ^ 2 := by
      ext ω; dsimp only [W₁]; rw [mul_pow, div_pow, hpow]; ring
    rw [heq, integral_const_mul,
      integral_partialSum_sq_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]; ring
  have hW₂_L2 : Tendsto (fun n ↦ ∫ ω, W₂ n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hsq0 := (tendsto_integral_partialSum_sq_div_supercrit h' hsup hr1).comp hm_top
    have hN0 := (tendsto_integral_nonZeroCount_div_rpow h' hr1).comp hm_top
    have hinv_m : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    have hpow_neg : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (3 * q - p)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < p - 3 * q)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hlim : Tendsto (fun n : ℕ ↦
        ((m n : ℝ) / (n : ℝ)) * (1 - (m n : ℝ) / (n : ℝ)) *
          ((p + q) * (((∫ ω, nonZeroCount X' (m n) ω ∂P') / (m n : ℝ) ^ (1 - r)) *
              (m n : ℝ) ^ (3 * q - p)) -
            (p - q) ^ 2 *
              (((∫ ω, partialSum X' (m n) ω ^ 2 ∂P') / (m n : ℝ) ^ (2 * (p - q))) *
                ((m n : ℝ))⁻¹)))
        atTop (𝓝 0) := by
      have hinner := ((hN0.mul hpow_neg).const_mul (p + q)).sub
        ((hsq0.mul hinv_m).const_mul ((p - q) ^ 2))
      simpa using (hm_ratio.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)).mul hinner
    refine hlim.congr' ?_
    filter_upwards [hm_le] with n hml
    have hmp : 1 ≤ m n := hm_pos n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2pq_ne : (m n : ℝ) ^ (2 * (p - q)) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have hrpow_div : (m n : ℝ) ^ (1 + q - p) / (m n : ℝ) = ((m n : ℝ) ^ (p - q))⁻¹ := by
      rw [← Real.rpow_neg hm_pos'.le, div_eq_iff hm_pos'.ne', ← Real.rpow_add_one hm_pos'.ne']
      congr 1; ring
    have hW2_eq : (fun ω ↦ W₂ n ω ^ 2) = fun ω ↦
        ((m n : ℝ) ^ (1 + q - p) / (n : ℝ)) ^ 2 *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) ^ 2 := by
      ext ω
      have hlin : W₂ n ω = ((m n : ℝ) ^ (1 + q - p) / (n : ℝ)) *
          (partialSum (X n) n ω -
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) *
              partialSum (X n) (m n) ω) := by
        dsimp only [W₂, c]
        have hstep : ((m n : ℝ) ^ (1 + q - p) / (n : ℝ)) *
            (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
            ((p - q) + (1 + q - p) * ((m n : ℝ) / (n : ℝ))) / (m n : ℝ) ^ (p - q) := by
          have hmul : (m n : ℝ) ^ (1 + q - p) / (n : ℝ) *
              (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (m n : ℝ)) =
              ((m n : ℝ) ^ (1 + q - p) / (m n : ℝ)) *
                (((n : ℝ) * (p - q) + (m n : ℝ) * (1 - (p - q))) / (n : ℝ)) := by ring
          rw [hmul, hrpow_div, inv_mul_eq_div]
          field_simp [hn_pos'.ne']; ring
        rw [mul_sub, ← mul_assoc, hstep]; ring
      rw [hlin, mul_pow]
    rw [hW2_eq, integral_const_mul,
      (hX n).integral_sub_condExp_partialSum_sq_of_initMem hmp hml,
      integral_nonZeroCount_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le),
      integral_partialSum_sq_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le)]
    have hsq_a : ((m n : ℝ) ^ (1 + q - p)) ^ 2 = (m n : ℝ) ^ 2 / (m n : ℝ) ^ (2 * (p - q)) := by
      rw [← Real.rpow_mul_natCast hm_pos'.le, eq_div_iff h2pq_ne, ← Real.rpow_add hm_pos',
        ← Real.rpow_two]
      congr 1; push_cast; ring
    have hN_pow : (m n : ℝ) ^ (3 * q - p) =
        (m n : ℝ) ^ (1 - r) / (m n : ℝ) ^ (2 * (p - q)) := by
      rw [eq_div_iff h2pq_ne, ← Real.rpow_add hm_pos']
      congr 1; linarith [h'.hpqr]
    rw [div_pow, hsq_a, hN_pow]
    field_simp [hm_pos'.ne', hn_pos'.ne', h2pq_ne, h1r_ne]
  have hW₁_lp : ∀ n, MemLp (W₁ n) 2 (P n) := fun n ↦ by
    have hdiv : MemLp (fun ω ↦ partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using ((hX n).memLp_partialSum (m n) 2).mul_const _
    exact hdiv.const_mul _
  have hW₂_lp : ∀ n, MemLp (W₂ n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ partialSum (X n) n ω * (m n : ℝ) ^ (1 + q - p) / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_partialSum n 2).mul_const _).mul_const _
    have h2 : MemLp (fun ω ↦ c n * (partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q))) 2 (P n) := by
      have hdiv : MemLp (fun ω ↦ partialSum (X n) (m n) ω / (m n : ℝ) ^ (p - q)) 2 (P n) := by
        simpa only [div_eq_mul_inv] using ((hX n).memLp_partialSum (m n) 2).mul_const _
      exact hdiv.const_mul _
    exact h1.sub h2
  have hW_lp : ∀ n, MemLp (W n) 2 (P n) := fun n ↦ (hW₁_lp n).add (hW₂_lp n)
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ by
    have hSm : Measurable (partialSum (X n) (m n)) :=
      ((hX n).stronglyMeasurable_partialSum (m n)).mono ((ℱ n).le (m n)) |>.measurable
    have hSn : Measurable (partialSum (X n) n) :=
      ((hX n).stronglyMeasurable_partialSum n).mono ((ℱ n).le n) |>.measurable
    exact ((hSm.div_const _).const_mul _).add
      (((hSn.mul_const _).div_const _).sub ((hSm.div_const _).const_mul _))
  have hW_L2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using (hW₁_L2.const_mul 2).add (hW₂_L2.const_mul 2))
    have hpt : ∀ ω, W n ω ^ 2 ≤ 2 * W₁ n ω ^ 2 + 2 * W₂ n ω ^ 2 := fun ω ↦ by
      dsimp only [W]; nlinarith [sq_nonneg (W₁ n ω - W₂ n ω)]
    calc ∫ ω, W n ω ^ 2 ∂P n
        ≤ ∫ ω, (2 * W₁ n ω ^ 2 + 2 * W₂ n ω ^ 2) ∂P n :=
          integral_mono (hW_lp n).integrable_sq
            (((hW₁_lp n).integrable_sq.const_mul 2).add ((hW₂_lp n).integrable_sq.const_mul 2)) hpt
      _ = 2 * (∫ ω, W₁ n ω ^ 2 ∂P n) + 2 * (∫ ω, W₂ n ω ^ 2 ∂P n) := by
          rw [integral_add ((hW₁_lp n).integrable_sq.const_mul 2)
            ((hW₂_lp n).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
  rw [hdecomp]
  exact hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hW_meas n).aemeasurable)
    (tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero hW_meas hW_lp hW_L2)

end Theorem41c

/-! ## Section 4: Section 4.2 (Nonzero Counts — Proposition 4.2 and Theorem 4.2) -/

section NonZeroSection42

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {X : (n : ℕ) → ℕ → Ω n → ℝ}
  {p q r : ℝ} {m : ℕ → ℕ}

/-- **Proposition 4.2, first moment**: for `0 < r < 1`, exact identity, quantitative
`O(m n / n + (m n)⁻¹)` asymptotic rate, and limit `(1 - r) / Γ(1 - r)` of
`E[N_n^* * (m n) ^ r / n]`. -/
theorem proposition_4_2_mean
    (hr0 : 0 < r) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    (∀ᶠ n in atTop,
      ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n =
        ((m n : ℝ) ^ r * Real.Gamma ((m n : ℝ) + 1 - r) /
          (Real.Gamma (1 - r) * Real.Gamma ((m n : ℝ) + 1))) *
          ((1 - r) + (m n : ℝ) * r / (n : ℝ))) ∧
    ((fun n : ℕ ↦ ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n -
        (1 - r) / Real.Gamma (1 - r))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹)) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n)
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hpq1r : p + q = 1 - r := by linarith [h₀.hpqr]
  have hid : ∀ᶠ n in atTop,
      ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n =
        ((m n : ℝ) ^ r * Real.Gamma ((m n : ℝ) + 1 - r) /
          (Real.Gamma (1 - r) * Real.Gamma ((m n : ℝ) + 1))) *
          ((1 - r) + (m n : ℝ) * r / (n : ℝ)) := by
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    have hm0 : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_div, integral_mul_const, hXn.integral_nonZeroCount_of_initMem hmp hml,
      integral_nonZeroCount_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le),
      integral_nonZeroCount_fullMem_eq_mul_div h₀ hr1 hmp, hpq1r,
      show (1 : ℝ) - (1 - r) = r by ring]
    field_simp [hm0, hn0]
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) ^ r * Real.Gamma ((k : ℝ) + 1 - r) / Real.Gamma ((k : ℝ) + 1)
  have hu_sub : (fun n : ℕ ↦ u (m n) - 1) =O[atTop] (fun n : ℕ ↦ ((m n : ℝ))⁻¹) :=
    (isBigO_rpow_mul_gamma_sub_one hr0 hr1).comp_tendsto hm_top
  have hu_lim : Tendsto (fun n : ℕ ↦ u (m n)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    have h0 := hu_sub.trans_tendsto hinv
    simpa using h0.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hle1 : (fun n : ℕ ↦ ((m n : ℝ))⁻¹) =O[atTop]
      (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have h1 : 0 ≤ (m n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ((m n : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2,
      abs_of_nonneg (add_nonneg h1 h2)]
    linarith
  have hle2 : (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have h1 : 0 ≤ (m n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ ((m n : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
      abs_of_nonneg (add_nonneg h1 h2)]
    linarith
  have hO1 : (fun n : ℕ ↦ ((1 - r) / Real.Gamma (1 - r)) * (u (m n) - 1))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹) :=
    (hu_sub.trans hle1).const_mul_left _
  have hO2 : (fun n : ℕ ↦ (r / Real.Gamma (1 - r)) * (u (m n) * ((m n : ℝ) / (n : ℝ))))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹) := by
    have hmul : (fun n : ℕ ↦ u (m n) * ((m n : ℝ) / (n : ℝ))) =O[atTop]
        (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
      simpa using (hu_lim.isBigO_one ℝ).mul (isBigO_refl (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop)
    exact (hmul.trans hle2).const_mul_left _
  have hbigO : (fun n : ℕ ↦ ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n -
      (1 - r) / Real.Gamma (1 - r))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + ((m n : ℝ))⁻¹) := by
    refine (hO1.add hO2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hid] with n hn
    rw [hn]; dsimp only [u]; ring
  have hlim : Tendsto (fun n : ℕ ↦ ∫ ω, nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) ∂P n)
      atTop (𝓝 ((1 - r) / Real.Gamma (1 - r))) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((m n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_top)
    have h0 := hbigO.trans_tendsto (by simpa using hm_ratio.add hinv)
    simpa using h0.add (tendsto_const_nhds (x := (1 - r) / Real.Gamma (1 - r)))
  exact ⟨hid, hbigO, hlim⟩

/-- **Proposition 4.2, second moment**: for `0 < r < 1`, exact `O(m n / n)` relation to the
full-memory second moment, repaired quantitative `O(m n / n + (m n) ^ (r - 1))` asymptotic rate,
and limit `(1 - r) ^ 2 / Γ(2 * (1 - r))`. -/
theorem proposition_4_2_second_moment
    (hr0 : 0 < r) (hr1 : r < 1)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n) (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ᶠ n in atTop, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n)) :
    ((fun n : ℕ ↦
        (∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n) -
        (1 - r) ^ 2 *
          (∫ ω, (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) ^ 2 ∂P n))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ))) ∧
    ((fun n : ℕ ↦
        (∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n) -
        (1 - r) ^ 2 * (1 / Real.Gamma (2 * (1 - r))))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + (m n : ℝ) ^ (r - 1))) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n)
      atTop (𝓝 ((1 - r) ^ 2 / Real.Gamma (2 * (1 - r)))) := by
  obtain ⟨Ω₀, mΩ₀, P₀, _, ℱ₀, X₀, h₀⟩ := exists_fullMem_of_eventually hX
  have hpq1r : p + q = 1 - r := by linarith [h₀.hpqr]
  let A : ℕ → ℝ := fun n ↦ (∫ ω, nonZeroCount X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ (2 * (1 - r))
  let B : ℕ → ℝ := fun n ↦ (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) ^ (1 - r)
  have hA_lim : Tendsto A atTop (𝓝 (1 / Real.Gamma (2 * (1 - r)))) :=
    (tendsto_integral_nonZeroCount_sq_div_rpow h₀ hr1).comp hm_top
  have hB_lim : Tendsto B atTop (𝓝 (1 / Real.Gamma (1 - r))) :=
    (tendsto_integral_nonZeroCount_div_rpow h₀ hr1).comp hm_top
  have h_inv_n : (fun n : ℕ ↦ ((n : ℝ))⁻¹) =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hm_pos] with n hmp
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr hmp
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn0),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn0), ← one_div]
    exact div_le_div_of_nonneg_right hm1 hn0
  have h_mr_div_n : (fun n : ℕ ↦ (m n : ℝ) ^ r / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [hm_pos] with n hmp
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr hmp
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmr_le : (m n : ℝ) ^ r ≤ (m n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 hr1.le
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn0),
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn0)]
    exact div_le_div_of_nonneg_right hmr_le hn0
  have hrel : (fun n : ℕ ↦
      (∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n) -
      (1 - r) ^ 2 *
        (∫ ω, (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) ^ 2 ∂P n))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
    have h1 : (fun n : ℕ ↦ A n * (2 * (1 - r) * r + r ^ 2 * ((m n : ℝ) / (n : ℝ))) *
        ((m n : ℝ) / (n : ℝ))) =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
      have hfac : Tendsto (fun n : ℕ ↦ A n * (2 * (1 - r) * r + r ^ 2 * ((m n : ℝ) / (n : ℝ))))
          atTop (𝓝 ((1 / Real.Gamma (2 * (1 - r))) * (2 * (1 - r) * r))) := by
        simpa using hA_lim.mul ((tendsto_const_nhds (x := 2 * (1 - r) * r)).add
          (hm_ratio.const_mul (r ^ 2)))
      simpa using (hfac.isBigO_one ℝ).mul (isBigO_refl (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop)
    have h2 : (fun n : ℕ ↦ A n * (1 - r) ^ 2 * (1 - (m n : ℝ) / (n : ℝ)) * ((n : ℝ))⁻¹)
        =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
      have hfac : Tendsto (fun n : ℕ ↦ A n * (1 - r) ^ 2 * (1 - (m n : ℝ) / (n : ℝ)))
          atTop (𝓝 ((1 / Real.Gamma (2 * (1 - r))) * (1 - r) ^ 2)) := by
        simpa using (hA_lim.mul_const ((1 - r) ^ 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio)
      simpa using (hfac.isBigO_one ℝ).mul h_inv_n
    have h3 : (fun n : ℕ ↦ (1 - r) * (1 - (m n : ℝ) / (n : ℝ)) * B n *
        ((m n : ℝ) ^ r / (n : ℝ))) =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) := by
      have hfac : Tendsto (fun n : ℕ ↦ (1 - r) * (1 - (m n : ℝ) / (n : ℝ)) * B n)
          atTop (𝓝 ((1 - r) * (1 / Real.Gamma (1 - r)))) := by
        simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio).const_mul (1 - r)).mul
          hB_lim
      simpa using (hfac.isBigO_one ℝ).mul h_mr_div_n
    refine ((h1.sub h2).add h3).congr' ?_ EventuallyEq.rfl
    filter_upwards [hm_pos, hm_le, hX] with n hmp hml hXn
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have hsq_int : ∫ ω, nonZeroCount (X n) n ω ^ 2 ∂P n =
        ((∫ ω, nonZeroCount X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2) *
          (((m n : ℝ) + ((n : ℝ) - (m n : ℝ)) * (1 - r)) ^ 2 -
            (1 - r) ^ 2 * ((n : ℝ) - (m n : ℝ))) +
        ((n : ℝ) - (m n : ℝ)) * (1 - r) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) := by
      rw [← integral_condExp ((ℱ n).le (m n)),
        integral_congr_ae (hXn.condExp_nonZeroCount_sq_of_initMem hmp hml), hpq1r]
      have hi1 : Integrable (fun ω ↦ (nonZeroCount (X n) (m n) ω / (m n : ℝ)) ^ 2 *
          (((m n : ℝ) + ((n : ℝ) - (m n : ℝ)) * (1 - r)) ^ 2 -
            (1 - r) ^ 2 * ((n : ℝ) - (m n : ℝ)))) (P n) := by
        have hdiv : Integrable (fun ω ↦ nonZeroCount (X n) (m n) ω ^ 2 / (m n : ℝ) ^ 2) (P n) :=
          (hXn.memLp_nonZeroCount (m n) 2).integrable_sq.div_const _
        simpa only [div_pow] using hdiv.mul_const _
      have hi2 : Integrable (fun ω ↦ ((n : ℝ) - (m n : ℝ)) * (1 - r) *
          nonZeroCount (X n) (m n) ω / (m n : ℝ)) (P n) :=
        ((hXn.integrable_nonZeroCount (m n)).const_mul _).div_const _
      rw [integral_add hi1 hi2]
      have hpart1 : ∫ ω, (nonZeroCount (X n) (m n) ω / (m n : ℝ)) ^ 2 *
          (((m n : ℝ) + ((n : ℝ) - (m n : ℝ)) * (1 - r)) ^ 2 -
            (1 - r) ^ 2 * ((n : ℝ) - (m n : ℝ))) ∂P n =
          ((∫ ω, nonZeroCount X₀ (m n) ω ^ 2 ∂P₀) / (m n : ℝ) ^ 2) *
            (((m n : ℝ) + ((n : ℝ) - (m n : ℝ)) * (1 - r)) ^ 2 -
              (1 - r) ^ 2 * ((n : ℝ) - (m n : ℝ))) := by
        simp_rw [div_pow]
        rw [integral_mul_const, integral_div,
          integral_nonZeroCount_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
      have hpart2 : ∫ ω, ((n : ℝ) - (m n : ℝ)) * (1 - r) *
          nonZeroCount (X n) (m n) ω / (m n : ℝ) ∂P n =
          ((n : ℝ) - (m n : ℝ)) * (1 - r) * (∫ ω, nonZeroCount X₀ (m n) ω ∂P₀) / (m n : ℝ) := by
        rw [integral_div, integral_const_mul,
          integral_nonZeroCount_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
      rw [hpart1, hpart2]
    have h_lhs : ∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n =
        ((m n : ℝ) ^ r / (n : ℝ)) ^ 2 * ∫ ω, nonZeroCount (X n) n ω ^ 2 ∂P n := by
      have heq : (fun ω ↦ (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2) =
          fun ω ↦ ((m n : ℝ) ^ r / (n : ℝ)) ^ 2 * nonZeroCount (X n) n ω ^ 2 := by ext ω; ring
      rw [heq, integral_const_mul]
    have h_Am : ∫ ω, (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) ^ 2 ∂P n = A n := by
      have hpow : ((m n : ℝ) ^ (1 - r)) ^ 2 = (m n : ℝ) ^ (2 * (1 - r)) := by
        rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
      simp_rw [div_pow, hpow]
      rw [integral_div,
        integral_nonZeroCount_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
    have hr_eq : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := by
      rw [eq_div_iff h1r_ne, ← Real.rpow_add hm_pos']; simp
    have h2r_eq : (m n : ℝ) ^ (2 * (1 - r)) = ((m n : ℝ) ^ (1 - r)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
    rw [h_lhs, hsq_int, h_Am]
    dsimp only [A, B]
    rw [div_pow, hr_eq, div_pow, h2r_eq]
    field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]; ring
  have hle1 : (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + (m n : ℝ) ^ (r - 1)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have h1 : 0 ≤ (m n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (m n : ℝ) ^ (r - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
      abs_of_nonneg (add_nonneg h1 h2)]
    linarith
  have hle2 : (fun n : ℕ ↦ (m n : ℝ) ^ (r - 1)) =O[atTop]
      (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + (m n : ℝ) ^ (r - 1)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have h1 : 0 ≤ (m n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (m n : ℝ) ^ (r - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2,
      abs_of_nonneg (add_nonneg h1 h2)]
    linarith
  have hfull_rate : (fun n : ℕ ↦
      (1 - r) ^ 2 *
        ((∫ ω, (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) ^ 2 ∂P n) -
          1 / Real.Gamma (2 * (1 - r))))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + (m n : ℝ) ^ (r - 1)) := by
    have h0 := ((isBigO_integral_nonZeroCount_sq_div_rpow_sub h₀ hr0 hr1).comp_tendsto hm_top).trans
      hle2 |>.const_mul_left ((1 - r) ^ 2)
    refine h0.congr' ?_ EventuallyEq.rfl
    filter_upwards [hm_pos, hX] with n hmp hXn
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : ((m n : ℝ) ^ (1 - r)) ^ 2 = (m n : ℝ) ^ (2 * (1 - r)) := by
      rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
    dsimp only [Function.comp_apply]
    simp_rw [div_pow, hpow]
    rw [integral_div,
      integral_nonZeroCount_sq_eq_of_eq_mem hXn h₀ (fun k _ hk ↦ initMem_of_le hk.le)]
  have hrate : (fun n : ℕ ↦
      (∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n) -
      (1 - r) ^ 2 * (1 / Real.Gamma (2 * (1 - r))))
      =O[atTop] (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) + (m n : ℝ) ^ (r - 1)) := by
    refine ((hrel.trans hle1).add hfull_rate).congr (fun n ↦ by ring) (fun _ ↦ rfl)
  have hlim : Tendsto
      (fun n : ℕ ↦ ∫ ω, (nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) ^ 2 ∂P n)
      atTop (𝓝 ((1 - r) ^ 2 / Real.Gamma (2 * (1 - r)))) := by
    have hpow : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ (r - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hr1)).comp
        (tendsto_natCast_atTop_atTop.comp hm_top)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have h0 := hrate.trans_tendsto (by simpa using hm_ratio.add hpow)
    have h1 := h0.add (tendsto_const_nhds (x := (1 - r) ^ 2 * (1 / Real.Gamma (2 * (1 - r)))))
    simpa [div_eq_mul_inv] using h1
  exact ⟨hrel, hrate, hlim⟩

/-- **Theorem 4.2** (with the `S_n → N_n^*` typo in the statement repaired): for `r < 1` (in
particular `0 < r < 1`) and any full-memory delayed ERW `(X', P')` with nonzero-count limit
`Y = nonZeroLimit r ℱ' X' P'`, `N_n^* * (m n) ^ r / n → Y / Γ(1 - r)` in distribution. -/
theorem theorem_4_2
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ' : Filtration ℕ mΩ'} {X' : ℕ → Ω' → ℝ}
    (hr1 : r < 1)
    (hm_le : ∀ᶠ n in atTop, m n ≤ n)
    (hm_top : Tendsto m atTop atTop)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hX : ∀ n, IsDelayedERWWithMemory p q r (initMem (m n)) (ℱ n) (X n) (P n))
    (h' : IsDelayedERWWithMemory p q r fullMem ℱ' X' P') :
    TendstoInDistribution
      (fun n ω ↦ nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ))
      atTop
      (fun ω' ↦ nonZeroLimit r ℱ' X' P' ω' / Real.Gamma (1 - r))
      P P' := by
  have hm_pos : ∀ n, 1 ≤ m n := fun n ↦ by
    have hne := (hX n).mem_nonempty 1 le_rfl
    rw [initMem_def] at hne
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_range] at hj
    omega
  have hpq1r : p + q = 1 - r := by linarith [h'.hpqr]
  let c : ℕ → ℝ := fun n ↦ (1 - r) + r * ((m n : ℝ) / (n : ℝ))
  let A : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ (1 - r) * (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r))
  let A' : ℕ → Ω' → ℝ :=
    fun n ω' ↦ (1 - r) * (nonZeroCount X' (m n) ω' / (m n : ℝ) ^ (1 - r))
  let W₁ : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ (r * ((m n : ℝ) / (n : ℝ))) *
      (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r))
  let W₂ : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ) -
      c n * (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r))
  let W : (n : ℕ) → Ω n → ℝ := fun n ω ↦ W₁ n ω + W₂ n ω
  have hdecomp : (fun n ω ↦ nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) =
      fun n ω ↦ A n ω + W n ω := by
    funext n ω; dsimp only [A, W, W₁, W₂, c]; ring
  have hA_dist : TendstoInDistribution A atTop
      (fun ω' ↦ nonZeroLimit r ℱ' X' P' ω' / Real.Gamma (1 - r)) P P' := by
    refine tendstoInDistribution_of_identDistrib_ae (B := A') ?_
      (((memLp_nonZeroLimit h' hr1).aestronglyMeasurable.aemeasurable).div_const _) ?_
    · intro n
      exact (identDistrib_nonZeroCount_of_eq_mem (hX n) h'
        (fun k _ hk ↦ initMem_of_le hk.le)).comp
        ((measurable_id.div_const ((m n : ℝ) ^ (1 - r))).const_mul (1 - r))
    · have hG2 : Real.Gamma (2 - r) = (1 - r) * Real.Gamma (1 - r) := by
        rw [show (2 - r : ℝ) = (1 - r) + 1 by ring, Real.Gamma_add_one (by linarith)]
      filter_upwards [ae_tendsto_nonZeroLimit h' hr1] with ω' hω'
      have h1 := (hω'.comp hm_top).const_mul (1 - r)
      rwa [hG2, show (1 - r) * (nonZeroLimit r ℱ' X' P' ω' / ((1 - r) * Real.Gamma (1 - r))) =
        nonZeroLimit r ℱ' X' P' ω' / Real.Gamma (1 - r) by
        field_simp [(by linarith : (1 - r) ≠ 0)]] at h1
  have hW₁_L2 : Tendsto (fun n ↦ ∫ ω, W₁ n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hsq0 := (tendsto_integral_nonZeroCount_sq_div_rpow h' hr1).comp hm_top
    have hpref : Tendsto (fun n : ℕ ↦ (r * ((m n : ℝ) / (n : ℝ))) ^ 2) atTop (𝓝 0) := by
      simpa using (hm_ratio.const_mul r).pow 2
    have hprod := hpref.mul hsq0
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards with n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by have := hm_pos n; omega)
    have hpow : ((m n : ℝ) ^ (1 - r)) ^ 2 = (m n : ℝ) ^ (2 * (1 - r)) := by
      rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
    have heq : (fun ω ↦ W₁ n ω ^ 2) = fun ω ↦
        ((r * ((m n : ℝ) / (n : ℝ))) ^ 2 / (m n : ℝ) ^ (2 * (1 - r))) *
          nonZeroCount (X n) (m n) ω ^ 2 := by
      ext ω; dsimp only [W₁]; rw [mul_pow, div_pow, hpow]; ring
    rw [heq, integral_const_mul,
      integral_nonZeroCount_sq_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le)]
    dsimp only [Function.comp_apply]; ring
  have hW₂_L2 : Tendsto (fun n ↦ ∫ ω, W₂ n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    have hsq0 := (tendsto_integral_nonZeroCount_sq_div_rpow h' hr1).comp hm_top
    have hN0 := (tendsto_integral_nonZeroCount_div_rpow h' hr1).comp hm_top
    have hinv_n : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmr_div_n : Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ r / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Nat.cast_nonneg _)) (fun n ↦ ?_) hm_ratio
      have hm1 : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr (hm_pos n)
      exact div_le_div_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hm1 hr1.le) (Nat.cast_nonneg _)
    have hlim : Tendsto (fun n : ℕ ↦
        (1 - (m n : ℝ) / (n : ℝ)) *
          ((1 - r) * ((∫ ω, nonZeroCount X' (m n) ω ∂P') / (m n : ℝ) ^ (1 - r)) *
              ((m n : ℝ) ^ r / (n : ℝ)) -
            (1 - r) ^ 2 * ((∫ ω, nonZeroCount X' (m n) ω ^ 2 ∂P') /
              (m n : ℝ) ^ (2 * (1 - r))) * ((n : ℝ))⁻¹))
        atTop (𝓝 0) := by
      have ht1 := (hN0.const_mul (1 - r)).mul hmr_div_n
      have ht2 := (hsq0.const_mul ((1 - r) ^ 2)).mul hinv_n
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio).mul (ht1.sub ht2)
    refine hlim.congr' ?_
    filter_upwards [hm_le] with n hml
    have hmp : 1 ≤ m n := hm_pos n
    have hm_pos' : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1r_ne : (m n : ℝ) ^ (1 - r) ≠ 0 := (Real.rpow_pos_of_pos hm_pos' _).ne'
    have hr_eq : (m n : ℝ) ^ r = (m n : ℝ) / (m n : ℝ) ^ (1 - r) := by
      rw [eq_div_iff h1r_ne, ← Real.rpow_add hm_pos']; simp
    have h2r_eq : (m n : ℝ) ^ (2 * (1 - r)) = ((m n : ℝ) ^ (1 - r)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm_pos'.le]; congr 1; push_cast; ring
    have hW2_eq : (fun ω ↦ W₂ n ω ^ 2) = fun ω ↦
        ((m n : ℝ) ^ r / (n : ℝ)) ^ 2 *
          (nonZeroCount (X n) n ω -
            (((n : ℝ) * (p + q) + (m n : ℝ) * (1 - (p + q))) / (m n : ℝ)) *
              nonZeroCount (X n) (m n) ω) ^ 2 := by
      ext ω
      have hlin : W₂ n ω = ((m n : ℝ) ^ r / (n : ℝ)) *
          (nonZeroCount (X n) n ω -
            (((n : ℝ) * (p + q) + (m n : ℝ) * (1 - (p + q))) / (m n : ℝ)) *
              nonZeroCount (X n) (m n) ω) := by
        dsimp only [W₂, c]
        rw [hpq1r, hr_eq]
        field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]; ring
      rw [hlin, mul_pow]
    rw [hW2_eq, integral_const_mul,
      (hX n).integral_sub_condExp_nonZeroCount_sq_of_initMem hmp hml, hpq1r,
      integral_nonZeroCount_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le),
      integral_nonZeroCount_sq_eq_of_eq_mem (hX n) h' (fun k _ hk ↦ initMem_of_le hk.le)]
    rw [div_pow, hr_eq, div_pow, h2r_eq]
    field_simp [hm_pos'.ne', hn_pos'.ne', h1r_ne]
  have hW₁_lp : ∀ n, MemLp (W₁ n) 2 (P n) := fun n ↦ by
    have hdiv : MemLp (fun ω ↦ nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using ((hX n).memLp_nonZeroCount (m n) 2).mul_const _
    exact hdiv.const_mul _
  have hW₂_lp : ∀ n, MemLp (W₂ n) 2 (P n) := fun n ↦ by
    have h1 : MemLp (fun ω ↦ nonZeroCount (X n) n ω * (m n : ℝ) ^ r / (n : ℝ)) 2 (P n) := by
      simpa only [div_eq_mul_inv] using (((hX n).memLp_nonZeroCount n 2).mul_const _).mul_const _
    have h2 : MemLp (fun ω ↦ c n * (nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r))) 2 (P n) := by
      have hdiv : MemLp (fun ω ↦ nonZeroCount (X n) (m n) ω / (m n : ℝ) ^ (1 - r)) 2 (P n) := by
        simpa only [div_eq_mul_inv] using ((hX n).memLp_nonZeroCount (m n) 2).mul_const _
      exact hdiv.const_mul _
    exact h1.sub h2
  have hW_lp : ∀ n, MemLp (W n) 2 (P n) := fun n ↦ (hW₁_lp n).add (hW₂_lp n)
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ by
    have hNm : Measurable (nonZeroCount (X n) (m n)) :=
      ((hX n).stronglyMeasurable_nonZeroCount (m n)).mono ((ℱ n).le (m n)) |>.measurable
    have hNn : Measurable (nonZeroCount (X n) n) :=
      ((hX n).stronglyMeasurable_nonZeroCount n).mono ((ℱ n).le n) |>.measurable
    exact ((hNm.div_const _).const_mul _).add
      (((hNn.mul_const _).div_const _).sub ((hNm.div_const _).const_mul _))
  have hW_L2 : Tendsto (fun n ↦ ∫ ω, W n ω ^ 2 ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using (hW₁_L2.const_mul 2).add (hW₂_L2.const_mul 2))
    have hpt : ∀ ω, W n ω ^ 2 ≤ 2 * W₁ n ω ^ 2 + 2 * W₂ n ω ^ 2 := fun ω ↦ by
      dsimp only [W]; nlinarith [sq_nonneg (W₁ n ω - W₂ n ω)]
    calc ∫ ω, W n ω ^ 2 ∂P n
        ≤ ∫ ω, (2 * W₁ n ω ^ 2 + 2 * W₂ n ω ^ 2) ∂P n :=
          integral_mono (hW_lp n).integrable_sq
            (((hW₁_lp n).integrable_sq.const_mul 2).add ((hW₂_lp n).integrable_sq.const_mul 2)) hpt
      _ = 2 * (∫ ω, W₁ n ω ^ 2 ∂P n) + 2 * (∫ ω, W₂ n ω ^ 2 ∂P n) := by
          rw [integral_add ((hW₁_lp n).integrable_sq.const_mul 2)
            ((hW₂_lp n).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
  rw [hdecomp]
  exact hA_dist.add_of_tendstoInMeasure_zero (fun n ↦ (hW_meas n).aemeasurable)
    (tendsto_probReal_ge_zero_of_integral_sq_tendsto_zero hW_meas hW_lp hW_L2)

end NonZeroSection42

end Papers.arxiv_2110_13497
