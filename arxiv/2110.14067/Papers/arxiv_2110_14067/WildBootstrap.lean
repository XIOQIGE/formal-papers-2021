/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.ConsistentVariance
public import Papers.arxiv_2110_14067.SimultaneousInference
public import Papers.arxiv_2110_14067.WildBootstrapAutocorr

import PaperLib.Probability.GaussianTail.MaxAntiConcentration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Wild Bootstrap Consistency for Yule–Walker AR($p$) Coefficients and Joint AR(1) Benchmark

Establishes Theorem 4(iii) (`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_a}`) of
`arXiv:2110.14067` (`multivariateGaussian` and `HasLaw` forms) and a joint witness for Theorems
2(i)–(ii), 3, and 4(i)–(iii) on `ar1BenchmarkFunctional`.

## Main declarations

* `Papers.«arxiv-2110.14067».bootARCoeffsRoot_kolmogorov_isLittleOProb`,
  `Papers.«arxiv-2110.14067».bootARCoeffsRoot_kolmogorov_isLittleOProb_hasLaw`: Theorem 4(iii).
* `Papers.«arxiv-2110.14067».joint_secondOrder_inference_ar1Benchmark_witness`: AR(1) joint witness.

## Source correspondence

Corresponds to `Arxiv.tex`, Theorem 4(iii) (`\label{thm.bootstrap}`,
`\eqref{eq.Boot_delta_a}`, lines 910–917 and 2202–2336).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Kernel Bias Limit and Index-Split Utilities -/

private lemma tendsto_kernelBiasRate_zero {α : ℝ} (hα : 2 < α) {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) : Tendsto (fun T ↦ kernelBiasRate α (k T)) atTop (𝓝 0) := by
  rcases lt_trichotomy α 3 with hlt | rfl | hgt
  · simp_rw [kernelBiasRate_of_lt_three hlt]
    exact ((tendsto_rpow_neg_atTop (by linarith : 0 < α - 2)).comp hk).congr fun T ↦ by
      simp only [Function.comp_def, show -(α - 2) = 2 - α by ring]
  · simp_rw [kernelBiasRate_three]
    exact (((isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).comp_tendsto
      hk).tendsto_div_nhds_zero).congr fun T ↦ by simp only [Function.comp_def, Real.rpow_one]
  · simp_rw [kernelBiasRate_of_three_lt hgt, one_div]; exact tendsto_inv_atTop_zero.comp hk

private lemma norm_toLp_lagCovVec_le' {p : ℕ} {σ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hσ : ∀ k : ℕ, k ≤ p → |σ k| ≤ C) : ‖WithLp.toLp 2 (lagCovVec p σ)‖ ≤ Real.sqrt p * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (sum_le_sum fun i _ ↦ (by
    simpa only [lagCovVec_apply, Real.norm_eq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hσ (i.1 + 1) (by omega)) 2)).trans_eq (by simp)

private lemma mul_sup'_abs_fin {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : c * univ.sup' univ_nonempty (fun j ↦ |f j|) =
      univ.sup' univ_nonempty (fun j ↦ |c * f j|) := by
  obtain ⟨j, hj, heq⟩ := exists_mem_eq_sup' univ_nonempty (fun j : ι ↦ |f j|)
  refine le_antisymm (by
    rw [heq, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc]
    exact le_sup' (f := fun l ↦ |c * f l|) hj) (sup'_le _ _ fun l _ ↦ by
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_sup' (f := fun k ↦ |f k|) (mem_univ l)) hc)

private lemma sum_Icc_split_sub (T a b : ℕ) (f : ℕ → ℝ) : ∑ i ∈ Icc (a + 1) T, f i -
    ∑ i ∈ Icc (b + 1) T, f i = ∑ i ∈ Icc 1 (min b T), f i - ∑ i ∈ Icc 1 (min a T), f i := by
  have hp (c : ℕ) : ∑ i ∈ Icc 1 T, f i =
      ∑ i ∈ Icc 1 (min c T), f i + ∑ i ∈ Icc (c + 1) T, f i := by
    rw [← sum_union (disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega),
      show Icc 1 (min c T) ∪ Icc (c + 1) T = Icc 1 T from by
        ext _; simp only [mem_union, mem_Icc]; omega]
  linarith [hp a, hp b]

private lemma sum_fin_ge_eq_sum_Icc {T a : ℕ} (f : ℕ → ℝ) (ε : EuclideanSpace ℝ (Fin T)) :
    ∑ r : Fin T, (if a ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ * f (r.1 + 1) else 0) * ε r =
      (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (a + 1) T,
        if hi : i - 1 < T then f i * ε ⟨i - 1, hi⟩ else 0 := by
  have h1 := sum_fin_filter_Icc_eq (Icc_subset_Icc_left (Nat.le_add_left 1 a) :
    Icc (a + 1) T ⊆ Icc 1 T) (fun i ↦ (Real.sqrt (T : ℝ))⁻¹ * f i) ε
  simp_rw [show ∀ r : Fin T, (r.1 + 1 ∈ Icc (a + 1) T ↔ a ≤ r.1) from fun _ ↦ by
    simp [mem_Icc]] at h1
  rw [h1, mul_sum]; exact sum_congr rfl fun i _ ↦ by split_ifs <;> ring

/-! ### Section 2: Theorem 4(iii) — Wild Bootstrap for Yule–Walker AR($p$) Coefficients -/

private lemma ar_Piece1_isLittleOProb {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m α c C Cp CL : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hC : 0 < C) (hCp : 0 ≤ Cp) (hCL : 0 ≤ CL)
    (hX : IsShortRangeDependentScalar μ g m α) (hstat : ∀ T, IsWeaklyStationary (fun i ↦
      causalProcess (g T i) i) (Measure.infinitePi (μ T))) (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T)
    (hp_ev : ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤
      (isHermitian_toeplitzCovMatrix (p T) (fun k ↦ autocovariance (fun r ↦
        causalProcess (g T r) r) (Measure.infinitePi (μ T)) (k : ℤ))).eigenvalues i)
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0))
    [∀ T, Nonempty (Fin (p T))] (S₁ : ∀ T, Matrix (Fin (p T)) (Fin (p T)) ℝ) (hS₁ : S₁ = fun T ↦
      normalizedSumCovMatrix (Measure.infinitePi (μ T)) (fun i (j : Fin (p T)) ↦ arInfluence
        (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j) T)
    (hS₁_psd : ∀ᶠ T in atTop, (S₁ T).PosSemidef) (hdiag_lo : ∀ᶠ T in atTop, ∀ j : Fin (p T),
      C ≤ Real.sqrt (S₁ T j j)) (hdiag_hi : ∀ᶠ T in atTop, ∀ j : Fin (p T),
      Real.sqrt (S₁ T j j) ≤ CL * (T : ℝ) ^ (0 : ℝ)) (U : ∀ T, (ℤ → E) →
      EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin (p T))) (hU : ∀ T ω ε (j : Fin (p T)),
      U T ω ε j = ∑ r : Fin T, (if j.1 + 1 ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ * sampleARInfluence
        (fun t ↦ causalProcess (g T t) t ω) T (p T) j (r.1 + 1) else 0) * ε r) :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | univ.sup' univ_nonempty (fun j : Fin (p T) ↦ |U T ω ε j|) ≤ x} -
        (multivariateGaussian 0 (S₁ T)).real
          {y : EuclideanSpace ℝ (Fin (p T)) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      (fun _ ↦ 1) := by
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  let W : ∀ T, (ℤ → E) → Fin (p T) → Fin T → ℝ := fun T ω j r ↦ if j.1 + 1 ≤ r.1 then
    (Real.sqrt (T : ℝ))⁻¹ * sampleARInfluence (fun t ↦ causalProcess (g T t) t ω) T (p T) j
      (r.1 + 1) else 0
  let S₂ : ∀ T, (ℤ → E) → Matrix (Fin (p T)) (Fin (p T)) ℝ := fun T ω ↦ Matrix.of fun j₁ j₂ ↦
    ∑ r₁ : Fin T, ∑ r₂ : Fin T, W T ω j₁ r₁ * W T ω j₂ r₂ * K (((r₁.1 : ℝ) - (r₂.1 : ℝ)) / k T)
  let r_Δ : ℕ → ℝ := fun T ↦ kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ))
  have hΔ : IsBigOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦ univ.sup' univ_nonempty
      fun q : Fin (p T) × Fin (p T) ↦ |S₂ T ω q.1 q.2 - S₁ T q.1 q.2|) r_Δ := by
    refine isBigOProb_of_le_eventually (consistentVariance_ar hK hk hm hα hc hX hstat p hp_pos
      ⟨Cp, hCp, hp_ev⟩ heig) (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
    have hS2 (q₁ q₂ : Fin (p T)) : S₂ T ω q₁ q₂ =
        sampleARVarEst K (k T) (fun i ↦ causalProcess (g T i) i ω) T (p T) q₁ q₂ := by
      simp only [S₂, sampleARVarEst_apply, Matrix.of_apply]
      simpa only [W, Nat.cast_add, Nat.cast_one, show q₁.1 + 1 + 1 = q₁.1 + 2 by omega,
        show q₂.1 + 1 + 1 = q₂.1 + 2 by omega] using sum_fin_kernel_eq_Icc T (q₁.1 + 1)
        (q₂.1 + 1) K (k T) (fun i : ℕ ↦ sampleARInfluence (fun t ↦ causalProcess (g T t) t ω) T
        (p T) q₁ i) (fun i : ℕ ↦ sampleARInfluence (fun t ↦ causalProcess (g T t) t ω) T (p T)
        q₂ i)
    have hS1 (q₁ q₂ : Fin (p T)) : S₁ T q₁ q₂ = normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i j ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (p T)
          (arLinWeight (p T) (σ T) j) i) i) T q₁ q₂ := by
      simp only [hS₁, normalizedSumCovMatrix_apply]; congr 1
      refine sum_congr rfl fun i₁ _ ↦ sum_congr rfl fun i₂ _ ↦ integral_congr_ae
        (Eventually.of_forall fun ω' ↦ by dsimp only; rw [causalProcess_arLinWeight_eq_arInfluence
          (p T) q₁ (hstat T) (hmean_all T 0 ()) i₁ ω', causalProcess_arLinWeight_eq_arInfluence
          (p T) q₂ (hstat T) (hmean_all T 0 ()) i₂ ω'])
    simp_rw [hS2, hS1]; exact le_rfl
  have hR_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (6 * (0 : ℝ)) * r_Δ T) atTop (𝓝 0) :=
    (by simpa only [add_zero] using (tendsto_kernelBiasRate_zero hα hk).add hk_lim :
      Tendsto r_Δ atTop (𝓝 0)).congr fun T ↦ by simp only [mul_zero, Real.rpow_zero, one_mul]
  have hP1_O := isBigOProb_bootMaxComp_of_covDiff (c := C) (γ := 0) (αp := 0) (S₁ := S₁)
    (S₂ := S₂) (ξ := U) (r_Δ := r_Δ) hC le_rfl le_rfl (fun h ↦ (lt_irrefl 0 h).elim) hS₁_psd
    hdiag_lo ⟨CL, hCL, hdiag_hi⟩ ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by
      simpa only [Fintype.card_fin, Real.rpow_zero, mul_one] using hT⟩
    (Eventually.of_forall fun T ω ↦ posSemidef_linear_bootstrapCovMatrix hK (k T) T (W T ω))
    (Eventually.of_forall fun T ω ↦ (show U T ω = fun (ε : EuclideanSpace ℝ (Fin T)) ↦
      WithLp.toLp 2 (fun j : Fin (p T) ↦ ∑ r : Fin T, W T ω j r * ε r) from funext fun ε ↦ by
        ext j; exact hU T ω ε j) ▸ hasLaw_linear_bootstrapMultiplierMeasure hK (k T) T (W T ω))
    ((eventually_ge_atTop 1).and (hk.eventually_ge_atTop 2) |>.mono fun T ⟨_, hk2⟩ ↦
      add_nonneg (kernelBiasRate_pos (by linarith)).le
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))) hΔ hR_lim
  exact isLittleOProb_of_isBigOProb_mul_tendsto_zero (by simpa only [mul_one] using hP1_O)
    (by simpa only [Real.zero_rpow (by norm_num : (1 : ℝ) / 6 ≠ 0)] using
      hR_lim.rpow_const (p := (1 : ℝ) / 6) (Or.inr (by norm_num)))

private lemma ar_antiConc_tendsto_zero {ι : ℕ → Type*} [∀ T, Fintype (ι T)]
    [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)] {S₁ : ∀ T, Matrix (ι T) (ι T) ℝ}
    {C CL Cp α : ℝ} (hC : 0 < C) (hα : 2 < α) (hS₁ : ∀ᶠ T in atTop, (S₁ T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ j : ι T, C ≤ Real.sqrt (S₁ T j j)) (hdiag_hi : ∀ᶠ T in atTop,
      ∀ j : ι T, Real.sqrt (S₁ T j j) ≤ CL * (T : ℝ) ^ (0 : ℝ)) (hcard : ∀ᶠ T in atTop,
      (Fintype.card (ι T) : ℝ) ≤ Cp) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)) :
    let η : ℕ → ℝ := fun T ↦
      (max 0 (kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ)))) ^ (1 / 4 : ℝ)
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦ |(multivariateGaussian 0 (S₁ T)).real
      {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x + η T} -
      (multivariateGaussian 0 (S₁ T)).real
        {y : EuclideanSpace ℝ (ι T) | univ.sup' univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      atTop (𝓝 0) := by
  intro η; obtain ⟨Cac, hCac, hanti⟩ := exists_sSup_gaussian_max_abs_antiConcentration hC
  have hη_pos : ∀ᶠ T in atTop, 0 < η T :=
    ((eventually_ge_atTop 1).and (hk.eventually_ge_atTop 2)).mono fun T ⟨_, hk2⟩ ↦
      Real.rpow_pos_of_pos (lt_of_lt_of_le (add_pos_of_pos_of_nonneg (kernelBiasRate_pos
        (by linarith)) (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)))
        (le_max_right _ _)) _
  have hr0 : Tendsto (fun T ↦ kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop
      (𝓝 0) := by simpa only [add_zero] using (tendsto_kernelBiasRate_zero hα hk).add hk_lim
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    simpa [η, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using ((by
      simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hr0 :
        Tendsto (fun T ↦ max 0 (kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ)))) atTop
          (𝓝 0))).rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
  let L : ℝ := max 2 (CL + 1)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)) ?_
    (by simpa only [mul_zero, zero_mul, add_zero] using ((hη_zero.mul_const (1 + Real.sqrt
      (Real.log (max Cp 1)) + Real.sqrt (Real.log L))).add (by
        simpa using tendsto_rpow_mul_sqrt_abs_log_zero (p := 1) one_pos hη_pos hη_zero :
          Tendsto (fun T ↦ η T * Real.sqrt |Real.log (η T)|) atTop (𝓝 0))).const_mul (Cac * L))
  filter_upwards [hS₁, hdiag_lo, hdiag_hi, hcard, hη_pos] with T hS₁T hlo hhi hcT hηT
  have hbound := hanti hS₁T (L := L) (lt_of_lt_of_le one_lt_two (le_max_left _ _)) (fun j ↦ ⟨hlo j,
    ((by simpa using hhi j : Real.sqrt (S₁ T j j) ≤ CL).trans (by linarith : CL ≤ CL + 1)).trans
      (le_max_right _ _)⟩) hηT
  refine hbound.trans ((mul_le_mul_of_nonneg_left (by
    linarith [Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
      (hcT.trans (le_max_left Cp 1)))] : 1 + Real.sqrt (Real.log (Fintype.card (ι T) : ℝ)) +
      Real.sqrt |Real.log (η T)| + Real.sqrt (Real.log L) ≤ (1 + Real.sqrt (Real.log (max Cp 1)) +
      Real.sqrt (Real.log L)) + Real.sqrt |Real.log (η T)|) (by positivity)).trans_eq (by ring))

private lemma ar_Piece2_pointwise_le {c Cσ Cp δ₁ δ₂ : ℝ} (hc : 0 < c) (hCσ : 0 ≤ Cσ) (hCp : 0 ≤ Cp)
    {T p : ℕ} (hT : 1 ≤ T) (hp : 1 ≤ p) (hp_le : (p : ℝ) ≤ Cp) (X : ℤ → ℝ)
    (ε : EuclideanSpace ℝ (Fin T)) (σ : ℕ → ℝ) (hσ_le : ∀ l : ℕ, |σ l| ≤ Cσ)
    (heig : ∀ i : Fin p, c ≤ (isHermitian_toeplitzCovMatrix p σ).eigenvalues i)
    (hEop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (toeplitzCovMatrix p (sampleAutocovLag X T) - toeplitzCovMatrix p σ)‖ ≤ c / 2)
    (hDγ : ‖WithLp.toLp 2 (lagCovVec p (sampleAutocovLag X T) - lagCovVec p σ)‖ ≤ 1)
    (hδ₁ : ∀ l : Fin (p + 1), |bootSampleAutocovLag X T ε l.1 - sampleAutocovLag X T l.1| ≤ δ₁)
    (hδ₂ : ∀ l a : Fin (p + 1), |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min a.1 T),
      if hi : i - 1 < T then secondOrderResidual X T l.1 i * ε ⟨i - 1, hi⟩ else 0| ≤ δ₂)
    (hsmall : (2 * c⁻¹) * (2 * Cp * δ₁) ≤ 1 / 2) :
    let _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
    let G := Real.sqrt Cp * Cσ + 1
    let K₁ := 16 * c⁻¹ ^ 2 * Cp * Real.sqrt Cp + 64 * c⁻¹ ^ 3 * Cp ^ 2 * G
    let B₀ := 2 * c⁻¹ + 2 * (2 * c⁻¹) ^ 2 * G
    let U : Fin p → ℝ := fun j ↦ ∑ r : Fin T, (if j.1 + 1 ≤ r.1 then
      (Real.sqrt (T : ℝ))⁻¹ * sampleARInfluence X T p j (r.1 + 1) else 0) * ε r
    |bootARCoeffsRoot X T p ε - univ.sup' univ_nonempty (fun j : Fin p ↦ |U j|)| ≤
      K₁ * (Real.sqrt (T : ℝ) * δ₁ ^ 2) + 2 * (Cp + 1) * B₀ * δ₂ := by
  intro _ G K₁ B₀ U
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hδ₁_nn := (abs_nonneg _).trans (hδ₁ 0); have hδ₂_nn := (abs_nonneg _).trans (hδ₂ 0 0)
  have hsqrt_inv : Real.sqrt (T : ℝ) * (T : ℝ)⁻¹ = (Real.sqrt (T : ℝ))⁻¹ := by
    field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']; exact Real.sq_sqrt hT_pos.le
  set covH := toeplitzCovMatrix p (sampleAutocovLag X T)
  set covS := toeplitzCovMatrix p (bootSampleAutocovLag X T ε)
  set γp := lagCovVec p σ; set γh := lagCovVec p (sampleAutocovLag X T)
  set γs := lagCovVec p (bootSampleAutocovLag X T ε)
  have hinv_p := posDef_isUnit_opNorm_inv_le_of_coercive (isHermitian_toeplitzCovMatrix p σ) hc
    (inner_toEuclideanCLM_ge_of_eigenvalues_ge (isHermitian_toeplitzCovMatrix p σ) heig)
  have hpert1 := isUnit_and_opNorm_inv_perturbation_le hinv_p.2.1 ((mul_le_mul hinv_p.2.2 hEop
    (norm_nonneg _) (inv_nonneg.mpr hc.le)).trans_eq (by field_simp [hc.ne']))
  have hcovH_inv_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) covH⁻¹‖ ≤ 2 * c⁻¹ :=
    hpert1.2.2.1.trans (mul_le_mul_of_nonneg_left hinv_p.2.2 zero_le_two)
  have hE_s_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (covS - covH)‖ ≤ 2 * Cp * δ₁ :=
    (toeplitzCovMatrix_sub _ _ _).symm ▸ (opNorm_toEuclideanCLM_toeplitzCovMatrix_le p _).trans
      ((mul_le_mul_of_nonneg_left ((sum_le_sum fun l : Fin p ↦ fun _ ↦ hδ₁ ⟨l.1,
      Nat.lt_succ_of_lt l.isLt⟩).trans_eq (by simp)) zero_le_two).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp_le hδ₁_nn) zero_le_two).trans_eq (by ring)))
  have hpert2 := isUnit_and_opNorm_inv_perturbation_le hpert1.1
    ((mul_le_mul hcovH_inv_le hE_s_le (norm_nonneg _) (by positivity)).trans hsmall)
  have hγh_le : ‖WithLp.toLp 2 γh‖ ≤ G := by
    rw [show γh = (γh - γp) + γp from (sub_add_cancel γh γp).symm, WithLp.toLp_add]
    exact (norm_add_le _ _).trans ((add_le_add hDγ ((norm_toLp_lagCovVec_le' hCσ fun k _ ↦
      hσ_le k).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_le) hCσ))).trans_eq
      (add_comm _ _))
  set bh := arLinearizationCol p covH⁻¹ γh
  have hbh_le (l : Fin (p + 1)) (j : Fin p) : |bh l j| ≤ B₀ := by
    have hn := norm_arLinearizationCol_sub_le covH⁻¹ 0 γh 0 l
    simp only [show arLinearizationCol p 0 0 l = 0 from by
      ext i; rw [arLinearizationCol_def]; split_ifs <;> simp, sub_zero, map_zero, norm_zero,
      WithLp.toLp_zero, zero_add] at hn
    have hj : |bh l j| ≤ ‖WithLp.toLp 2 (bh l)‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (bh l)) j
    linarith [hj.trans hn, mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hcovH_inv_le 2) zero_le_two) hγh_le (norm_nonneg _)
      (by positivity)]
  set diff := covS⁻¹.mulVec γs - covH⁻¹.mulVec γh
  let Δ : Fin p → ℝ := ∑ l : Fin (p + 1),
    (bootSampleAutocovLag X T ε l.1 - sampleAutocovLag X T l.1) • bh l
  have hrem : ‖diff - Δ‖ ≤ K₁ * δ₁ ^ 2 := by
    have hdM1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (covS⁻¹ - covH⁻¹)‖ ≤ 16 * c⁻¹ ^ 2 * Cp * δ₁ :=
      hpert2.2.2.2.1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        hcovH_inv_le 2) zero_le_two) hE_s_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hdM2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (covS⁻¹ - covH⁻¹ + covH⁻¹ * (covS - covH) *
        covH⁻¹)‖ ≤ 64 * c⁻¹ ^ 3 * Cp ^ 2 * δ₁ ^ 2 := hpert2.2.2.2.2.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcovH_inv_le 3) zero_le_two)
      (pow_le_pow_left₀ (norm_nonneg _) hE_s_le 2) (sq_nonneg _)
      (by positivity)).trans_eq (by ring))
    have hD_s : ‖WithLp.toLp 2 (γs - γh)‖ ≤ Real.sqrt Cp * δ₁ := (lagCovVec_sub _ _ _).symm ▸
      (norm_toLp_lagCovVec_le' hδ₁_nn fun k hk ↦ hδ₁ ⟨k, Nat.lt_succ_of_le hk⟩).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_le) hδ₁_nn)
    rw [show Δ = covH⁻¹.mulVec (γs - γh) - (covH⁻¹ * (covS - covH) * covH⁻¹).mulVec γh from
      ((lagCovVec_sub _ _ _).symm ▸ (toeplitzCovMatrix_sub _ _ _).symm ▸
        arLinearization_eq_sum hp covH⁻¹ γh _).symm]
    refine (norm_mulVec_sub_linearization_le covS⁻¹ covH⁻¹ (covS - covH) γs γh).trans ?_
    have := mul_le_mul hdM1 hD_s (norm_nonneg _) (by positivity)
    have := mul_le_mul hdM2 hγh_le (norm_nonneg _) (by positivity)
    dsimp only [K₁]; linarith [show δ₁ * δ₁ = δ₁ ^ 2 from (sq δ₁).symm]
  have hcoord (j : Fin p) : |Real.sqrt (T : ℝ) * (bootSampleARCoeffs X T p ε j -
      sampleARCoeffs X T p j) - U j| ≤ K₁ * (Real.sqrt (T : ℝ) * δ₁ ^ 2) +
        2 * (Cp + 1) * B₀ * δ₂ := by
    let term (l : Fin (p + 1)) (i : ℕ) : ℝ :=
      if hi : i - 1 < T then secondOrderResidual X T l.1 i * ε ⟨i - 1, hi⟩ else 0
    have hU_eq : U j = ∑ l : Fin (p + 1), bh l j *
        ((Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc (j.1 + 2) T, term l i) := by
      have hU1 := sum_fin_ge_eq_sum_Icc (a := j.1 + 1)
        (fun i ↦ sampleARInfluence X T p j (i : ℤ)) ε
      simp only [Nat.cast_add, Nat.cast_one] at hU1; dsimp only [U]; rw [hU1]
      simp_rw [show ∀ i, (if hi : i - 1 < T then sampleARInfluence X T p j (i : ℤ) *
          ε ⟨i - 1, hi⟩ else 0) = ∑ l : Fin (p + 1), bh l j * term l i from fun i ↦ by
        split_ifs with hi
        · rw [sampleARInfluence_apply, sum_mul]; refine sum_congr rfl fun l _ ↦ ?_
          rw [show matrixMoorePenrose (toeplitzCovMatrix p (sampleAutocovLag X T)) = covH⁻¹ from
            hpert1.2.1, ← secondOrderResidual_apply]
          dsimp only [bh, covH, γh, term]; rw [dite_eq_left_of_eq_true (eq_true hi)]; ring
        · simp [term, hi]]
      rw [sum_comm, mul_sum]; exact sum_congr rfl fun l _ ↦ by
        simp_rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hsplit_le : |Real.sqrt (T : ℝ) * Δ j - U j| ≤ 2 * (Cp + 1) * B₀ * δ₂ := by
      have hlin_sum : Real.sqrt (T : ℝ) * Δ j - U j = ∑ l : Fin (p + 1), bh l j *
          ((Real.sqrt (T : ℝ))⁻¹ * (∑ i ∈ Icc 1 (min (j.1 + 1) T), term l i -
            ∑ i ∈ Icc 1 (min l.1 T), term l i)) := by
        dsimp only [Δ]; rw [hU_eq, Finset.sum_apply, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [Pi.smul_apply, smul_eq_mul, bootSampleAutocovLag_sub_eq_sum_Icc, ← mul_assoc
          (Real.sqrt (T : ℝ)), ← mul_assoc (Real.sqrt (T : ℝ)), hsqrt_inv, show
          ∑ i ∈ Icc (l.1 + 1) T, secondOrderResidual X T l.1 i * (if h : i - 1 < T then
            ε ⟨i - 1, h⟩ else 0) = ∑ i ∈ Icc (l.1 + 1) T, term l i from sum_congr rfl fun _ _ ↦
            by dsimp only [term]; split_ifs <;> ring, mul_comm _ (bh l j), ← mul_sub,
          ← mul_sub (Real.sqrt (T : ℝ))⁻¹, ← sum_Icc_split_sub T l.1 (j.1 + 1) (term l)]
      rw [hlin_sum]; refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
        (g := fun _ ↦ B₀ * (2 * δ₂)) fun l _ ↦ ?_).trans ?_)
      · rw [abs_mul, mul_sub]; exact mul_le_mul (hbh_le l j) ((abs_sub_le _ 0 _).trans (by
          dsimp only [term]; simpa only [sub_zero, zero_sub, abs_neg] using (add_le_add (hδ₂ l
            ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩) (hδ₂ l l)).trans_eq (two_mul δ₂).symm))
          (abs_nonneg _) (by positivity)
      · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        nlinarith [mul_nonneg (show 0 ≤ B₀ by positivity) hδ₂_nn]
    rw [show bootSampleARCoeffs X T p ε j - sampleARCoeffs X T p j = diff j from by
        rw [bootSampleARCoeffs_apply, sampleARCoeffs_apply, hpert2.2.1, hpert1.2.1]; rfl,
      show Real.sqrt (T : ℝ) * diff j - U j =
        Real.sqrt (T : ℝ) * (diff j - Δ j) + (Real.sqrt (T : ℝ) * Δ j - U j) from by ring]
    exact (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans hrem)
        (Real.sqrt_nonneg _)).trans_eq (by ring)) hsplit_le)
  rw [bootARCoeffsRoot_apply, mul_sup'_abs_fin (Real.sqrt_nonneg _)]
  exact abs_sup'_sub_sup'_le hcoord

private lemma ar_Piece2_isLittleOProb {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E}
    [∀ T i, IsProbabilityMeasure (μ T i)] {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ}
    (hK : IsLagWindowKernel K) {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) {m α c Cσ Cp : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c) (hCσ : 0 ≤ Cσ) (hCp : 0 ≤ Cp)
    (hX : IsShortRangeDependentScalar μ g m α) (hstat : ∀ T, IsWeaklyStationary (fun i ↦
      causalProcess (g T i) i) (Measure.infinitePi (μ T))) (hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ,
      |autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)| ≤ Cσ)
    (p : ℕ → ℕ) (hp_pos : ∀ T, 1 ≤ p T) (hp_ev : ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp)
    (heig : ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T) (fun k ↦
      autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T))
        (k : ℤ))).eigenvalues i)
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0))
    [∀ T, Nonempty (Fin (p T))] (U : ∀ T, (ℤ → E) → EuclideanSpace ℝ (Fin T) →
      EuclideanSpace ℝ (Fin (p T))) (hU : ∀ T ω ε (j : Fin (p T)), U T ω ε j = ∑ r : Fin T,
      (if j.1 + 1 ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ * sampleARInfluence (fun t ↦
        causalProcess (g T t) t ω) T (p T) j (r.1 + 1) else 0) * ε r) (η : ℕ → ℝ) (hη : ∀ T, η T =
      (max 0 (kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ)))) ^ (1 / 4 : ℝ)) :
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦
      (bootstrapMultiplierMeasure K (k T) T).real {ε | η T < |bootARCoeffsRoot (fun i ↦
        causalProcess (g T i) i ω) T (p T) ε - univ.sup' univ_nonempty
        (fun j : Fin (p T) ↦ |U T ω ε j|)|}) (fun _ ↦ 1) := by
  obtain ⟨_, _, _, hg_meas, _, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  rw [isLittleOProb_iff_measureReal]; intro ε_p hε_p
  refine Metric.tendsto_atTop.mpr fun η_p hη_p ↦ eventually_atTop.mp ?_
  have hp_rpow : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cd * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  let M_σ : ∀ T, (ℤ → E) → ℝ := fun T ω ↦ univ.sup' univ_nonempty fun l : Fin (p T + 1) ↦
    |sampleAutocovLag (fun i ↦ causalProcess (g T i) i ω) T l.1 - σ T l.1|
  have hMσ_m (T : ℕ) : Measurable (M_σ T) := measurable_sup'_of univ_nonempty fun l _ ↦
    ((measurable_sampleAutocovLag_of (fun i ↦ measurable_causalProcess (hg_meas T i ()) i) T
      l.1).sub measurable_const).norm
  let δ₀ : ℝ := min (c / (4 * (Cp + 1))) (1 / Real.sqrt (Cp + 1))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hE0_ev : ∀ᶠ T in atTop, 1 - η_p / 6 ≤ (Measure.infinitePi (μ T)).real {ω | |M_σ T ω| ≤ δ₀} :=
    (tendsto_probReal_le_of_isBigOProb_rpow_neg (by norm_num : -(1 / 2 : ℝ) < 0) hδ₀_pos
      (by simpa only [mul_zero, zero_div, add_zero, zero_sub] using
        isBigOProb_sup'_sampleAutocovLag_sub hm hα le_rfl hX hstat p hp_rpow)
      hMσ_m).eventually (Ici_mem_nhds (by linarith : 1 - η_p / 6 < 1))
  obtain ⟨A₁, hA₁, E₁, hE1_m, hE1_ev, hQ1_ev⟩ := exists_goodEvent_bootResidualSum_tail_le
    (βX := 0) (αp := 0) (γN := 1) hK hk hm hα le_rfl (by norm_num) hX hstat p hp_rpow
    (fun T ↦ T) ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ (fun _ ↦ univ)
    (fun _ ↦ univ_nonempty) ⟨Cp + 1, by linarith, hp_ev.mono fun T hT ↦ by
      simp only [card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Real.rpow_zero, mul_one]
      linarith⟩ (fun _ l ↦ l) (fun T l ↦ Icc (l.1 + 1) T)
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩)
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨by have := (mem_Icc.mp hi).1; omega, (mem_Icc.mp hi).2⟩)
    (fun T ↦ (T : ℝ)⁻¹) (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
    (by positivity : 0 < ε_p / 2) (by positivity : 0 < η_p / 6)
  let d₂ : ℕ → ℕ := fun T ↦ (p T + 1) * (p T + 1)
  let lag₂ : ∀ T, Fin (d₂ T + 1) → Fin (d₂ T + 1) := fun T q ↦ ⟨min (q.1 / (p T + 1)) (p T),
    lt_of_le_of_lt (min_le_right _ _) (Nat.lt_succ_of_le (by dsimp [d₂]; nlinarith))⟩
  let s_i₂ : ∀ T, Fin (d₂ T + 1) → Finset ℕ := fun T q ↦ Icc 1 (min (min (q.1 % (p T + 1)) (p T)) T)
  obtain ⟨A₂, hA₂, E₂, hE2_m, hE2_ev, hQ2_ev⟩ := exists_goodEvent_bootResidualSum_tail_le
    (βX := 0) (αp := 0) (γN := 0) hK hk hm hα le_rfl (by norm_num) hX hstat d₂ ⟨(Cp + 1) ^ 2, by
      positivity, hp_ev.mono fun T hT ↦ by
        simp only [d₂, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.rpow_zero, mul_one]
        nlinarith⟩
    p hp_rpow (fun _ ↦ univ) (fun _ ↦ univ_nonempty) ⟨(Cp + 1) ^ 2 + 1, by positivity, hp_ev.mono
      fun T hT ↦ by
        simp only [card_univ, Fintype.card_fin, d₂, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          Real.rpow_zero, mul_one]
        nlinarith⟩ lag₂ s_i₂
    (fun _ _ _ hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans
      ((min_le_left _ _).trans (min_le_right _ _))⟩) (fun _ _ _ hi ↦ mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (min_le_right _ _)⟩) (fun T ↦ (Real.sqrt T)⁻¹)
    (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity : 0 < ε_p / 2)
    (by positivity : 0 < η_p / 6)
  let u : ℕ → ℝ := fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))
  let z : ℕ → ℝ := fun T ↦ (max 0 (u T)) ^ (1 / 4 : ℝ)
  let b_r : ℕ → ℝ := fun T ↦ Real.sqrt (k T) * (T : ℝ) ^ (-(1 / 2 : ℝ))
  let δ₁ : ℕ → ℝ := fun T ↦ A₁ * ((T : ℝ)⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (1 / 2 + 6 * 0 / m))
  let δ₂ : ℕ → ℝ := fun T ↦
    A₂ * ((Real.sqrt (T : ℝ))⁻¹ * Real.sqrt (k T) * (T : ℝ) ^ (0 / 2 + 6 * 0 / m))
  let G : ℝ := Real.sqrt Cp * Cσ + 1; let B₀ : ℝ := 2 * c⁻¹ + 2 * (2 * c⁻¹) ^ 2 * G
  let K₁ : ℝ := 16 * c⁻¹ ^ 2 * Cp * Real.sqrt Cp + 64 * c⁻¹ ^ 3 * Cp ^ 2 * G
  have hrate : ∀ᶠ T : ℕ in atTop, (2 * c⁻¹) * (2 * Cp * δ₁ T) ≤ 1 / 2 ∧
      K₁ * (Real.sqrt (T : ℝ) * δ₁ T ^ 2) + 2 * (Cp + 1) * B₀ * δ₂ T ≤ η T := by
    have hu : Tendsto (fun T ↦ max 0 (u T)) atTop (𝓝 0) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (0 : ℝ))).max hk_lim
    have hz_lim : Tendsto z atTop (𝓝 0) := by
      simpa [z, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        hu.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
    have hz2 : Tendsto (fun T ↦ (2 * c⁻¹) * (2 * Cp * (A₁ * z T ^ 2))) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        (((hz_lim.pow 2).const_mul A₁).const_mul (2 * Cp)).const_mul (2 * c⁻¹)
    have hcoef : Tendsto (fun T ↦ K₁ * A₁ ^ 2 * z T ^ 3 + 2 * (Cp + 1) * B₀ * A₂ * z T)
        atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, add_zero] using
        ((hz_lim.pow 3).const_mul (K₁ * A₁ ^ 2)).add (hz_lim.const_mul (2 * (Cp + 1) * B₀ * A₂))
    filter_upwards [eventually_ge_atTop 1, hk.eventually_ge_atTop 2, hz2.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)), hcoef.eventually (gt_mem_nhds one_pos)]
      with T hT1 hk2 hlt1 hlt2
    have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
    have hup : 0 < u T := mul_pos (by linarith) (Real.rpow_pos_of_pos hTp _)
    have h1 : δ₁ T = A₁ * b_r T := by
      dsimp only [δ₁, b_r]; rw [mul_zero, zero_div, add_zero, mul_comm (T : ℝ)⁻¹ _, mul_assoc,
        ← Real.rpow_neg_one, ← Real.rpow_add hTp]; norm_num
    have h2 : δ₂ T = A₂ * b_r T := by
      dsimp only [δ₂, b_r]; rw [zero_div, mul_zero, zero_div, add_zero, Real.rpow_zero, mul_one,
        mul_comm (Real.sqrt T)⁻¹ _, Real.sqrt_eq_rpow (T : ℝ), ← Real.rpow_neg hTp.le]
    have hb : b_r T ≤ z T ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1)
        (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 4))) (Real.sqrt_nonneg _)).trans_eq ?_
      dsimp only [z, u]; rw [max_eq_right hup.le, ← Real.rpow_natCast, ← Real.rpow_mul hup.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.mul_rpow (by linarith)
        (by positivity), ← Real.sqrt_eq_rpow (k T), ← Real.rpow_mul hTp.le]; congr 2; norm_num
    have hz4 : z T ^ 4 = u T := by
      dsimp only [z]; rw [max_eq_right hup.le, ← Real.rpow_natCast, ← Real.rpow_mul hup.le]
      norm_num
    have hsq_b : Real.sqrt (T : ℝ) * b_r T ^ 2 = u T := by
      dsimp only [b_r, u]; rw [mul_pow, Real.sq_sqrt (by linarith), Real.sqrt_eq_rpow (T : ℝ),
        ← Real.rpow_natCast ((T : ℝ) ^ _) 2, ← Real.rpow_mul hTp.le,
        mul_left_comm ((T : ℝ) ^ (1 / 2 : ℝ)) (k T), ← Real.rpow_add hTp]; congr 2; norm_num
    have hz_le : z T ≤ η T := (hη T).symm ▸ Real.rpow_le_rpow (le_max_left _ _)
      (max_le_max_left 0 (le_add_of_nonneg_left (kernelBiasRate_pos (by linarith)).le))
      (by norm_num)
    refine ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 ▸
      mul_le_mul_of_nonneg_left hb hA₁.le) (by positivity)) (by positivity)).trans hlt1.le, ?_⟩
    have hstep : K₁ * (Real.sqrt (T : ℝ) * δ₁ T ^ 2) + 2 * (Cp + 1) * B₀ * δ₂ T ≤
        (K₁ * A₁ ^ 2 * z T ^ 3 + 2 * (Cp + 1) * B₀ * A₂ * z T) * z T := by
      rw [h1, h2, mul_pow, ← mul_assoc (Real.sqrt T), mul_comm (Real.sqrt _) (A₁ ^ 2),
        mul_assoc (A₁ ^ 2), hsq_b, ← hz4]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
        hA₂.le) (by positivity))).trans_eq (by ring)
    exact hstep.trans ((mul_le_mul hlt2.le hz_le (by dsimp only [z]; positivity)
      zero_le_one).trans_eq (one_mul _))
  filter_upwards [eventually_ge_atTop 1, hp_ev, hσ_le, heig, hE0_ev, hE1_ev, hE2_ev, hQ1_ev,
    hQ2_ev, hrate] with T hT1 hpT hσlT heigT hE0 hE1 hE2 hQ1 hQ2 ⟨hsmall, hr_le⟩
  set P := Measure.infinitePi (μ T); set Q := bootstrapMultiplierMeasure K (k T) T
  let E₀ : Set (ℤ → E) := {ω | |M_σ T ω| ≤ δ₀}
  have hE0_m : MeasurableSet E₀ := (hMσ_m T).norm measurableSet_Iic
  have hEbad : P.real (E₀ ∩ E₁ T ∩ E₂ T)ᶜ ≤ η_p / 2 := by
    rw [Set.compl_inter, Set.compl_inter]
    refine (measureReal_union_le _ _).trans
      ((add_le_add (measureReal_union_le _ _) le_rfl).trans ?_)
    rw [probReal_compl_eq_one_sub hE0_m, probReal_compl_eq_one_sub (hE1_m T),
      probReal_compl_eq_one_sub (hE2_m T)]
    linarith
  have hPiece2_good (ω : ℤ → E) (hω : ω ∈ E₀ ∩ E₁ T ∩ E₂ T) : Q.real {ε | η T <
      |bootARCoeffsRoot (fun i ↦ causalProcess (g T i) i ω) T (p T) ε -
        univ.sup' univ_nonempty (fun j : Fin (p T) ↦ |U T ω ε j|)|} ≤ ε_p := by
    rcases hω with ⟨⟨hω0, hω1⟩, hω2⟩; let X : ℤ → ℝ := fun i ↦ causalProcess (g T i) i ω
    let F1 (ε' : EuclideanSpace ℝ (Fin T)) (l : Fin (p T + 1)) : ℝ := |(T : ℝ)⁻¹ *
      ∑ i ∈ Icc (l.1 + 1) T, if hi : i - 1 < T then secondOrderResidual X T l.1 i * ε' ⟨i - 1, hi⟩
        else 0|
    let F2 (ε' : EuclideanSpace ℝ (Fin T)) (q : Fin (d₂ T + 1)) : ℝ := |(Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ s_i₂ T q, if hi : i - 1 < T then secondOrderResidual X T (lag₂ T q).1 i *
        ε' ⟨i - 1, hi⟩ else 0|
    let Bad1 : Set (EuclideanSpace ℝ (Fin T)) := {ε' | δ₁ T < univ.sup' univ_nonempty (F1 ε')}
    let Bad2 : Set (EuclideanSpace ℝ (Fin T)) := {ε' | δ₂ T < univ.sup' univ_nonempty (F2 ε')}
    have hsub : {ε | η T < |bootARCoeffsRoot X T (p T) ε -
          univ.sup' univ_nonempty (fun j : Fin (p T) ↦ |U T ω ε j|)|} ⊆ Bad1 ∪ Bad2 := by
      intro ε hε; by_contra hnot
      simp only [Bad1, Bad2, Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
      rcases hnot with ⟨hb1, hb2⟩
      have hM_c (l : ℕ) (hl : l ≤ p T) : |sampleAutocovLag X T l - σ T l| ≤ δ₀ := (le_sup' (f :=
        fun r : Fin (p T + 1) ↦ |sampleAutocovLag X T r.1 - σ T r.1|)
        (mem_univ ⟨l, Nat.lt_succ_of_le hl⟩)).trans (abs_le.mp hω0).2
      have hEop_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (toeplitzCovMatrix (p T)
          (sampleAutocovLag X T) - toeplitzCovMatrix (p T) (σ T))‖ ≤ c / 2 := by
        rw [← toeplitzCovMatrix_sub]
        exact (opNorm_toEuclideanCLM_toeplitzCovMatrix_le _ _).trans (((mul_le_mul_of_nonneg_left
          ((sum_le_sum fun l : Fin (p T) ↦ fun _ ↦ hM_c l.1 l.isLt.le).trans_eq (by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])) zero_le_two).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : (p T : ℝ) ≤ Cp + 1)
            (min_le_left _ _ : δ₀ ≤ c / (4 * (Cp + 1))) hδ₀_pos.le (by positivity))
            zero_le_two)).trans_eq (by field_simp [show (Cp + 1 : ℝ) ≠ 0 by linarith]; norm_num))
      have hDγ_le : ‖WithLp.toLp 2
          (lagCovVec (p T) (sampleAutocovLag X T) - lagCovVec (p T) (σ T))‖ ≤ 1 := by
        rw [← lagCovVec_sub]
        exact (norm_toLp_lagCovVec_le' hδ₀_pos.le hM_c).trans ((mul_le_mul (Real.sqrt_le_sqrt
          (by linarith : (p T : ℝ) ≤ Cp + 1)) (min_le_right _ _) hδ₀_pos.le
          (Real.sqrt_nonneg _)).trans_eq (mul_one_div_cancel (Real.sqrt_pos.mpr
            (by positivity)).ne'))
      have hδ1 (l : Fin (p T + 1)) :
          |bootSampleAutocovLag X T ε l.1 - sampleAutocovLag X T l.1| ≤ δ₁ T := by
        rw [bootSampleAutocovLag_sub_eq_sum_Icc]
        exact (le_of_eq (congrArg abs (congrArg ((T : ℝ)⁻¹ * ·) (sum_congr rfl fun _ _ ↦ by
          split_ifs <;> ring)))).trans ((le_sup' (f := F1 ε) (mem_univ l)).trans hb1)
      have hδ2 (l a : Fin (p T + 1)) : |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Icc 1 (min a.1 T),
          if hi : i - 1 < T then secondOrderResidual X T l.1 i * ε ⟨i - 1, hi⟩ else 0| ≤ δ₂ T := by
        let q : Fin (d₂ T + 1) := ⟨l.1 * (p T + 1) + a.1, by
          dsimp [d₂]; nlinarith [l.isLt, a.isLt]⟩
        have hq1 : (lag₂ T q).1 = l.1 := by
          dsimp only [lag₂, q]; rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _),
            Nat.div_eq_of_lt a.isLt, zero_add, min_eq_left (Nat.lt_succ_iff.mp l.isLt)]
        have hq2 : s_i₂ T q = Icc 1 (min a.1 T) := by
          dsimp only [s_i₂, q]; rw [add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt a.isLt, min_eq_left (Nat.lt_succ_iff.mp a.isLt)]
        simpa only [F2, hq1, hq2] using (le_sup' (f := F2 ε) (mem_univ q)).trans hb2
      have hpt := ar_Piece2_pointwise_le hc hCσ hCp hT1 (hp_pos T) hpT X ε (σ T) hσlT heigT
        hEop_le hDγ_le hδ1 hδ2 hsmall
      rw [Set.mem_ofPred_eq, show (univ.sup' univ_nonempty fun j : Fin (p T) ↦ |U T ω ε j|) =
        univ.sup' univ_nonempty fun j : Fin (p T) ↦ |∑ r : Fin T, (if j.1 + 1 ≤ r.1 then
          (Real.sqrt (T : ℝ))⁻¹ * sampleARInfluence X T (p T) j (r.1 + 1) else 0) * ε r| from
        sup'_congr univ_nonempty rfl fun j _ ↦ by rw [hU T ω ε j]] at hε
      exact absurd (hpt.trans hr_le) (not_le.mpr hε)
    have hle_Q := (measureReal_mono (μ := Q) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    dsimp only [X] at hle_Q
    linarith [hle_Q, (show Q.real Bad1 ≤ ε_p / 2 from hQ1 ω hω1),
      (show Q.real Bad2 ≤ ε_p / 2 from hQ2 ω hω2)]
  have hP_le : P.real {ω | ε_p * |(1 : ℝ)| < |Q.real {ε | η T < |bootARCoeffsRoot (fun i ↦
      causalProcess (g T i) i ω) T (p T) ε - univ.sup' univ_nonempty
      (fun j : Fin (p T) ↦ |U T ω ε j|)|}|} ≤ η_p / 2 :=
    (measureReal_mono (s₂ := (E₀ ∩ E₁ T ∩ E₂ T)ᶜ) fun ω hω hgood ↦ by
      simp only [Set.mem_ofPred_eq, abs_one, mul_one, abs_of_nonneg (measureReal_nonneg (μ := Q))]
        at hω
      exact absurd (hPiece2_good ω hgood) (not_le.mpr hω)).trans hEbad
  dsimp only [P, Q] at hP_le; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact lt_of_le_of_lt hP_le (half_lt_self hη_p)

/-- **Theorem 4(iii)** (`\label{thm.bootstrap}`, `\eqref{eq.Boot_delta_a}`): conditional
Kolmogorov consistency `o_p(1)` for `bootARCoeffsRoot` under bounded lag order `p T = O(1)`,
uniformly positive population Toeplitz spectrum `c ≤ λ_min(Σ_T)`, and `k T * T^(-1/2) → 0`. -/
theorem bootARCoeffsRoot_kolmogorov_isLittleOProb
    {E : Type*} [MeasurableSpace E] {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {m α c C : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c)
    (hC : 0 < C) (hX : IsShortRangeDependentScalar μ g m α) (hstat : ∀ T, IsWeaklyStationary
      (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T))) (p : ℕ → ℕ)
    (hp_pos : ∀ T, 1 ≤ p T) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) (heig :
      ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T) (fun k ↦
        autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T))
          (k : ℤ))).eigenvalues i)
    (hvar : ∀ᶠ T in atTop, ∀ j : Fin (p T), C ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), arInfluence (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (p T) i j ω) 2 (Measure.infinitePi (μ T))).toReal)
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)) :
    let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | bootARCoeffsRoot (fun i ↦ causalProcess (g T i) i ω) T (p T) ε ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i (j : Fin (p T)) ↦ arInfluence (fun r ↦ causalProcess (g T r) r)
            (Measure.infinitePi (μ T)) (p T) i j) T)).real {y : EuclideanSpace ℝ (Fin (p T)) |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) (fun _ ↦ 1) := by
  let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
  obtain ⟨_, _, _, _, _, hmean_all, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp (isShortRangeDependentScalar_iff.mp hX)
  obtain ⟨Cσ, hCσ, hσ_ev⟩ := autocovariance_decay_of_shortRangeDependent hX hstat
  obtain ⟨Cp, hCp, hp_ev⟩ := hp_bdd
  have hp_rpow : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cd * (T : ℝ) ^ (0 : ℝ) :=
    ⟨Cp, hCp, hp_ev.mono fun T hT ↦ by simpa only [Real.rpow_zero, mul_one] using hT⟩
  let σ : ℕ → ℕ → ℝ := fun T l ↦
    autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (l : ℤ)
  have hσ_le : ∀ᶠ T in atTop, ∀ l : ℕ, |σ T l| ≤ Cσ := hσ_ev.mono fun T hT l ↦
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (by
      linarith [Nat.cast_nonneg (α := ℝ) l]) (by linarith))).trans (hT l)
  let gZ : ∀ T, ℤ → Fin (p T) → (ℕ → E) → ℝ := fun T i j ↦
    quadraticCombFunctional (g T) (μ T) (p T) (arLinWeight (p T) (σ T) j) i
  have hmrd_Z : IsMediumRangeDependent μ gZ (m / 2) (α - 1) 0 := by
    simpa only [mul_zero] using isMediumRangeDependent_quadraticLinearComb (ι := fun T ↦ Fin (p T))
      hm hα le_rfl hX p hp_rpow (fun T j ↦ arLinWeight (p T) (σ T) j) ⟨Real.sqrt (Cp + 1) *
        (c⁻¹ + 2 * c⁻¹ ^ 2 * (Real.sqrt Cp * Cσ)), by positivity, (hp_ev.and (hσ_le.and
        heig)).mono fun T ⟨hpT, hσT, heigT⟩ j ↦ (sum_sq_arLinWeight_le hc hCσ (fun k _ ↦ hσT k)
        heigT j).trans (by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          exact mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hpT) hCσ) (by positivity))) 2)
            (sq_nonneg _) (by positivity))⟩
  have hmem_ar (T : ℕ) (i : ℤ) (j : Fin (p T)) : MemLp (fun ω ↦ arInfluence (fun r ↦
      causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j ω) 2
      (Measure.infinitePi (μ T)) := (show (fun ω ↦ arInfluence (fun r ↦ causalProcess (g T r) r)
      (Measure.infinitePi (μ T)) (p T) i j ω) = causalProcess (gZ T i j) i from funext fun ω ↦
      (causalProcess_arLinWeight_eq_arInfluence (p T) j (hstat T) (hmean_all T 0 ()) i ω).symm) ▸
      ((isMediumRangeDependent_iff.mp hmrd_Z).2.2.2.2.1 T i j).mono_exponent (by
        simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ m / 2 by linarith))
  let S₁ : ∀ T, Matrix (Fin (p T)) (Fin (p T)) ℝ := fun T ↦ normalizedSumCovMatrix
    (Measure.infinitePi (μ T)) (fun i (j : Fin (p T)) ↦ arInfluence (fun r ↦
      causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j) T
  have hS₁_psd : ∀ᶠ T in atTop, (S₁ T).PosSemidef := Eventually.of_forall fun T ↦
    posSemidef_normalizedSumCovMatrix _ T fun i _ j ↦ hmem_ar T i j
  have hdiag_lo : ∀ᶠ T in atTop, ∀ j : Fin (p T), C ≤ Real.sqrt (S₁ T j j) :=
    (eventually_ge_atTop 1).and hvar |>.mono fun T ⟨hT1, hvarT⟩ j ↦ by
      rw [sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm _ hT1 j fun i _ ↦ hmem_ar T i j]
      exact hvarT j
  obtain ⟨CL, hCL, hdiag_hi⟩ := sqrt_normalizedSumCovMatrix_diag_le_of_mrd hm hmrd_Z (fun _ j ↦ j)
    (fun T i (j : Fin (p T)) ↦ arInfluence (fun r ↦ causalProcess (g T r) r)
      (Measure.infinitePi (μ T)) (p T) i j) (fun T i j ω ↦
      (causalProcess_arLinWeight_eq_arInfluence (p T) j (hstat T) (hmean_all T 0 ()) i ω).symm)
  let U : ∀ T, (ℤ → E) → EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin (p T)) := fun T ω ε ↦
    WithLp.toLp 2 (fun j : Fin (p T) ↦ ∑ r : Fin T, (if j.1 + 1 ≤ r.1 then (Real.sqrt (T : ℝ))⁻¹ *
      sampleARInfluence (fun t ↦ causalProcess (g T t) t ω) T (p T) j (r.1 + 1) else 0) * ε r)
  let η : ℕ → ℝ := fun T ↦
    (max 0 (kernelBiasRate α (k T) + k T * (T : ℝ) ^ (-(1 / 2 : ℝ)))) ^ (1 / 4 : ℝ)
  have hs_nn (f : ℝ → ℝ) : 0 ≤ sSup (Set.range fun x ↦ |f x|) :=
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  refine isLittleOProb_of_le_eventually (isLittleOProb_add (isLittleOProb_add
    (ar_Piece1_isLittleOProb hK hk hm hα hc hC hCp hCL hX hstat p hp_pos hp_ev heig hk_lim S₁ rfl
      hS₁_psd hdiag_lo hdiag_hi U (fun _ _ _ _ ↦ rfl))
    (ar_Piece2_isLittleOProb hK hk hm hα hc hCσ hCp hX hstat hσ_le p hp_pos hp_ev heig hk_lim U
      (fun _ _ _ _ ↦ rfl) η (fun _ ↦ rfl)))
    (isLittleOProb_of_tendsto_zero (P := fun T ↦ Measure.infinitePi (μ T))
      (ar_antiConc_tendsto_zero hC hα hS₁_psd hdiag_lo hdiag_hi
        (hp_ev.mono fun T hT ↦ by simpa only [Fintype.card_fin] using hT) hk hk_lim)))
    (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ by
      rw [abs_of_nonneg (hs_nn _), abs_of_nonneg (add_nonneg (add_nonneg (hs_nn _)
        measureReal_nonneg) (hs_nn _))]
      exact kolmogorov_sSup_sub_le_three_pieces (bootstrapMultiplierMeasure K (k T) T)
        (multivariateGaussian 0 (S₁ T)) (η := η T) (bootARCoeffsRoot (fun i ↦
        causalProcess (g T i) i ω) T (p T)) (fun ε ↦ univ.sup' univ_nonempty fun j : Fin (p T) ↦
        |U T ω ε j|) (fun y : EuclideanSpace ℝ (Fin (p T)) ↦
          univ.sup' univ_nonempty fun j ↦ |y j|))

/-- **`HasLaw` companion to Theorem 4(iii)** (`\eqref{eq.Boot_delta_a}`). -/
theorem bootARCoeffsRoot_kolmogorov_isLittleOProb_hasLaw
    {E : Type*} [MeasurableSpace E] {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)]
    {P' : ∀ T, Measure (Ω' T)} {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {K : ℝ → ℝ} (hK : IsLagWindowKernel K) {k : ℕ → ℝ}
    (hk : Tendsto k atTop atTop) {m α c C : ℝ} (hm : 8 ≤ m) (hα : 2 < α) (hc : 0 < c)
    (hC : 0 < C) (hX : IsShortRangeDependentScalar μ g m α) (hstat : ∀ T, IsWeaklyStationary
      (fun i ↦ causalProcess (g T i) i) (Measure.infinitePi (μ T))) (p : ℕ → ℕ)
    (hp_pos : ∀ T, 1 ≤ p T) (hp_bdd : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (p T : ℝ) ≤ Cp) (heig :
      ∀ᶠ T in atTop, ∀ i : Fin (p T), c ≤ (isHermitian_toeplitzCovMatrix (p T) (fun k ↦
        autocovariance (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T))
          (k : ℤ))).eigenvalues i)
    (hvar : ∀ᶠ T in atTop, ∀ j : Fin (p T), C ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), arInfluence (fun r ↦ causalProcess (g T r) r)
        (Measure.infinitePi (μ T)) (p T) i j ω) 2 (Measure.infinitePi (μ T))).toReal)
    (Y : ∀ T, Ω' T → EuclideanSpace ℝ (Fin (p T))) (hY : ∀ T, HasLaw (Y T) (multivariateGaussian 0
      (normalizedSumCovMatrix (Measure.infinitePi (μ T)) (fun i (j : Fin (p T)) ↦ arInfluence
        (fun r ↦ causalProcess (g T r) r) (Measure.infinitePi (μ T)) (p T) i j) T)) (P' T))
    (hk_lim : Tendsto (fun T ↦ k T * (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)) :
    let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
    IsLittleOProb (fun T ↦ Measure.infinitePi (μ T)) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | bootARCoeffsRoot (fun i ↦ causalProcess (g T i) i ω) T (p T) ε ≤ x} -
        (P' T).real {y | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |Y T y j|) ≤ x}|))
      (fun _ ↦ 1) := by
  let _ : ∀ T, Nonempty (Fin (p T)) := fun T ↦ Fin.pos_iff_nonempty.mp (hp_pos T)
  refine isLittleOProb_of_le_eventually (bootARCoeffsRoot_kolmogorov_isLittleOProb hK hk hm hα hc
    hC hX hstat p hp_pos hp_bdd heig hvar hk_lim) (Eventually.of_forall fun T ↦
      Eventually.of_forall fun ω ↦ le_of_eq (congrArg abs (sSup_kolmogorov_hasLaw_congr (hY T))))

/-! ### Section 3: Joint Benchmark Witness for Theorems 2(i)–(ii), 3, and 4(i)–(iii) -/

/-- Joint intended-domain witness showing that all six headline simultaneous Gaussian and
wild-bootstrap inference results — Theorems 2(i)–(ii), 3, and 4(i)–(iii) — hold simultaneously on
the stationary causal Gaussian AR(1) benchmark `ar1BenchmarkFunctional`. -/
theorem joint_secondOrder_inference_ar1Benchmark_witness :
    let P : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1
    let X : ℤ → (ℤ → ℝ) → ℝ := fun i ↦ causalProcess (ar1BenchmarkFunctional i) i
    let K : ℝ → ℝ := fun x ↦ Real.exp (-x ^ 2 / 2)
    let k : ℕ → ℝ := fun T ↦ (T : ℝ) ^ (1 / 4 : ℝ)
    let ℋ : Finset ℕ := {0, 1}; let ℐ : Finset ℕ := {1}
    let _ : Nonempty ↥ℋ := ⟨⟨0, by simp only [ℋ, mem_insert, mem_singleton, true_or]⟩⟩
    let _ : Nonempty ↥ℐ := ⟨⟨1, by simp only [ℐ, mem_singleton]⟩⟩
    have hℋ_ne : ℋ.Nonempty := ⟨0, by simp only [ℋ, mem_insert, mem_singleton, true_or]⟩
    have hℐ_ne : ℐ.Nonempty := ⟨1, by simp only [ℐ, mem_singleton]⟩
    Tendsto (fun T : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Real.sqrt (T : ℝ) * (ℋ.sup' hℋ_ne fun j ↦
          |sampleAutocovLag (fun i ↦ X i ω) T j - autocovariance X P (j : ℤ)|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : ↥ℋ) ↦
          autocovCenteredLag X P i j.1) T)).real {y : EuclideanSpace ℝ ↥ℋ |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Real.sqrt (T : ℝ) * (ℐ.sup' hℐ_ne fun j ↦
          |sampleAutocorrLag (fun i ↦ X i ω) T j -
            autocovariance X P (j : ℤ) / autocovariance X P 0|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : ↥ℐ) ↦
          autocorrInfluence X P i j.1) T)).real {y : EuclideanSpace ℝ ↥ℐ |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Real.sqrt (T : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦
          |sampleARCoeffs (fun i ↦ X i ω) T 1 j - (1 / 2 : ℝ)|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : Fin 1) ↦
          arInfluence X P 1 i j) T)).real {y : EuclideanSpace ℝ (Fin 1) |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) atTop (𝓝 0) ∧
    IsBigOProb (fun _ ↦ P) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | bootAutocovRoot (fun i ↦ X i ω) T ℋ hℋ_ne ε ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : ↥ℋ) ↦
          autocovCenteredLag X P i j.1) T)).real {y : EuclideanSpace ℝ ↥ℋ |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|))
      (fun T : ℕ ↦ (kernelBiasRate (5 / 2) (k T) *
          (T : ℝ) ^ (7 * (5 / 2 : ℝ) * (1 / 200))) ^ ((1 : ℝ) / 6) +
        (k T * (T : ℝ) ^ (8 * (1 / 200 : ℝ) / 20 +
          7 * (5 / 2 : ℝ) * (1 / 200) - 1 / 2)) ^ ((1 : ℝ) / 6)) ∧
    IsLittleOProb (fun _ ↦ P) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | bootAutocorrRoot (fun i ↦ X i ω) T ℐ hℐ_ne ε ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : ↥ℐ) ↦
          autocorrInfluence X P i j.1) T)).real {y : EuclideanSpace ℝ ↥ℐ |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) (fun _ ↦ 1) ∧
    IsLittleOProb (fun _ ↦ P) (fun T ω ↦ sSup (Set.range fun x : ℝ ↦
      |(bootstrapMultiplierMeasure K (k T) T).real
          {ε | bootARCoeffsRoot (fun i ↦ X i ω) T 1 ε ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix P (fun i (j : Fin 1) ↦
          arInfluence X P 1 i j) T)).real {y : EuclideanSpace ℝ (Fin 1) |
            Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |y j|) ≤ x}|)) (fun _ ↦ 1) := by
  intro P X K k ℋ ℐ _ _ hℋ_ne hℐ_ne
  have hk : Tendsto k atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hX := isShortRangeDependentScalar_ar1BenchmarkFunctional
  have hstat : ∀ _ : ℕ, IsWeaklyStationary X P := fun _ ↦ isWeaklyStationary_ar1Benchmark
  have hd : ∃ Cd ≥ 0, ∀ᶠ T : ℕ in atTop, ((1 : ℕ) : ℝ) ≤ Cd * (T : ℝ) ^ (1 / 200 : ℝ) :=
    ⟨1, zero_le_one, (eventually_ge_atTop 1).mono fun T hT1 ↦ (by
      simpa using Real.one_le_rpow (by exact_mod_cast hT1) (by norm_num : (0 : ℝ) ≤ 1 / 200))⟩
  have hexp : GaussianApproxExponentCond 20 (5 / 2) (1 / 200) (1 / 200) (1 / 6) (1 / 2) := by
    rw [gaussianApproxExponentCond_iff]; norm_num
  have hσ0 : ∀ᶠ _ : ℕ in atTop, (1 / 2 : ℝ) ≤ autocovariance X P 0 := Eventually.of_forall fun _ ↦
    by rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, autocovariance_ar1Benchmark]; norm_num
  have heig : ∀ᶠ _ : ℕ in atTop, ∀ i : Fin 1, (1 / 2 : ℝ) ≤ (isHermitian_toeplitzCovMatrix 1
      (fun l ↦ autocovariance X P (l : ℤ))).eigenvalues i := Eventually.of_forall fun _ i ↦
    (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (eigenvalues_toeplitzCovMatrix_ar1Benchmark i)
  have hvar1 : ∀ᶠ T : ℕ in atTop, ∀ j ∈ ℋ, (1 / 2 : ℝ) ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), autocovCenteredLag X P i j ω) 2 P).toReal :=
    eventually_var_autocovCenteredLag_ar1Benchmark.mono fun _ hT j hj ↦
      (hT j (by simp only [ℋ, mem_insert, mem_singleton] at hj; omega)).le
  have hvar2 : ∀ᶠ T : ℕ in atTop, ∀ j ∈ ℐ, (1 / 2 : ℝ) ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
      ∑ i ∈ Icc (1 : ℤ) (T : ℤ), autocorrInfluence X P i j ω) 2 P).toReal :=
    eventually_var_autocorrInfluence_ar1Benchmark.mono fun _ hT j hj ↦ by
      simp only [ℐ, mem_singleton] at hj; subst hj; exact hT.le
  have hvar3 : ∀ᶠ T : ℕ in atTop, ∀ j : Fin 1, (1 / 2 : ℝ) ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹
      * ∑ i ∈ Icc (1 : ℤ) (T : ℤ), arInfluence X P 1 i j ω) 2 P).toReal :=
    eventually_var_arInfluence_ar1Benchmark.mono fun _ hT j ↦ (hT j).le
  have hpow (e : ℝ) (he : 1 / 4 + e < 0) : Tendsto (fun T : ℕ ↦ k T * (T : ℝ) ^ e) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < -(1 / 4 + e))).comp tendsto_natCast_atTop_atTop
      ).congr' ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
        dsimp only [Function.comp_def, k]; rw [← Real.rpow_add (by exact_mod_cast hT1)]; congr 1
        ring)
  have hv_lim : Tendsto (fun T : ℕ ↦
      kernelBiasRate (5 / 2) (k T) * (T : ℝ) ^ (7 * (5 / 2 : ℝ) * (1 / 200))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 80)).comp
      tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun T hT1 ↦ by
        have hTp : (0 : ℝ) < T := by exact_mod_cast hT1
        dsimp only [Function.comp_def, k]; rw [kernelBiasRate_of_lt_three (by norm_num),
          ← Real.rpow_mul hTp.le, ← Real.rpow_add hTp]; congr 1; norm_num)
  have hℋ_le : ∀ _ : ℕ, ∀ j ∈ ℋ, j ≤ 1 := fun _ j hj ↦ by
    simp only [ℋ, mem_insert, mem_singleton] at hj; omega
  have hℐ_mem : ∀ _ : ℕ, ∀ j ∈ ℐ, 1 ≤ j ∧ j ≤ 1 := fun _ j hj ↦ by
    simp only [ℐ, mem_singleton] at hj; omega
  have hp1 : ∃ Cp ≥ 0, ∀ᶠ _ : ℕ in atTop, ((1 : ℕ) : ℝ) ≤ Cp :=
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by norm_num⟩
  exact ⟨simultaneous_autocov_gaussian_approx (by norm_num) (by norm_num) (by norm_num) hX hstat
    (fun _ ↦ 1) (Eventually.of_forall fun _ ↦ le_rfl) hd (fun _ ↦ ℋ) (fun _ ↦ hℋ_ne) hℋ_le hexp
    hvar1, simultaneous_autocorr_gaussian_approx (by norm_num) (by norm_num) (by norm_num) hX hstat
    hσ0 (fun _ ↦ 1) hd (fun _ ↦ ℐ) (fun _ ↦ hℐ_ne) hℐ_mem hexp hvar2,
    simultaneous_ar_gaussian_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX hstat
    (fun _ ↦ 1) (fun _ ↦ le_rfl) hp1 heig (fun _ _ ↦ 1 / 2)
    (Eventually.of_forall fun _ ↦ isARCoeffs_ar1Benchmark) hvar3,
    bootAutocovRoot_kolmogorov_isBigOProb isLagWindowKernel_gaussian hk (by norm_num) (by norm_num)
    (by norm_num) hX hstat (fun _ ↦ 1) (Eventually.of_forall fun _ ↦ le_rfl) hd (fun _ ↦ ℋ)
    (fun _ ↦ hℋ_ne) hℋ_le hexp hvar1 hv_lim (hpow _ (by norm_num)),
    bootAutocorrRoot_kolmogorov_isLittleOProb isLagWindowKernel_gaussian hk (by norm_num)
    (by norm_num) (by norm_num) hX hstat hσ0 (fun _ ↦ 1) hd (fun _ ↦ ℐ) (fun _ ↦ hℐ_ne) hℐ_mem
    hexp hvar2 hv_lim (hpow _ (by norm_num)), bootARCoeffsRoot_kolmogorov_isLittleOProb
    isLagWindowKernel_gaussian hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX hstat
    (fun _ ↦ 1) (fun _ ↦ le_rfl) hp1 heig hvar3 (hpow _ (by norm_num))⟩

end Papers.arxiv_2110_14067
