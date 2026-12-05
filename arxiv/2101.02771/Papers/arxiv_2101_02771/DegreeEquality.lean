/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.ZeroSumBounds

/-!
# Equality of Selberg Degrees under Thin-Prime Agreement

Unconditional proof of degree equality $d_F = d_G$ (`degree_eq_of_thin_prime_agree`) for
Selberg-class $L$-functions $F, G \in \mathcal{S}$ satisfying $a_F(p) = a_G(p)$ outside a thin prime
set $E$, cited in Michael Farmer, *"Strong multiplicity one for the Selberg class"*
(`arXiv:2101.02771`, Section 3, after Soundararajan 2004). Rather than invoking an
external citation, this module establishes $d_F = d_G$ directly from the explicit-formula estimates
already proved under standard Lean axioms by integrating
`Z_F(t, L, 3) - Z_G(t, L, 3) = (H_F - H_G) - (D_F - D_G)` over the unconditional good set
`[T, 2T] \ badZeroSet` with `L = K * log T`.

## Main declarations

- `Papers.«arxiv-2101.02771».degree_eq_of_thin_prime_agree`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 3 ("$d_F = d_G$"): `degree_eq_of_thin_prime_agree`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass

noncomputable section

private lemma goodSet_dirichlet_integral_le_of_sq_le {f : ℝ → ℝ} {S T M : ℝ}
    (hS : 0 < S) (hT : 0 ≤ T) (hs_int : IntegrableOn f (Set.Icc T (2 * T)))
    (hs_sq_int : IntegrableOn (fun t ↦ f t ^ 2) (Set.Icc T (2 * T)))
    (hs_sq : ∫ t in T..(2 * T), f t ^ 2 ≤ M)
    {badSet : Set ℝ} (hbad_meas : MeasurableSet badSet) :
    ∫ t in Set.Icc T (2 * T) \ badSet, f t ≤
      (volume.real (Set.Icc T (2 * T) \ badSet) * S ^ 2 + M) / (2 * S) := by
  let goodSet : Set ℝ := Set.Icc T (2 * T) \ badSet
  have hgood_meas : MeasurableSet goodSet := measurableSet_Icc.diff hbad_meas
  have hgood_ne_top : volume goodSet ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hf_good : IntegrableOn f goodSet := hs_int.mono_set Set.sdiff_subset
  have hsq_good : IntegrableOn (fun t ↦ f t ^ 2) goodSet := hs_sq_int.mono_set Set.sdiff_subset
  have hrhs_good : IntegrableOn (fun t ↦ S ^ 2 + f t ^ 2) goodSet :=
    (integrableOn_const hgood_ne_top).add hsq_good
  have hlhs_good : IntegrableOn (fun t ↦ 2 * S * f t) goodSet := hf_good.const_mul (2 * S)
  have hmono : ∫ t in goodSet, 2 * S * f t ≤ ∫ t in goodSet, S ^ 2 + f t ^ 2 :=
    setIntegral_mono_on hlhs_good hrhs_good hgood_meas fun t _ ↦ by
      nlinarith [sq_nonneg (S - f t)]
  have hsq_icc : ∫ t in goodSet, f t ^ 2 ≤ M := by
    calc ∫ t in goodSet, f t ^ 2
        ≤ ∫ t in Set.Icc T (2 * T), f t ^ 2 :=
          setIntegral_mono_set hs_sq_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Set.sdiff_subset (s := Set.Icc T (2 * T)) (t := badSet)).eventuallySubset
      _ = ∫ t in Set.Ioc T (2 * T), f t ^ 2 := integral_Icc_eq_integral_Ioc
      _ = ∫ t in T..(2 * T), f t ^ 2 := (intervalIntegral.integral_of_le (by linarith)).symm
      _ ≤ M := hs_sq
  rw [integral_const_mul, integral_add (integrableOn_const hgood_ne_top) hsq_good,
    setIntegral_const, smul_eq_mul] at hmono
  have h2S : 0 < 2 * S := by linarith
  exact (le_div_iff₀' h2S).mpr (hmono.trans (add_le_add le_rfl hsq_icc))

private lemma degree_archimedean_goodSet_lb {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass)
    {C_HF C_HG T L : ℝ} (hCHF : 0 < C_HF) (hCHG : 0 < C_HG)
    (hHF : ∀ {T' t L' : ℝ} {μ : ℕ}, 4 ≤ T' → t ∈ Set.Icc T' (2 * T') → 3 ≤ μ → 4 ≤ L' →
      2 * (μ : ℝ) ≤ L' * T' → (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L' * T' / 2 →
      ‖archimedeanTerm F t L' (μ : ℝ) -
          (farmerKernel (μ : ℝ) 0 : ℂ) * ((F.degree * Real.log T' / L' : ℝ) : ℂ)‖ ≤
        C_HF * farmerErrorE (μ : ℝ) T' / L')
    (hHG : ∀ {T' t L' : ℝ} {μ : ℕ}, 4 ≤ T' → t ∈ Set.Icc T' (2 * T') → 3 ≤ μ → 4 ≤ L' →
      2 * (μ : ℝ) ≤ L' * T' → (μ : ℝ) ^ (1 / 4 : ℝ) ≤ L' * T' / 2 →
      ‖archimedeanTerm G t L' (μ : ℝ) -
          (farmerKernel (μ : ℝ) 0 : ℂ) * ((G.degree * Real.log T' / L' : ℝ) : ℂ)‖ ≤
        C_HG * farmerErrorE (μ : ℝ) T' / L')
    (hT16 : 16 ≤ T) (hL4 : 4 ≤ L)
    {goodSet : Set ℝ} (hgood_sub : goodSet ⊆ Set.Icc T (2 * T))
    (hgood_meas : MeasurableSet goodSet) (hvol : T / 2 ≤ volume.real goodSet)
    (hc_nn : 0 ≤ farmerKernelNorm (3 : ℝ) * |F.degree - G.degree| * Real.log T -
      (C_HF + C_HG) * (farmerConstC (3 : ℝ) / 4 + 1)) :
    (T / 2) * (farmerKernelNorm (3 : ℝ) * |F.degree - G.degree| * Real.log T -
      (C_HF + C_HG) * (farmerConstC (3 : ℝ) / 4 + 1)) ≤
      ∫ t in goodSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖ := by
  let g₀ : ℝ := farmerKernelNorm (3 : ℝ)
  let C_E : ℝ := farmerConstC (3 : ℝ) / 4 + 1
  let c_lb : ℝ := g₀ * |F.degree - G.degree| * Real.log T - (C_HF + C_HG) * C_E
  have hT_pos : 0 < T := by linarith
  have hL_pos : 0 < L := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hg₀ : 0 < g₀ := farmerKernelNorm_pos (by norm_num)
  have hgood_ne_top : volume goodSet ≠ ⊤ :=
    ((measure_mono hgood_sub).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have h3_rpow : ((3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ L * T / 2 := by
    have h3 : ((3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
    nlinarith only [hT16, hL4, h3]
  have h2mu_LT : 2 * ((3 : ℕ) : ℝ) ≤ L * T := by
    have : (6 : ℝ) ≤ L * T := by nlinarith only [hT16, hL4]
    norm_num; linarith only [this]
  have hCE_bound : farmerErrorE ((3 : ℕ) : ℝ) T ≤ C_E := by
    rw [farmerErrorE_def]
    have hC3 : farmerConstC ((3 : ℕ) : ℝ) = farmerConstC (3 : ℝ) := by norm_num
    rw [hC3]
    have h1 : farmerConstC (3 : ℝ) / T ≤ farmerConstC (3 : ℝ) / 4 :=
      div_le_div_of_nonneg_left (farmerConstC_pos (by norm_num)).le (by norm_num) (by linarith)
    dsimp only [C_E]; linarith only [h1]
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      c_lb ≤ ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖ := by
    intro t ht
    have hF_t := hHF (by linarith) ht (by norm_num : 3 ≤ 3) hL4 h2mu_LT h3_rpow
    have hG_t := hHG (by linarith) ht (by norm_num : 3 ≤ 3) hL4 h2mu_LT h3_rpow
    have hF_L : ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) -
          (farmerKernel (3 : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ))‖ ≤
        C_HF * C_E := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
      have h1 : L * ‖archimedeanTerm F t L ((3 : ℕ) : ℝ) -
            (farmerKernel ((3 : ℕ) : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)‖ ≤
          L * (C_HF * farmerErrorE ((3 : ℕ) : ℝ) T / L) :=
        mul_le_mul_of_nonneg_left hF_t hL_pos.le
      have h2 : L * (C_HF * farmerErrorE ((3 : ℕ) : ℝ) T / L) =
          C_HF * farmerErrorE ((3 : ℕ) : ℝ) T := by field_simp [hL_pos.ne']
      calc L * ‖archimedeanTerm F t L (3 : ℝ) -
              (farmerKernel (3 : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)‖
          ≤ C_HF * farmerErrorE ((3 : ℕ) : ℝ) T := by norm_num at h1 ⊢; linarith only [h1, h2]
        _ ≤ C_HF * C_E := mul_le_mul_of_nonneg_left hCE_bound hCHF.le
    have hG_L : ‖(L : ℂ) * (archimedeanTerm G t L (3 : ℝ) -
          (farmerKernel (3 : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ))‖ ≤
        C_HG * C_E := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
      have h1 : L * ‖archimedeanTerm G t L ((3 : ℕ) : ℝ) -
            (farmerKernel ((3 : ℕ) : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ)‖ ≤
          L * (C_HG * farmerErrorE ((3 : ℕ) : ℝ) T / L) :=
        mul_le_mul_of_nonneg_left hG_t hL_pos.le
      have h2 : L * (C_HG * farmerErrorE ((3 : ℕ) : ℝ) T / L) =
          C_HG * farmerErrorE ((3 : ℕ) : ℝ) T := by field_simp [hL_pos.ne']
      calc L * ‖archimedeanTerm G t L (3 : ℝ) -
              (farmerKernel (3 : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ)‖
          ≤ C_HG * farmerErrorE ((3 : ℕ) : ℝ) T := by norm_num at h1 ⊢; linarith only [h1, h2]
        _ ≤ C_HG * C_E := mul_le_mul_of_nonneg_left hCE_bound hCHG.le
    let err : ℂ :=
      (L : ℂ) * (archimedeanTerm F t L (3 : ℝ) -
          (farmerKernel (3 : ℝ) 0 : ℂ) * ((F.degree * Real.log T / L : ℝ) : ℂ)) -
        (L : ℂ) * (archimedeanTerm G t L (3 : ℝ) -
          (farmerKernel (3 : ℝ) 0 : ℂ) * ((G.degree * Real.log T / L : ℝ) : ℂ))
    let main : ℂ := ((g₀ * (F.degree - G.degree) * Real.log T : ℝ) : ℂ)
    have hdecomp : (L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ)) =
        main + err := by
      dsimp only [main, err, g₀]; rw [← farmerKernel_zero (3 : ℝ)]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hL_pos.ne']; ring
    have herr_norm : ‖err‖ ≤ (C_HF + C_HG) * C_E :=
      (norm_sub_le _ _).trans ((add_le_add hF_L hG_L).trans_eq (by ring))
    have hmain_norm : ‖main‖ = g₀ * |F.degree - G.degree| * Real.log T := by
      dsimp only [main]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hg₀,
        abs_of_pos hlogT_pos]
    have hrev := norm_sub_le_norm_add main err
    rw [← hdecomp, hmain_norm] at hrev
    dsimp only [c_lb]; linarith only [hrev, herr_norm]
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖)
      (Set.Icc T (2 * T)) :=
    (continuousOn_const.mul
      ((continuousOn_archimedeanTerm hF hT_pos.le hL_pos (by norm_num : 3 ≤ 3)).sub
        (continuousOn_archimedeanTerm hG hT_pos.le hL_pos (by norm_num : 3 ≤ 3)))).norm
  have hconst_int : ∫ _ in goodSet, c_lb ≤
      ∫ t in goodSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖ :=
    setIntegral_mono_on (integrableOn_const hgood_ne_top)
      (hcont.integrableOn_Icc.mono_set hgood_sub) hgood_meas
      fun t ht ↦ hpt t (hgood_sub ht)
  rw [setIntegral_const, smul_eq_mul] at hconst_int
  exact (mul_le_mul_of_nonneg_right hvol hc_nn).trans hconst_int

private lemma degree_zeroSum_goodSet_ub {F G : SelbergLFunction}
    {C_out C_in T W K Δ : ℝ} (hCin : 0 < C_in) (hW : 1 ≤ W) (hK : 1 ≤ K)
    (hT_pos : 0 < T) (hlogT_pos : 0 < Real.log T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hK_sq : 4 * C_in * farmerConstC (3 : ℝ) * W ^ 2 / (farmerKernelNorm (3 : ℝ) * Δ) ≤ K ^ 2)
    (hgΔ : 0 < farmerKernelNorm (3 : ℝ) * Δ)
    (hz : (K * Real.log T) *
        ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound false T),
          ‖zeroSumTerm F t (K * Real.log T) ((3 : ℕ) : ℝ) -
            zeroSumTerm G t (K * Real.log T) ((3 : ℕ) : ℝ)‖ ≤
      C_out * farmerConstC ((3 : ℕ) : ℝ) * T * (K * Real.log T) ^ (1 - ((3 : ℕ) : ℝ)) *
          Real.log T +
        C_in * T * rhoBound false T *
          ∫ y in {y : ℝ | (K * Real.log T) / (W * rhoBound false T) ≤ |y|},
            |farmerFourier ((3 : ℕ) : ℝ) y|)
    (hCout : 0 < C_out) :
    (K * Real.log T) *
        ∫ t in Set.Icc T (2 * T) \ badZeroSet F G T W (rhoBound false T),
          ‖zeroSumTerm F t (K * Real.log T) (3 : ℝ) -
            zeroSumTerm G t (K * Real.log T) (3 : ℝ)‖ ≤
      C_out * farmerConstC (3 : ℝ) * T + (farmerKernelNorm (3 : ℝ) * Δ / 4) * T * Real.log T := by
  let L : ℝ := K * Real.log T
  have hW_pos : 0 < W := by linarith
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := mul_pos hK_pos hlogT_pos
  have hA_eq : L / (W * rhoBound false T) = K / W := by
    rw [rhoBound_def]; simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [L]
    field_simp [hlogT_pos.ne', hW_pos.ne']
  have hA_pos : 0 < L / (W * rhoBound false T) := by rw [hA_eq]; exact div_pos hK_pos hW_pos
  have htail := setIntegral_abs_farmerFourier_le (μ := 3) (by norm_num : 3 ≤ 3) hA_pos
  rw [hA_eq] at htail
  have hpow_le : L ^ (1 - ((3 : ℕ) : ℝ)) * Real.log T ≤ 1 := by
    have hexp : 1 - ((3 : ℕ) : ℝ) = -(2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hL_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hKL : Real.log T ≤ K ^ 2 * (Real.log T) ^ 2 := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have hlog_sq : Real.log T ≤ (Real.log T) ^ 2 := by
        calc Real.log T = 1 * Real.log T := (one_mul _).symm
          _ ≤ Real.log T * Real.log T :=
              mul_le_mul_of_nonneg_right hlogT_ge1 hlogT_pos.le
          _ = (Real.log T) ^ 2 := (sq _).symm
      calc Real.log T ≤ (Real.log T) ^ 2 := hlog_sq
        _ = 1 * (Real.log T) ^ 2 := (one_mul _).symm
        _ ≤ K ^ 2 * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
    have hL2 : Real.log T ≤ L ^ 2 := by dsimp only [L]; rw [mul_pow]; exact hKL
    rw [inv_mul_le_one₀ (pow_pos hL_pos 2)]; exact hL2
  have hterm1 : C_out * farmerConstC ((3 : ℕ) : ℝ) * T * L ^ (1 - ((3 : ℕ) : ℝ)) * Real.log T ≤
      C_out * farmerConstC (3 : ℝ) * T := by
    have hpos1 : 0 ≤ C_out * farmerConstC (3 : ℝ) * T := by
      have := farmerConstC_pos (by norm_num : (0 : ℝ) < 3); positivity
    calc C_out * farmerConstC ((3 : ℕ) : ℝ) * T * L ^ (1 - ((3 : ℕ) : ℝ)) * Real.log T
        = (C_out * farmerConstC (3 : ℝ) * T) * (L ^ (1 - ((3 : ℕ) : ℝ)) * Real.log T) := by
          norm_num; ring
      _ ≤ (C_out * farmerConstC (3 : ℝ) * T) * 1 := mul_le_mul_of_nonneg_left hpow_le hpos1
      _ = C_out * farmerConstC (3 : ℝ) * T := mul_one _
  have htail_bound :
      ∫ y in {y : ℝ | L / (W * rhoBound false T) ≤ |y|}, |farmerFourier ((3 : ℕ) : ℝ) y| ≤
        farmerKernelNorm (3 : ℝ) * Δ / (4 * C_in) := by
    have h2_eq : 2 * farmerConstC ((3 : ℕ) : ℝ) /
          ((((3 : ℕ) : ℝ) - 1) * (K / W) ^ (((3 : ℕ) : ℝ) - 1)) =
        farmerConstC (3 : ℝ) * W ^ 2 / K ^ 2 := by
      have hexp : ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_two]
      have hC3 : farmerConstC ((3 : ℕ) : ℝ) = farmerConstC (3 : ℝ) := by norm_num
      rw [hC3]; field_simp [hK_pos.ne', hW_pos.ne']
    have hdiv_le : farmerConstC (3 : ℝ) * W ^ 2 / K ^ 2 ≤
        farmerKernelNorm (3 : ℝ) * Δ / (4 * C_in) := by
      rw [div_le_div_iff₀ (pow_pos hK_pos 2) (by positivity)]
      have hmul := (div_le_iff₀ hgΔ).mp hK_sq
      linarith only [hmul]
    rw [hA_eq]
    rw [← h2_eq] at hdiv_le
    exact htail.trans hdiv_le
  have hterm2 : C_in * T * rhoBound false T *
        ∫ y in {y : ℝ | L / (W * rhoBound false T) ≤ |y|}, |farmerFourier ((3 : ℕ) : ℝ) y| ≤
      (farmerKernelNorm (3 : ℝ) * Δ / 4) * T * Real.log T := by
    rw [rhoBound_def]; simp only [Bool.false_eq_true, ↓reduceIte]
    calc C_in * T * Real.log T *
          ∫ y in {y : ℝ | L / (W * Real.log T) ≤ |y|}, |farmerFourier ((3 : ℕ) : ℝ) y|
        ≤ C_in * T * Real.log T * (farmerKernelNorm (3 : ℝ) * Δ / (4 * C_in)) := by
          gcongr; simpa [rhoBound_def] using htail_bound
      _ = (farmerKernelNorm (3 : ℝ) * Δ / 4) * T * Real.log T := by field_simp [hCin.ne']
  have hz' := hz.trans (add_le_add hterm1 hterm2)
  simpa only [Nat.cast_ofNat] using hz'

/-- Unconditional equality of Selberg degrees `F.degree = G.degree` (Section 3) whenever
$F, G \in \mathcal{S}$ satisfy $a_F(p) = a_G(p)$ outside a thin prime set $E$. -/
theorem degree_eq_of_thin_prime_agree {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    F.degree = G.degree := by
  by_contra hne
  let Δ : ℝ := |F.degree - G.degree|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hg₀ : 0 < farmerKernelNorm (3 : ℝ) := farmerKernelNorm_pos (by norm_num)
  obtain ⟨C_HF, hCHF, hHF⟩ := norm_archimedeanTerm_sub_le hF
  obtain ⟨C_HG, hCHG, hHG⟩ := norm_archimedeanTerm_sub_le hG
  obtain ⟨C_bad, hCbad, T_b, _, hbad⟩ :=
    volume_real_badZeroSet_le hF hG false (fun h ↦ by cases h)
  obtain ⟨C_out, C_in, hCout, hCin, T_z, _, hgood_Z⟩ :=
    exists_integral_goodSet_zeroSumTerm_sub_le hF hG hE hagree false (fun h ↦ by cases h)
  obtain ⟨C₁, hC₁, hD_all⟩ :=
    intervalIntegral_norm_mul_dirichletTerm_sub_sq_le hF hG hE hagree true (fun h ↦ by cases h)
  let C_E : ℝ := farmerConstC (3 : ℝ) / 4 + 1
  let W : ℝ := max 1 (2 * C_bad)
  have hW_ge1 : 1 ≤ W := le_max_left _ _
  have hW_ge_2C : 2 * C_bad ≤ W := le_max_right _ _
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW_ge1
  let K_arg : ℝ := 4 * C_in * farmerConstC (3 : ℝ) * W ^ 2 / (farmerKernelNorm (3 : ℝ) * Δ)
  have hK_arg_nn : 0 ≤ K_arg := by
    have := farmerConstC_pos (by norm_num : (0 : ℝ) < 3)
    dsimp only [K_arg]; positivity
  let K : ℝ := max 1 (Real.sqrt K_arg + 1)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hK_sq : K_arg ≤ K ^ 2 := by
    have hgt : Real.sqrt K_arg ≤ K :=
      (le_of_lt (lt_add_one _)).trans (le_max_right 1 _)
    calc K_arg = Real.sqrt K_arg ^ 2 := (Real.sq_sqrt hK_arg_nn).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt 2
  let ε : ℝ := 1 / (2 * K)
  have hε : 0 < ε := by positivity
  obtain ⟨C₂, hC₂, hD_sq⟩ := hD_all hε
  let S : ℝ := Real.sqrt (C₁ + C₂)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by linarith only [hC₁, hC₂])
  have hS_sq : S ^ 2 = C₁ + C₂ := Real.sq_sqrt (by linarith only [hC₁, hC₂])
  let M : ℝ := (C_HF + C_HG) * C_E / 2 + C_out * farmerConstC (3 : ℝ) + S
  let T_exp1 : ℝ := Real.exp (4 / K)
  let T_exp2 : ℝ := Real.exp (4 * (M + 1) / (farmerKernelNorm (3 : ℝ) * Δ))
  let T : ℝ := max (max 16 (max T_b T_z)) (max T_exp1 T_exp2)
  have hT16 : 16 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTb : T_b ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hTz : T_z ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hT_exp1 : T_exp1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_exp2 : T_exp2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := by linarith only [hT16]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog16 : (2.76 : ℝ) < Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [hlog2]
    exact (by linarith only [hlog16] : (1 : ℝ) ≤ Real.log 16).trans
      (Real.log_le_log (by norm_num) hT16)
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_ge1]
  have hlogT_L : 4 / K ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT_exp1
  have hlogT_M : 4 * (M + 1) / (farmerKernelNorm (3 : ℝ) * Δ) ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr hT_exp2
  let L : ℝ := K * Real.log T
  have hL4 : 4 ≤ L := by
    calc (4 : ℝ) = K * (4 / K) := by field_simp [hK_pos.ne']
      _ ≤ K * Real.log T := mul_le_mul_of_nonneg_left hlogT_L hK_pos.le
  have hL_pos : 0 < L := by linarith only [hL4]
  let badSet : Set ℝ := badZeroSet F G T W (rhoBound false T)
  let goodSet : Set ℝ := Set.Icc T (2 * T) \ badSet
  have hgood_meas : MeasurableSet goodSet :=
    measurableSet_Icc.diff (measurableSet_badZeroSet hF hG T W (rhoBound false T))
  have hbad_vol : volume.real badSet ≤ T / 2 := by
    have hb := hbad hTb hW_ge1
    have hdiv : C_bad * T / W ≤ T / 2 := by
      rw [div_le_div_iff₀ hW_pos two_pos]; nlinarith only [hW_ge_2C, hT_pos]
    exact hb.trans hdiv
  have hgood_vol_ge : T / 2 ≤ volume.real goodSet := by
    have hdiff := MeasureTheory.measureReal_sdiff
      (badZeroSet_subset_Icc F G T W (rhoBound false T))
      (measurableSet_badZeroSet hF hG T W (rhoBound false T))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hicc : volume.real (Set.Icc T (2 * T)) = T := by
      rw [Real.volume_real_Icc, show 2 * T - T = T by ring, max_eq_left hT_pos.le]
    change volume.real goodSet = volume.real (Set.Icc T (2 * T)) - volume.real badSet at hdiff
    linarith only [hdiff, hicc, hbad_vol]
  have hgood_vol_le : volume.real goodSet ≤ T := by
    have hle := measureReal_mono (Set.sdiff_subset (s := Set.Icc T (2 * T)) (t := badSet))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hicc : volume.real (Set.Icc T (2 * T)) = T := by
      rw [Real.volume_real_Icc, show 2 * T - T = T by ring, max_eq_left hT_pos.le]
    exact hle.trans_eq hicc
  have hc_nn : 0 ≤ farmerKernelNorm (3 : ℝ) * Δ * Real.log T - (C_HF + C_HG) * C_E := by
    have h1 : 4 * (M + 1) ≤ farmerKernelNorm (3 : ℝ) * Δ * Real.log T :=
      (div_le_iff₀' (mul_pos hg₀ hΔ)).mp hlogT_M
    have hCE_pos : 0 < C_E := by
      have := farmerConstC_pos (by norm_num : (0 : ℝ) < 3)
      dsimp only [C_E]; positivity
    have h2 : (C_HF + C_HG) * C_E / 2 ≤ M := by
      have hC3 := farmerConstC_pos (by norm_num : (0 : ℝ) < 3)
      dsimp only [M]; linarith only [mul_nonneg hCout.le hC3.le, hS_pos]
    have h3 : 0 ≤ (C_HF + C_HG) * C_E := mul_nonneg (add_pos hCHF hCHG).le hCE_pos.le
    linarith only [h1, h2, h3]
  have harch_lb := degree_archimedean_goodSet_lb hF hG hCHF hCHG hHF hHG hT16 hL4
    Set.sdiff_subset hgood_meas hgood_vol_ge hc_nn
  have hZ_ub :
      L * ∫ t in goodSet, ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖ ≤
        C_out * farmerConstC (3 : ℝ) * T +
          (farmerKernelNorm (3 : ℝ) * Δ / 4) * T * Real.log T :=
    degree_zeroSum_goodSet_ub hCin hW_ge1 hK_ge1 hT_pos hlogT_pos hlogT_ge1 hK_sq
      (mul_pos hg₀ hΔ) (hgood_Z hTz hL4 hW_ge1 (by norm_num : 3 ≤ 3)) hCout
  have hD_ub :
      ∫ t in goodSet,
          ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ ≤
        S * T := by
    have haux_le_T : auxGrowth true ε L ≤ T := by
      rw [auxGrowth_def]; simp only [↓reduceIte]
      have hεL : ε * L = (1 / 2 : ℝ) * Real.log T := by
        dsimp only [ε, L]; field_simp [hK_pos.ne']
      rw [hεL]
      calc Real.exp ((1 / 2 : ℝ) * Real.log T) ≤ Real.exp (Real.log T) :=
            Real.exp_le_exp.mpr (by linarith only [hlogT_pos])
        _ = T := Real.exp_log hT_pos
    have hsq_M : ∫ t in T..(2 * T),
          ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ ^ 2 ≤
        S ^ 2 * T := by
      have h1 := hD_sq T L (3 : ℝ) (by linarith only [hT16]) hL4 le_rfl
      calc ∫ t in T..(2 * T),
            ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ ^ 2
          ≤ C₁ * T + C₂ * auxGrowth true ε L := h1
        _ ≤ C₁ * T + C₂ * T :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left haux_le_T hC₂.le)
        _ = S ^ 2 * T := by rw [hS_sq]; ring
    have hcont_D : Continuous fun t : ℝ ↦
        ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ :=
      (continuous_const.mul
        ((continuous_dirichletTerm F hL4 (3 : ℝ)).sub
          (continuous_dirichletTerm G hL4 (3 : ℝ)))).norm
    have hcs := goodSet_dirichlet_integral_le_of_sq_le hS_pos hT_pos.le
      hcont_D.continuousOn.integrableOn_Icc (hcont_D.pow 2).continuousOn.integrableOn_Icc
      hsq_M (measurableSet_badZeroSet hF hG T W (rhoBound false T))
    calc ∫ t in goodSet,
          ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖
        ≤ (volume.real goodSet * S ^ 2 + S ^ 2 * T) / (2 * S) := hcs
      _ ≤ (T * S ^ 2 + S ^ 2 * T) / (2 * S) := by gcongr
      _ = S * T := by field_simp [hS_pos.ne']; ring
  have harch_ub :
      ∫ t in goodSet,
          ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖ ≤
        (L * ∫ t in goodSet, ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖) +
          ∫ t in goodSet,
            ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ := by
    have hcont_H : ContinuousOn
        (fun t : ℝ ↦
          ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖)
        (Set.Icc T (2 * T)) :=
      (continuousOn_const.mul
        ((continuousOn_archimedeanTerm hF hT_pos.le hL_pos (by norm_num : 3 ≤ 3)).sub
          (continuousOn_archimedeanTerm hG hT_pos.le hL_pos (by norm_num : 3 ≤ 3)))).norm
    have hcont_Z : ContinuousOn
        (fun t : ℝ ↦
          ‖zeroSumTerm F t L ((3 : ℕ) : ℝ) - zeroSumTerm G t L ((3 : ℕ) : ℝ)‖)
        (Set.Icc T (2 * T)) :=
      (continuousOn_zeroSumTerm_sub hF hG hE hagree hT_pos.le hL4 (by norm_num : 3 ≤ 3)).norm
    have hcont_D : Continuous
        (fun t : ℝ ↦
          ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖) :=
      (continuous_const.mul
        ((continuous_dirichletTerm F hL4 (3 : ℝ)).sub
          (continuous_dirichletTerm G hL4 (3 : ℝ)))).norm
    have hint_Z : IntegrableOn
        (fun t : ℝ ↦ ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖) goodSet := by
      simpa only [Nat.cast_ofNat] using hcont_Z.integrableOn_Icc.mono_set Set.sdiff_subset
    have hint_D : IntegrableOn
        (fun t : ℝ ↦ ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖)
        goodSet :=
      hcont_D.continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
    have hpt_le : ∀ t ∈ goodSet,
        ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖ ≤
          L * ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖ +
            ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ :=
      fun t _ ↦ by
        have hrel := zeroSumTerm_sub_eq hF hG hE hagree t hL_pos (le_refl (3 : ℝ))
        have hH_eq : archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ) =
            (zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)) +
              (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ)) := by
          linear_combination -hrel
        rw [hH_eq, mul_add]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul ((L : ℂ)), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
    calc ∫ t in goodSet,
          ‖(L : ℂ) * (archimedeanTerm F t L (3 : ℝ) - archimedeanTerm G t L (3 : ℝ))‖
        ≤ ∫ t in goodSet,
            (L * ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖ +
              ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖) :=
          setIntegral_mono_on (hcont_H.integrableOn_Icc.mono_set Set.sdiff_subset)
            ((hint_Z.const_mul L).add hint_D) hgood_meas hpt_le
      _ = (∫ t in goodSet, L * ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖) +
            ∫ t in goodSet,
              ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ :=
          integral_add (hint_Z.const_mul L) hint_D
      _ = (L * ∫ t in goodSet, ‖zeroSumTerm F t L (3 : ℝ) - zeroSumTerm G t L (3 : ℝ)‖) +
            ∫ t in goodSet,
              ‖(L : ℂ) * (dirichletTerm F t L (3 : ℝ) - dirichletTerm G t L (3 : ℝ))‖ := by
          rw [integral_const_mul]
  have hcombined :
      (T / 2) * (farmerKernelNorm (3 : ℝ) * Δ * Real.log T - (C_HF + C_HG) * C_E) ≤
        (C_out * farmerConstC (3 : ℝ) * T +
          (farmerKernelNorm (3 : ℝ) * Δ / 4) * T * Real.log T) + S * T :=
    harch_lb.trans (harch_ub.trans (add_le_add hZ_ub hD_ub))
  have hfactor : T * ((farmerKernelNorm (3 : ℝ) * Δ / 4) * Real.log T) ≤ T * M := by
    dsimp only [M, C_E] at hcombined ⊢; linarith only [hcombined]
  have hdivT : (farmerKernelNorm (3 : ℝ) * Δ / 4) * Real.log T ≤ M :=
    le_of_mul_le_mul_left hfactor hT_pos
  have hcontr : M + 1 ≤ farmerKernelNorm (3 : ℝ) * Δ / 4 * Real.log T := by
    have := (div_le_iff₀' (mul_pos hg₀ hΔ)).mp hlogT_M
    linarith only [this]
  linarith only [hdivT, hcontr]

end

end Papers.arxiv_2101_02771
