module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.RefutationsTwoStar

/-!
# Disproof of Equation (14) Step 1 for Shared-Randomness $Q_{\mathrm{Pro}}$

This module proves `eq14_step1_lemma2_refutation`, showing that applying the independent-client
MSE decomposition (`final.tex:577`, Lemma 2 `\label{upbound}`) to the shared-randomness protocol
$Q_{\mathrm{Pro}}$ strictly underestimates the true MSE for every $n \ge 3$, $1 \le s < d$, and
$\Delta > 0$ at strictly positive distance bounds $\Delta_0 = \Delta_{ij} = \delta \in (0, \Delta]$
(so every modulo quantizer lattice step satisfies $\varepsilon > 0$).

The shared two-cluster configuration and exact Algorithm 2 MSE formulas are re-exported from
`Papers.arxiv_2102_02525.RefutationsConfig`, and the `twoStarChains` client-0 bounds are
re-exported from `Papers.arxiv_2102_02525.RefutationsTwoStar`. Concrete and asymptotic
refutations of Theorem 2 (`\label{final}`, `\eqref{OurBound}`), Remark 1, and
Remark 3 are provided in `Papers.arxiv_2102_02525.RefutationsMain`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

private theorem norm_add_sq_le_three_halves_add_three {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - 2 * ‖b‖)]

private theorem twoStar_client_nonzero_bounds {n d s : ℕ}
    (hn : 3 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {δ Δ : ℝ} (hδ : 0 < δ)
    (i : Fin n) (hi0 : i.val ≠ 0) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let k := wynerZivK n
    let w₁ := chainSideParam n d 1
    let w₂ := chainSideParam n d 1 + chainEdgeParam n d 1
    let K₀ : ℝ := μ⁻¹ * Real.sqrt d * ((k : ℝ) * w₁ / ((k : ℝ) - 2)) + 1
    let K₂ : ℝ := Real.sqrt d * ((k : ℝ) * w₂ / ((k : ℝ) - 2)) + K₀ + 1
    let E : ℝ := μ⁻¹ * K₂ * δ
    let Δs := refutationSideBounds n δ Δ
    let Δc := refutationPairBounds n δ
    let Q := chainProSharedEstimator n d d k (le_refl d) μ⁻¹ Δs Δc W (twoStarChains n (by omega))
    worstCaseSqBias (clientRandMeasure d s) Δs Δc Q i ≤ ENNReal.ofReal (E ^ 2) ∧
    worstCaseMSE (clientRandMeasure d s) Δs Δc Q i ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 + 3 * E ^ 2) := by
  intro μ k w₁ w₂ K₀ K₂ E Δs Δc Q
  have hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hμ_pos : 0 < μ := by positivity
  have hμ_le : μ ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < d)).mpr (by exact_mod_cast hsd)
  have hk8 : 8 ≤ k := eight_le_wynerZivK (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    linarith
  have hw₂_nn : 0 ≤ w₂ := add_nonneg (chainSideParam_nonneg n d 1) (chainEdgeParam_nonneg n d 1)
  have : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hae_signs : ∀ᵐ ω ∂clientRandMeasure d s, ∀ m : Fin d, ω.1 m = 1 ∨ ω.1 m = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
  have unpad_refl : ∀ v : EuclideanSpace ℝ (Fin d), unpadVec (d := d) v = v := fun v ↦ by
    ext j; simp [unpadVec_apply, j.isLt]
  have zeroPad_refl : ∀ v : EuclideanSpace ℝ (Fin d), zeroPadVec (le_refl d) v = v := fun v ↦ by
    ext j; simp [zeroPadVec_apply, j.isLt]
  have hLi : twoStarChains n (by omega) i =
      ClientChain.pair (t := ⟨0, by omega⟩) (fun h ↦ hi0 (congrArg Fin.val h.symm)) :=
    twoStarChains_of_ne_zero n (by omega) hi0
  have hL0 : twoStarChains n (by omega) ⟨0, by omega⟩ = ClientChain.singleton ⟨0, by omega⟩ :=
    twoStarChains_zero n (by omega)
  set ε₁ : ℝ := chainEpsParam k
    (revChainWeight (fun a ↦ chainSideParam n d (Δs a))
      (fun a b ↦ chainEdgeParam n d (Δc a b)) [i, ⟨0, by omega⟩])
  have hε₁_eq : ε₁ = δ * (2 * w₂ / ((k : ℝ) - 2)) := by
    dsimp [ε₁]
    rw [revChainWeight_cons_cons, revChainWeight_singleton]
    have hΔ0 : Δs ⟨0, by omega⟩ = δ := by simp [Δs, refutationSideBounds_def]
    have hΔc0i : Δc ⟨0, by omega⟩ i = δ := by simp [Δc, refutationPairBounds_def]
    rw [hΔ0, hΔc0i, chainSideParam_mul_nonneg n d hδ.le, chainEdgeParam_mul_nonneg n d hδ.le,
      chainEpsParam_def]
    dsimp [w₂]; ring
  have hε₁_nn : 0 ≤ ε₁ := by rw [hε₁_eq]; positivity
  have hdata : ∀ x' y', ValidDistances x' y' Δs Δc →
      Measurable (Q.estimate i x' y') ∧
      Integrable (Q.estimate i x' y') (clientRandMeasure d s) ∧
      Integrable (fun ω ↦ ‖Q.estimate i x' y' ω - x' i‖ ^ 2) (clientRandMeasure d s) ∧
      ‖(∫ ω, Q.estimate i x' y' ω ∂clientRandMeasure d s) - x' i‖ ^ 2 ≤ E ^ 2 ∧
      ∫ ω, ‖Q.estimate i x' y' ω - x' i‖ ^ 2 ∂clientRandMeasure d s ≤
        (3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 + 3 * E ^ 2 := by
    intro x' y' hxy
    rcases twoStar_client0_pointwise hn hs_pos hsd hW hδ hxy with ⟨hq₀_meas, hq₀_pt⟩
    have hQi_eq : ∀ ω : ClientRand d, Q.estimate i x' y' ω =
        subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
          (WithLp.toLp 2 fun j ↦ moduloQuantize k ε₁
            (hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω) j)
            (hadamardRotate W ω.1 (x' i) j) ω.2.1)
          (y' i) := fun ω ↦ by
      rw [chainProSharedEstimator_apply, unpad_refl, chainProVec_def]; simp_rw [zeroPad_refl]
      rw [hLi, ClientChain.pair_nodes, List.reverse_cons, List.reverse_singleton,
        List.singleton_append, chainProRev_cons_cons]
      have hprev : chainProRev k W μ⁻¹ (fun a ↦ chainSideParam n d (Δs a))
          (fun a b ↦ chainEdgeParam n d (Δc a b)) x' y' (fun _ ↦ ω) [⟨0, by omega⟩] =
          Q.estimate ⟨0, by omega⟩ x' y' ω := by
        rw [chainProSharedEstimator_apply, unpad_refl, chainProVec_def]; simp_rw [zeroPad_refl]
        rw [hL0, ClientChain.singleton_nodes, List.reverse_singleton]
      rw [hprev]
    have hQi_meas : Measurable (Q.estimate i x' y') := by
      rw [show Q.estimate i x' y' = _ from funext hQi_eq]
      refine measurable_subsampleRotatedVec_local W μ⁻¹ (fun j ↦ ?_) (y' i)
      exact measurable_moduloQuantize_comp k ε₁
        (measurable_hadamardRotate_coord_comp W measurable_fst hq₀_meas j)
        ((measurable_hadamardRotate_coord_local W (x' i) j).comp measurable_fst)
        ((measurable_fst (α := ℝ) (β := Finset (Fin d))).comp measurable_snd)
    let F : ClientRand d → EuclideanSpace ℝ (Fin d) := fun ω ↦
      subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 (hadamardRotate W ω.1 (x' i)) (y' i)
    let A : ClientRand d → EuclideanSpace ℝ (Fin d) := fun ω ↦ F ω - x' i
    let B : ClientRand d → EuclideanSpace ℝ (Fin d) := fun ω ↦ Q.estimate i x' y' ω - F ω
    rcases exactSubsample_integrable_and_moments hs_pos hsd hW (x' i) (y' i) with
      ⟨hF_meas, hA_int, hA_sq_int, hA_mean, hA_sq⟩
    have hB_meas : Measurable B := hQi_meas.sub hF_meas
    have hB_bnd : ∀ᵐ ω ∂clientRandMeasure d s, ‖B ω‖ ≤ E := by
      filter_upwards [hae_signs] with ω hs
      dsimp [B, F]
      rw [hQi_eq ω]
      set z₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
        moduloQuantize k ε₁ (hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω) j)
          (hadamardRotate W ω.1 (x' i) j) ω.2.1
      have hq₀i : ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' i‖ ≤ (K₀ + 1) * δ := by
        have h0i : ‖x' ⟨0, by omega⟩ - x' i‖ ≤ δ := by
          simpa [Δc, refutationPairBounds_def] using hxy.pair_le ⟨0, by omega⟩ i
        calc ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' i‖
            = ‖(Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩) +
                (x' ⟨0, by omega⟩ - x' i)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩‖ +
                ‖x' ⟨0, by omega⟩ - x' i‖ := norm_add_le _ _
          _ ≤ K₀ * δ + δ := add_le_add (hq₀_pt ω hs) h0i
          _ = (K₀ + 1) * δ := by ring
      have hz₁_q₀ : ‖z₁ - hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω)‖ ≤
          Real.sqrt d * ((k : ℝ) * ε₁ / 2) := by
        refine norm_toLp_sub_le_sqrt_mul (by positivity) fun j ↦ ?_
        exact abs_moduloQuantize_sub_h_le k hε₁_nn _ _ _
      have hz₁_xi : ‖z₁ - hadamardRotate W ω.1 (x' i)‖ ≤ K₂ * δ := by
        calc ‖z₁ - hadamardRotate W ω.1 (x' i)‖
            = ‖(z₁ - hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω)) +
                (hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω) -
                  hadamardRotate W ω.1 (x' i))‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z₁ - hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω)‖ +
                ‖hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω) -
                  hadamardRotate W ω.1 (x' i)‖ := norm_add_le _ _
          _ = ‖z₁ - hadamardRotate W ω.1 (Q.estimate ⟨0, by omega⟩ x' y' ω)‖ +
                ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' i‖ := by
                rw [← hadamardRotate_sub, norm_hadamardRotate hW hs]
          _ ≤ Real.sqrt d * ((k : ℝ) * ε₁ / 2) + (K₀ + 1) * δ := add_le_add hz₁_q₀ hq₀i
          _ = K₂ * δ := by rw [hε₁_eq]; dsimp [K₂]; ring
      have hsub := norm_subsampleRotatedVec_diff_le hW hs (inv_nonneg.mpr hμ_pos.le) ω.2.2
        z₁ (hadamardRotate W ω.1 (x' i)) (y' i)
      exact hsub.trans ((mul_le_mul_of_nonneg_left hz₁_xi (inv_nonneg.mpr hμ_pos.le)).trans_eq
        (by dsimp [E]; ring))
    have hB_int : Integrable B (clientRandMeasure d s) :=
      Integrable.of_bound hB_meas.aestronglyMeasurable E hB_bnd
    have hdecomp : ∀ ω, Q.estimate i x' y' ω - x' i = A ω + B ω := fun ω ↦ by
      dsimp [A, B]; abel
    have hQi_int : Integrable (Q.estimate i x' y') (clientRandMeasure d s) :=
      ((hA_int.add hB_int).add (integrable_const (x' i))).congr
        (ae_of_all _ fun ω ↦ by
          change A ω + B ω + x' i = _; rw [← hdecomp ω, sub_add_cancel])
    have hpt_dom : ∀ᵐ ω ∂clientRandMeasure d s,
        ‖Q.estimate i x' y' ω - x' i‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖A ω‖ ^ 2 + 3 * E ^ 2 := by
      filter_upwards [hB_bnd] with ω hBω
      rw [hdecomp ω]
      have h1 := norm_add_sq_le_three_halves_add_three (A ω) (B ω)
      have hBsq : ‖B ω‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBω 2
      linarith only [h1, hBsq]
    have hQi_sq_int : Integrable (fun ω ↦ ‖Q.estimate i x' y' ω - x' i‖ ^ 2)
        (clientRandMeasure d s) := by
      have hdom : Integrable (fun ω ↦ (3 / 2 : ℝ) * ‖A ω‖ ^ 2 + 3 * E ^ 2)
          (clientRandMeasure d s) :=
        (hA_sq_int.const_mul (3 / 2 : ℝ)).add (integrable_const (3 * E ^ 2))
      refine hdom.mono' ((hQi_meas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hpt_dom] with ω hω
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
    have hbias : ‖(∫ ω, Q.estimate i x' y' ω ∂clientRandMeasure d s) - x' i‖ ^ 2 ≤ E ^ 2 := by
      have hsub_eq : (∫ ω, Q.estimate i x' y' ω ∂clientRandMeasure d s) - x' i =
          ∫ ω, B ω ∂clientRandMeasure d s := by
        have h1 : (∫ ω, Q.estimate i x' y' ω ∂clientRandMeasure d s) - x' i =
            ∫ ω, (Q.estimate i x' y' ω - x' i) ∂clientRandMeasure d s := by
          rw [integral_sub hQi_int (integrable_const _), integral_const, probReal_univ, one_smul]
        rw [h1]
        simp_rw [hdecomp]
        rw [integral_add hA_int hB_int, hA_mean, zero_add]
      rw [hsub_eq]
      have hnorm_le : ‖∫ ω, B ω ∂clientRandMeasure d s‖ ≤ E :=
        calc ‖∫ ω, B ω ∂clientRandMeasure d s‖
            ≤ ∫ ω, ‖B ω‖ ∂clientRandMeasure d s := norm_integral_le_integral_norm _
          _ ≤ ∫ _ω, E ∂clientRandMeasure d s :=
              integral_mono_ae hB_int.norm (integrable_const _) hB_bnd
          _ = E := by rw [integral_const, probReal_univ, one_smul]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hmse : ∫ ω, ‖Q.estimate i x' y' ω - x' i‖ ^ 2 ∂clientRandMeasure d s ≤
        (3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 + 3 * E ^ 2 := by
      have hdom : Integrable (fun ω ↦ (3 / 2 : ℝ) * ‖A ω‖ ^ 2 + 3 * E ^ 2)
          (clientRandMeasure d s) :=
        (hA_sq_int.const_mul (3 / 2 : ℝ)).add (integrable_const (3 * E ^ 2))
      have hmono : ∫ ω, ‖Q.estimate i x' y' ω - x' i‖ ^ 2 ∂clientRandMeasure d s ≤
          ∫ ω, ((3 / 2 : ℝ) * ‖A ω‖ ^ 2 + 3 * E ^ 2) ∂clientRandMeasure d s :=
        integral_mono_ae hQi_sq_int hdom hpt_dom
      have hside : ‖x' i - y' i‖ ≤ Δ := by
        have hle := hxy.side_le i
        dsimp [Δs] at hle; rw [refutationSideBounds_def] at hle
        simp only [hi0, ↓reduceIte] at hle; exact hle
      have h1mu_nn : 0 ≤ (1 - μ) / μ := div_nonneg (sub_nonneg.mpr hμ_le) hμ_pos.le
      have hΔsq : ‖x' i - y' i‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hside 2
      have hmul : (3 / 2 : ℝ) * (((1 - μ) / μ) * ‖x' i - y' i‖ ^ 2) ≤
          (3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔsq h1mu_nn) (by norm_num)
      rw [integral_add (hA_sq_int.const_mul _) (integrable_const _), integral_const_mul,
        hA_sq, integral_const, probReal_univ, one_smul] at hmono
      dsimp only [μ] at hmul ⊢
      linarith only [hmono, hmul]
    exact ⟨hQi_meas, hQi_int, hQi_sq_int, hbias, hmse⟩
  exact ⟨worstCaseSqBias_le (fun x' y' hxy ↦ (hdata x' y' hxy).2.1)
      (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.2.1),
    worstCaseMSE_le (fun x' y' hxy ↦ (hdata x' y' hxy).1.aestronglyMeasurable)
      (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.1)
      (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.2.2)⟩

private theorem eq14_real_budget_lt {n : ℕ} (hn : 3 ≤ n)
    {μ Δ K₀ K₂ δ : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) (hΔ : 0 < Δ)
    (hδ_sq_le : (2 * K₀ ^ 2 + 4 * (μ⁻¹ * K₂) ^ 2) * δ ^ 2 ≤
      ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2) / 8) :
    let E : ℝ := μ⁻¹ * K₂ * δ
    let B₀ : ℝ := (K₀ * δ) ^ 2
    let B₁ : ℝ := (3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 + 3 * E ^ 2
    (B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2 + (B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ) <
      (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2 := by
  intro E B₀ B₁
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1mu_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  set V : ℝ := (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2
  have hV_pos : 0 < V := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    dsimp [V]; positivity
  have hmain : ((3 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * ((1 - μ) / μ) * Δ ^ 2 ≤
      (3 / 4 : ℝ) * V := by
    have hcoef : (3 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤
        (3 / 4 : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (sq_pos_of_pos hn_pos)]
      nlinarith
    have hfac : 0 ≤ ((1 - μ) / μ) * Δ ^ 2 := by positivity
    calc ((3 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * ((1 - μ) / μ) * Δ ^ 2
        = ((3 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (((1 - μ) / μ) * Δ ^ 2) := by ring
      _ ≤ ((3 / 4 : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) ^ 2) * (((1 - μ) / μ) * Δ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef hfac
      _ = (3 / 4 : ℝ) * V := by dsimp [V]; ring
  have hrem : B₀ / (n : ℝ) ^ 2 + 3 * ((n : ℝ) - 1) * E ^ 2 / (n : ℝ) ^ 2 +
      B₀ / (n : ℝ) + ((n : ℝ) - 1) * E ^ 2 / (n : ℝ) ≤
      (2 * K₀ ^ 2 + 4 * (μ⁻¹ * K₂) ^ 2) * δ ^ 2 := by
    have hB₀_nn : 0 ≤ B₀ := sq_nonneg _
    have h1 : B₀ / (n : ℝ) ^ 2 ≤ B₀ := div_le_self hB₀_nn (by nlinarith)
    have h2 : B₀ / (n : ℝ) ≤ B₀ := div_le_self hB₀_nn (by linarith)
    have h3 : 3 * ((n : ℝ) - 1) * E ^ 2 / (n : ℝ) ^ 2 ≤ 3 * E ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      have hn_le : (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc 3 * ((n : ℝ) - 1) * E ^ 2 = 3 * E ^ 2 * ((n : ℝ) - 1) := by ring
        _ ≤ 3 * E ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn_le (by positivity)
    have h4 : ((n : ℝ) - 1) * E ^ 2 / (n : ℝ) ≤ E ^ 2 := by
      rw [div_le_iff₀ hn_pos]; nlinarith [sq_nonneg E]
    have hsum : B₀ + 3 * E ^ 2 + B₀ + E ^ 2 = (2 * K₀ ^ 2 + 4 * (μ⁻¹ * K₂) ^ 2) * δ ^ 2 := by
      dsimp [B₀, E]; ring
    linarith only [h1, h2, h3, h4, hsum]
  have hdecomp_sum : (B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2 +
      (B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ) =
      ((3 / 2 : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * ((1 - μ) / μ) * Δ ^ 2 +
        (B₀ / (n : ℝ) ^ 2 + 3 * ((n : ℝ) - 1) * E ^ 2 / (n : ℝ) ^ 2 +
          B₀ / (n : ℝ) + ((n : ℝ) - 1) * E ^ 2 / (n : ℝ)) := by
    dsimp [B₁]; ring
  linarith only [hdecomp_sum, hmain, hrem, hδ_sq_le, hV_pos]

/-- **Disproof of Equation (14) Step 1 (`final.tex:577`)**: Applying the independent-client
decomposition of Lemma 2 to the shared-randomness protocol $Q_{\mathrm{Pro}}$
strictly underestimates the true MSE for every $n \ge 3$, $1 \le s < d$, and $\Delta > 0$ with
strictly positive distance bounds $\Delta_i > 0$ and $\Delta_{ij} > 0$ (so every modulo quantizer
lattice step satisfies $\varepsilon > 0$). -/
theorem eq14_step1_lemma2_refutation {n d s r : ℕ}
    (hn : 3 ≤ n) (hs_pos : 1 ≤ s) (hsd_lt : s < d) (hsr : s * wynerZivBits n ≤ r)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {Δ : ℝ} (hΔ : 0 < Δ) :
    let hd0 : 0 < d := lt_trans hs_pos hsd_lt
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let x := refutationX n d
    let y := refutationY hd0 Δ
    let L := twoStarChains n (by omega)
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Δ ∧
      let Δs := refutationSideBounds n δ Δ
      let Δc := refutationPairBounds n δ
      let Q := chainProSharedEstimator n d d (wynerZivK n) (le_refl d) μ⁻¹ Δs Δc W L
      let proto := chainSMPProtocolProShared n d d r s (le_refl d) hsr μ⁻¹ Δs Δc W L
      (∀ i, 0 < Δs i) ∧
      (∀ i j, 0 < Δc i j) ∧
      ValidDistances x y Δs Δc ∧
      IsPrefixClosedChains L ∧
      protocolMSE (clientRandMeasure d s) proto x y =
        ENNReal.ofReal ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2) ∧
      ∑ i : Fin n, worstCaseMSE (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal ((n : ℝ) ^ 2) +
        ∑ i : Fin n, worstCaseSqBias (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal (n : ℝ) <
          protocolMSE (clientRandMeasure d s) proto x y := by
  intro hd0 μ x y L
  have hsd : s ≤ d := le_of_lt hsd_lt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hμ_pos : 0 < μ := by positivity
  have hμ_lt_one : μ < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hsd_lt)
  have h1mu_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt_one
  let k := wynerZivK n
  have hk8 : 8 ≤ k := eight_le_wynerZivK (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    linarith
  let w₁ := chainSideParam n d 1
  let w₂ := chainSideParam n d 1 + chainEdgeParam n d 1
  let K₀ : ℝ := μ⁻¹ * Real.sqrt d * ((k : ℝ) * w₁ / ((k : ℝ) - 2)) + 1
  let K₂ : ℝ := Real.sqrt d * ((k : ℝ) * w₂ / ((k : ℝ) - 2)) + K₀ + 1
  have hw₁_nn : 0 ≤ w₁ := chainSideParam_nonneg n d 1
  have hw₂_nn : 0 ≤ w₂ := add_nonneg (chainSideParam_nonneg n d 1) (chainEdgeParam_nonneg n d 1)
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  let V : ℝ := (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * ((1 - μ) / μ) * Δ ^ 2
  have hV_pos : 0 < V := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    dsimp [V]; positivity
  let C : ℝ := 2 * K₀ ^ 2 + 4 * (μ⁻¹ * K₂) ^ 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := min Δ (Real.sqrt (V / (8 * C)))
  have hδ_pos : 0 < δ := lt_min hΔ (Real.sqrt_pos.mpr (by positivity))
  have hδ_le_Δ : δ ≤ Δ := min_le_left _ _
  have hδ_sq_le : C * δ ^ 2 ≤ V / 8 := by
    have hδ_le_sq : δ ≤ Real.sqrt (V / (8 * C)) := min_le_right _ _
    have hsq : δ ^ 2 ≤ V / (8 * C) := by
      calc δ ^ 2 ≤ Real.sqrt (V / (8 * C)) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_sq 2
        _ = V / (8 * C) := Real.sq_sqrt (by positivity)
    calc C * δ ^ 2 ≤ C * (V / (8 * C)) := mul_le_mul_of_nonneg_left hsq hC_pos.le
      _ = V / 8 := by field_simp [hC_pos.ne']
  refine ⟨δ, hδ_pos, hδ_le_Δ, ?_⟩
  intro Δs Δc Q proto
  have hΔs_pos : ∀ i, 0 < Δs i := fun i ↦ refutationSideBounds_pos n hδ_pos hΔ i
  have hΔc_pos : ∀ i j, 0 < Δc i j := fun _ _ ↦ by
    dsimp [Δc]; rw [refutationPairBounds_def]; exact hδ_pos
  have hvalid : ValidDistances x y Δs Δc := refutation_validDistances hd0 hδ_pos.le hΔ.le
  have hL : IsPrefixClosedChains L := isPrefixClosedChains_twoStarChains n (by omega)
  have hproto_mse : protocolMSE (clientRandMeasure d s) proto x y = ENNReal.ofReal V := by
    have hinner : ∀ rSign : Fin d → ℝ, (∀ m, rSign m = 1 ∨ rSign m = -1) →
        ∫ S, ‖subsampleRotatedVec W rSign μ⁻¹ S 0
            (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) - 0‖ ^ 2
          ∂uniformSubsetMeasure d s = ((1 - μ) / μ) * Δ ^ 2 := fun rSign hs ↦ by
      have h := integral_subsampleRotatedVec_mse_exact hs_pos hsd hW hs 0
        (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) 0
      dsimp only at h
      rw [h, hadamardInvRotate_zero_vec, sub_self, norm_zero, zero_sub, norm_neg,
        norm_smul, Real.norm_of_nonneg hΔ.le, PiLp.norm_single, norm_one, mul_one, inner_zero_left]
      ring
    rw [chainSMPProtocolProShared_starOrAlgo_mse (by omega) hs_pos hsd hsr hW hΔ hL
      (by dsimp [L]; exact twoStarChains_zero n (by omega))
      (fun i hi0 ↦ Or.inr ⟨Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0),
        by dsimp [L]; exact twoStarChains_of_ne_zero n (by omega) hi0⟩)
      hinner]
    congr 1; dsimp [V]; ring
  refine ⟨hΔs_pos, hΔc_pos, hvalid, hL, hproto_mse, ?_⟩
  rw [hproto_mse]
  rcases twoStar_client0_bounds hn hs_pos hsd hW hδ_pos (Δ := Δ) with ⟨hα0, hβ0⟩
  let E : ℝ := μ⁻¹ * K₂ * δ
  let B₀ : ℝ := (K₀ * δ) ^ 2
  let B₁ : ℝ := (3 / 2 : ℝ) * ((1 - μ) / μ) * Δ ^ 2 + 3 * E ^ 2
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hB₀_nn : 0 ≤ B₀ := sq_nonneg _
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hsum_mse : ∑ i : Fin n, worstCaseMSE (clientRandMeasure d s) Δs Δc Q i /
      ENNReal.ofReal ((n : ℝ) ^ 2) ≤
      ENNReal.ofReal ((B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2) := by
    have hterm : ∀ i : Fin n,
        worstCaseMSE (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal ((n : ℝ) ^ 2) ≤
          ENNReal.ofReal ((if i.val = 0 then B₀ else B₁) / (n : ℝ) ^ 2) := fun i ↦ by
      rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hn_pos)]
      refine ENNReal.div_le_div_right ?_ _
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi0)), hi_eq]; exact hα0
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h))]
        exact (twoStar_client_nonzero_bounds hn hs_pos hsd hW hδ_pos (Δ := Δ) i hi0).2
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (by split_ifs <;> assumption)
      (sq_nonneg _))]
    congr 1
    rw [← Finset.sum_div]
    have hsplit : ∑ i : Fin n, (if i.val = 0 then B₀ else B₁) = B₀ + ((n : ℝ) - 1) * B₁ := by
      have h1 : ∀ i : Fin n, (if i.val = 0 then B₀ else B₁) =
          (if i.val = 0 then B₀ else 0) + (if i.val = 0 then 0 else B₁) := fun i ↦ by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib]
      have h0sum : ∑ i : Fin n, (if i.val = 0 then B₀ else 0) = B₀ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h0sum, sum_ite_val_zero_eq (by omega), smul_eq_mul]
    rw [hsplit]
  have hsum_bias : ∑ i : Fin n, worstCaseSqBias (clientRandMeasure d s) Δs Δc Q i /
      ENNReal.ofReal (n : ℝ) ≤
      ENNReal.ofReal ((B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ)) := by
    have hterm : ∀ i : Fin n,
        worstCaseSqBias (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal (n : ℝ) ≤
          ENNReal.ofReal ((if i.val = 0 then B₀ else E ^ 2) / (n : ℝ)) := fun i ↦ by
      rw [ENNReal.ofReal_div_of_pos hn_pos]
      refine ENNReal.div_le_div_right ?_ _
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi0)), hi_eq]; exact hβ0
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h))]
        exact (twoStar_client_nonzero_bounds hn hs_pos hsd hW hδ_pos (Δ := Δ) i hi0).1
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ div_nonneg (by split_ifs <;> positivity) hn_pos.le)]
    congr 1
    rw [← Finset.sum_div]
    have hsplit : ∑ i : Fin n, (if i.val = 0 then B₀ else E ^ 2) =
        B₀ + ((n : ℝ) - 1) * E ^ 2 := by
      have h1 : ∀ i : Fin n, (if i.val = 0 then B₀ else E ^ 2) =
          (if i.val = 0 then B₀ else 0) + (if i.val = 0 then 0 else E ^ 2) := fun i ↦ by
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib]
      have h0sum : ∑ i : Fin n, (if i.val = 0 then B₀ else 0) = B₀ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h0sum, sum_ite_val_zero_eq (by omega), smul_eq_mul]
    rw [hsplit]
  have hreal_lt : (B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2 +
      (B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ) < V :=
    eq14_real_budget_lt hn hμ_pos hμ_lt_one hΔ hδ_sq_le
  have hnum1_nn : 0 ≤ B₀ + ((n : ℝ) - 1) * B₁ :=
    add_nonneg hB₀_nn (mul_nonneg (by linarith) hB₁_nn)
  have hnum2_nn : 0 ≤ B₀ + ((n : ℝ) - 1) * E ^ 2 :=
    add_nonneg hB₀_nn (mul_nonneg (by linarith) (sq_nonneg E))
  calc ∑ i : Fin n, worstCaseMSE (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal ((n : ℝ) ^ 2) +
        ∑ i : Fin n, worstCaseSqBias (clientRandMeasure d s) Δs Δc Q i / ENNReal.ofReal (n : ℝ)
      ≤ ENNReal.ofReal ((B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2) +
          ENNReal.ofReal ((B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ)) :=
        add_le_add hsum_mse hsum_bias
    _ = ENNReal.ofReal ((B₀ + ((n : ℝ) - 1) * B₁) / (n : ℝ) ^ 2 +
          (B₀ + ((n : ℝ) - 1) * E ^ 2) / (n : ℝ)) :=
        (ENNReal.ofReal_add (div_nonneg hnum1_nn (sq_nonneg _))
          (div_nonneg hnum2_nn hn_pos.le)).symm
    _ < ENNReal.ofReal V := (ENNReal.ofReal_lt_ofReal_iff hV_pos).mpr hreal_lt

end Papers.arxiv_2102_02525

