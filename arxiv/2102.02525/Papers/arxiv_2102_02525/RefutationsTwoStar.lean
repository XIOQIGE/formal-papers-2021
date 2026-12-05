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

public import Papers.arxiv_2102_02525.RefutationsConfig

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Star Chain Family and Client-0 Moment Bounds for $Q_{\mathrm{Pro}}$

This module defines `twoStarChains` and proves the client-0 and exact-subsampling moment bounds
supporting `eq14_step1_lemma2_refutation` in `Papers.arxiv_2102_02525.RefutationsProtocol`,
which shows that applying the independent-client MSE decomposition (`final.tex:577`, Lemma 2
`\label{upbound}`) to the shared-randomness protocol $Q_{\mathrm{Pro}}$ strictly underestimates
the true MSE for every $n \ge 3$, $1 \le s < d$, and $\Delta > 0$ at strictly positive distance
bounds $\Delta_0 = \Delta_{ij} = \delta \in (0, \Delta]$.

The shared two-cluster configuration and exact Algorithm 2 MSE formulas are re-exported from
`Papers.arxiv_2102_02525.RefutationsConfig`. Concrete and asymptotic refutations of Theorem 2
(`\label{final}`, `\eqref{OurBound}`), Remark 1, and Remark 3
are provided in `Papers.arxiv_2102_02525.RefutationsMain`.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Disproof of Equation (14) Step 1 (Independent-Client Lemma 2 Applied to Shared $(R, S)$) -/

/-- Explicit star-of-pairs chain family: `ClientChain.singleton 0` at client `0` and
`ClientChain.pair (0 ≠ i)` at every client `i ≠ 0`. -/
def twoStarChains (n : ℕ) (hn : 0 < n) (i : Fin n) : ClientChain n i :=
  if hi : i.val = 0 then ClientChain.singleton i
  else ClientChain.pair (t := ⟨0, hn⟩) (fun h ↦ hi (congrArg Fin.val h.symm))

/-- Unfolding lemma for `twoStarChains` at client `0`. -/
theorem twoStarChains_zero (n : ℕ) (hn : 0 < n) :
    twoStarChains n hn ⟨0, hn⟩ = ClientChain.singleton ⟨0, hn⟩ := by
  rw [twoStarChains, dite_eq_left (by simp)]

/-- Unfolding lemma for `twoStarChains` at a nonzero client `i`. -/
theorem twoStarChains_of_ne_zero (n : ℕ) (hn : 0 < n) {i : Fin n} (hi : i.val ≠ 0) :
    twoStarChains n hn i =
      ClientChain.pair (t := ⟨0, hn⟩) (fun h ↦ hi (congrArg Fin.val h.symm)) := by
  rw [twoStarChains, dite_eq_right (fun h ↦ False.elim (hi h))]

/-- `twoStarChains` is prefix-closed. -/
theorem isPrefixClosedChains_twoStarChains (n : ℕ) (hn : 0 < n) :
    IsPrefixClosedChains (twoStarChains n hn) := by
  rw [isPrefixClosedChains_def]
  intro i pfx v hpfx
  by_cases hi : i.val = 0
  · rw [twoStarChains, dite_eq_left hi, ClientChain.singleton_nodes] at hpfx
    obtain ⟨t, ht⟩ := hpfx
    cases pfx with
    | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        rw [twoStarChains, dite_eq_left hi, ClientChain.singleton_nodes]; rfl
    | cons a rest => have hlen := congrArg List.length ht; simp at hlen
  · rw [twoStarChains, dite_eq_right (fun h ↦ False.elim (hi h)), ClientChain.pair_nodes] at hpfx
    obtain ⟨t, ht⟩ := hpfx
    rcases pfx with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, _⟩
      rw [twoStarChains, dite_eq_left (by simp), ClientChain.singleton_nodes]; rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, rfl, _⟩
      rw [twoStarChains, dite_eq_right (fun h ↦ False.elim (hi h)), ClientChain.pair_nodes]; rfl
    · have hlen := congrArg List.length ht; simp at hlen

/-- Euclidean norm bound from a uniform coordinatewise bound on `Fin d`. -/
theorem norm_toLp_sub_le_sqrt_mul {d : ℕ} {f : Fin d → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ j : Fin d, |f j - v j| ≤ B) :
    ‖WithLp.toLp 2 f - v‖ ≤ Real.sqrt d * B := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ j : Fin d, ‖(WithLp.toLp 2 f - v).ofLp j‖ ^ 2)
      ≤ Real.sqrt (∑ _j : Fin d, B ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j _ ↦ by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    _ = Real.sqrt ((d : ℝ) * B ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt d * B := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB]

private theorem subsampleRotatedVec_self_rotated {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    (c : ℝ) (S : Finset (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    subsampleRotatedVec W rSign c S (hadamardRotate W rSign y) y = y := by
  have hsub0 : (WithLp.toLp (p := 2) fun j ↦
      (hadamardRotate W rSign y) j +
        if j ∈ S then c * ((hadamardRotate W rSign y) j - (hadamardRotate W rSign y) j)
        else 0) = hadamardRotate W rSign y := by
    ext j; simp
  rw [subsampleRotatedVec_def, hsub0, hadamardInvRotate_hadamardRotate hW hs]

/-- Lipschitz norm bound for `subsampleRotatedVec` in its rotated vector argument. -/
theorem norm_subsampleRotatedVec_diff_le {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    {c : ℝ} (hc : 0 ≤ c) (S : Finset (Fin d)) (z₁ z₂ y : EuclideanSpace ℝ (Fin d)) :
    ‖subsampleRotatedVec W rSign c S z₁ y - subsampleRotatedVec W rSign c S z₂ y‖ ≤
      c * ‖z₁ - z₂‖ := by
  have hsq : ‖subsampleRotatedVec W rSign c S z₁ y - subsampleRotatedVec W rSign c S z₂ y‖ ^ 2 ≤
      (c * ‖z₁ - z₂‖) ^ 2 := by
    rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.real_norm_sq_eq,
      mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [PiLp.sub_apply, hadamardRotate_subsampleRotatedVec hW hs,
      hadamardRotate_subsampleRotatedVec hW hs, PiLp.sub_apply]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      have hring : ((hadamardRotate W rSign y) j + c * (z₁ j - (hadamardRotate W rSign y) j)) -
          ((hadamardRotate W rSign y) j + c * (z₂ j - (hadamardRotate W rSign y) j)) =
          c * (z₁ j - z₂ j) := by ring
      rw [hring, mul_pow]
    · simp only [hj, ↓reduceIte, add_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hsq

/-- Positive homogeneity of `chainSideParam` in the distance parameter. -/
theorem chainSideParam_mul_nonneg (n d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    chainSideParam n d δ = δ * chainSideParam n d 1 := by
  rw [chainSideParam_def, chainSideParam_def,
    show 6 * (δ ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n) =
      δ ^ 2 * (6 * (1 ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n)) by ring,
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

/-- Positive homogeneity of `chainEdgeParam` in the distance parameter. -/
theorem chainEdgeParam_mul_nonneg (n d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    chainEdgeParam n d δ = δ * chainEdgeParam n d 1 := by
  rw [chainEdgeParam_def, chainEdgeParam_def,
    show 6 * (δ ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n) =
      δ ^ 2 * (6 * (1 ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n)) by ring,
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

/-- Measurability, integrability, unbiasedness, and exact MSE of unquantized subsampling. -/
theorem exactSubsample_integrable_and_moments {d s : ℕ}
    (hs_pos : 1 ≤ s) (hsd : s ≤ d) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard)
    (x y : EuclideanSpace ℝ (Fin d)) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let F : ClientRand d → EuclideanSpace ℝ (Fin d) := fun ω ↦
      subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 (hadamardRotate W ω.1 x) y
    Measurable F ∧
    Integrable (fun ω ↦ F ω - x) (clientRandMeasure d s) ∧
    Integrable (fun ω ↦ ‖F ω - x‖ ^ 2) (clientRandMeasure d s) ∧
    (∫ ω, (F ω - x) ∂clientRandMeasure d s = 0) ∧
    (∫ ω, ‖F ω - x‖ ^ 2 ∂clientRandMeasure d s = ((1 - μ) / μ) * ‖x - y‖ ^ 2) := by
  intro μ F
  have hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hμ_pos : 0 < μ := by positivity
  have : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hF_meas : Measurable F := by
    have heq : F = fun ω ↦ subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
        (WithLp.toLp 2 fun j ↦ hadamardRotate W ω.1 x j) y := funext fun _ ↦ rfl
    rw [heq]
    exact measurable_subsampleRotatedVec_local W μ⁻¹
      (fun j ↦ (measurable_hadamardRotate_coord_local W x j).comp measurable_fst) y
  have hae_signs : ∀ᵐ ω ∂clientRandMeasure d s, ∀ k : Fin d, ω.1 k = 1 ∨ ω.1 k = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
  have hA_bnd : ∀ᵐ ω ∂clientRandMeasure d s, ‖F ω - x‖ ≤ (μ⁻¹ + 1) * ‖x - y‖ := by
    filter_upwards [hae_signs] with ω hs
    have hFy : ‖F ω - y‖ ≤ μ⁻¹ * ‖x - y‖ := by
      have h1 := norm_subsampleRotatedVec_diff_le hW hs (inv_nonneg.mpr hμ_pos.le) ω.2.2
        (hadamardRotate W ω.1 x) (hadamardRotate W ω.1 y) y
      rw [subsampleRotatedVec_self_rotated hW hs, ← hadamardRotate_sub,
        norm_hadamardRotate hW hs] at h1
      exact h1
    calc ‖F ω - x‖ = ‖(F ω - y) + (y - x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖F ω - y‖ + ‖y - x‖ := norm_add_le _ _
      _ ≤ μ⁻¹ * ‖x - y‖ + ‖x - y‖ := by rw [norm_sub_rev y x]; linarith
      _ = (μ⁻¹ + 1) * ‖x - y‖ := by ring
  have hA_int : Integrable (fun ω ↦ F ω - x) (clientRandMeasure d s) :=
    Integrable.of_bound (hF_meas.sub measurable_const).aestronglyMeasurable
      ((μ⁻¹ + 1) * ‖x - y‖) hA_bnd
  have hA_sq_int : Integrable (fun ω ↦ ‖F ω - x‖ ^ 2) (clientRandMeasure d s) := by
    refine Integrable.of_bound
      ((hF_meas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (((μ⁻¹ + 1) * ‖x - y‖) ^ 2) ?_
    filter_upwards [hA_bnd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  let P_ru := (rademacherSignMeasure d).prod unitIntervalMeasure
  have : IsProbabilityMeasure P_ru := by dsimp [P_ru]; infer_instance
  let eAssoc : ((Fin d → ℝ) × ℝ) × Finset (Fin d) ≃ᵐ ClientRand d := MeasurableEquiv.prodAssoc
  have hmp := measurePreserving_prodAssoc (rademacherSignMeasure d) unitIntervalMeasure
    (uniformSubsetMeasure d s)
  have hP_eq : clientRandMeasure d s = (rademacherSignMeasure d).prod
      (unitIntervalMeasure.prod (uniformSubsetMeasure d s)) := clientRandMeasure_def d s
  have hint_assoc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ClientRand d → E},
      Integrable f (clientRandMeasure d s) →
      Integrable (fun z ↦ f (eAssoc z)) (P_ru.prod (uniformSubsetMeasure d s)) :=
    fun hf ↦ (hmp.integrable_comp_emb eAssoc.measurableEmbedding).mpr (hP_eq ▸ hf)
  have hmean : ∫ ω, (F ω - x) ∂clientRandMeasure d s = 0 := by
    have hA_assoc := hint_assoc hA_int
    rw [hP_eq, ← hmp.integral_comp' (g := fun ω ↦ F ω - x), integral_prod _ hA_assoc]
    have hae_ru : (fun p : (Fin d → ℝ) × ℝ ↦
        ∫ S, (F (eAssoc (p, S)) - x) ∂uniformSubsetMeasure d s) =ᵐ[P_ru] fun _ ↦ (0 : _) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)]
        with p hs
      change ∫ S, (subsampleRotatedVec W p.1 μ⁻¹ S (hadamardRotate W p.1 x) y - x)
        ∂uniformSubsetMeasure d s = 0
      rw [integral_sub Integrable.of_finite (integrable_const x),
        integral_subsampleRotatedVec hs_pos hsd hW hs, hadamardInvRotate_hadamardRotate hW hs,
        integral_const, probReal_univ, one_smul, sub_self]
    rw [integral_congr_ae hae_ru, integral_zero]
  have hsq : ∫ ω, ‖F ω - x‖ ^ 2 ∂clientRandMeasure d s = ((1 - μ) / μ) * ‖x - y‖ ^ 2 := by
    have hA_sq_assoc := hint_assoc hA_sq_int
    rw [hP_eq, ← hmp.integral_comp' (g := fun ω ↦ ‖F ω - x‖ ^ 2), integral_prod _ hA_sq_assoc]
    have hae_ru : (fun p : (Fin d → ℝ) × ℝ ↦
        ∫ S, ‖F (eAssoc (p, S)) - x‖ ^ 2 ∂uniformSubsetMeasure d s) =ᵐ[P_ru]
        fun _ ↦ ((1 - μ) / μ) * ‖x - y‖ ^ 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)]
        with p hs
      change ∫ S, ‖subsampleRotatedVec W p.1 μ⁻¹ S (hadamardRotate W p.1 x) y - x‖ ^ 2
        ∂uniformSubsetMeasure d s = _
      rw [integral_subsampleRotatedVec_mse_exact hs_pos hsd hW hs,
        hadamardInvRotate_hadamardRotate hW hs, sub_self, norm_zero, inner_zero_left]
      ring
    rw [integral_congr_ae hae_ru, integral_const, probReal_univ, one_smul]
  exact ⟨hF_meas, hA_int, hA_sq_int, hmean, hsq⟩

/-- Measurability and pointwise $O(\delta)$ error bound for client `0` under `twoStarChains`. -/
theorem twoStar_client0_pointwise {n d s : ℕ}
    (hn : 3 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {δ Δ : ℝ} (hδ : 0 < δ)
    {x' y' : Fin n → EuclideanSpace ℝ (Fin d)}
    (hxy : ValidDistances x' y' (refutationSideBounds n δ Δ) (refutationPairBounds n δ)) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let k := wynerZivK n
    let w₁ := chainSideParam n d 1
    let K₀ : ℝ := μ⁻¹ * Real.sqrt d * ((k : ℝ) * w₁ / ((k : ℝ) - 2)) + 1
    let Q := chainProSharedEstimator n d d k (le_refl d) μ⁻¹
      (refutationSideBounds n δ Δ) (refutationPairBounds n δ) W (twoStarChains n (by omega))
    Measurable (Q.estimate ⟨0, by omega⟩ x' y') ∧
    ∀ ω : ClientRand d, (∀ m, ω.1 m = 1 ∨ ω.1 m = -1) →
      ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩‖ ≤ K₀ * δ := by
  intro μ k w₁ K₀ Q
  have hd0 : 0 < d := lt_of_lt_of_le hs_pos hsd
  have hμ_pos : 0 < μ := by positivity
  have hk8 : 8 ≤ k := eight_le_wynerZivK (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    linarith
  let Δs := refutationSideBounds n δ Δ
  have unpad_refl : ∀ v : EuclideanSpace ℝ (Fin d), unpadVec (d := d) v = v := fun v ↦ by
    ext j; simp [unpadVec_apply, j.isLt]
  have zeroPad_refl : ∀ v : EuclideanSpace ℝ (Fin d), zeroPadVec (le_refl d) v = v := fun v ↦ by
    ext j; simp [zeroPadVec_apply, j.isLt]
  have hL0 : twoStarChains n (by omega) ⟨0, by omega⟩ = ClientChain.singleton ⟨0, by omega⟩ := by
    rw [twoStarChains, dite_eq_left (by simp)]
  have hε₀_eq : chainEpsParam k (chainSideParam n d (Δs ⟨0, by omega⟩)) =
      δ * (2 * w₁ / ((k : ℝ) - 2)) := by
    have hΔ0 : Δs ⟨0, by omega⟩ = δ := by simp [Δs, refutationSideBounds_def]
    rw [hΔ0, chainSideParam_mul_nonneg n d hδ.le, chainEpsParam_def]
    dsimp [w₁]; ring
  have hε₀_nn : 0 ≤ chainEpsParam k (chainSideParam n d (Δs ⟨0, by omega⟩)) := by
    rw [hε₀_eq]; have hw₁ : 0 ≤ w₁ := chainSideParam_nonneg n d 1; positivity
  have hQ0_eq : ∀ ω : ClientRand d, Q.estimate ⟨0, by omega⟩ x' y' ω =
      subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2
        (WithLp.toLp 2 fun j ↦ moduloQuantize k
          (chainEpsParam k (chainSideParam n d (Δs ⟨0, by omega⟩)))
          (hadamardRotate W ω.1 (y' ⟨0, by omega⟩) j)
          (hadamardRotate W ω.1 (x' ⟨0, by omega⟩) j) ω.2.1)
        (y' ⟨0, by omega⟩) := fun ω ↦ by
    rw [chainProSharedEstimator_apply, unpad_refl, chainProVec_def]; simp_rw [zeroPad_refl]
    rw [hL0, ClientChain.singleton_nodes, List.reverse_singleton, chainProRev_singleton]
  refine ⟨?_, ?_⟩
  · rw [show Q.estimate ⟨0, by omega⟩ x' y' = _ from funext hQ0_eq]
    refine measurable_subsampleRotatedVec_local W μ⁻¹ (fun j ↦ ?_) (y' ⟨0, by omega⟩)
    exact measurable_moduloQuantize_comp k _
      ((measurable_hadamardRotate_coord_local W (y' ⟨0, by omega⟩) j).comp measurable_fst)
      ((measurable_hadamardRotate_coord_local W (x' ⟨0, by omega⟩) j).comp measurable_fst)
      ((measurable_fst (α := ℝ) (β := Finset (Fin d))).comp measurable_snd)
  · intro ω hs
    rw [hQ0_eq ω]
    set ε₀ := chainEpsParam k (chainSideParam n d (Δs ⟨0, by omega⟩))
    set z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
      moduloQuantize k ε₀ (hadamardRotate W ω.1 (y' ⟨0, by omega⟩) j)
        (hadamardRotate W ω.1 (x' ⟨0, by omega⟩) j) ω.2.1
    have hz₀_le : ‖z₀ - hadamardRotate W ω.1 (y' ⟨0, by omega⟩)‖ ≤
        Real.sqrt d * ((k : ℝ) * ε₀ / 2) := by
      refine norm_toLp_sub_le_sqrt_mul (by positivity) fun j ↦ ?_
      exact abs_moduloQuantize_sub_h_le k hε₀_nn _ _ _
    have hqy_le : ‖subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 z₀ (y' ⟨0, by omega⟩) -
        y' ⟨0, by omega⟩‖ ≤ μ⁻¹ * (Real.sqrt d * ((k : ℝ) * ε₀ / 2)) := by
      have h1 := norm_subsampleRotatedVec_diff_le hW hs (inv_nonneg.mpr hμ_pos.le) ω.2.2
        z₀ (hadamardRotate W ω.1 (y' ⟨0, by omega⟩)) (y' ⟨0, by omega⟩)
      rw [subsampleRotatedVec_self_rotated hW hs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hz₀_le (inv_nonneg.mpr hμ_pos.le))
    have hyx_le : ‖y' ⟨0, by omega⟩ - x' ⟨0, by omega⟩‖ ≤ δ := by
      rw [norm_sub_rev]
      simpa [refutationSideBounds_def] using hxy.side_le ⟨0, by omega⟩
    have hK₀_eq : μ⁻¹ * (Real.sqrt d * ((k : ℝ) * ε₀ / 2)) + δ = K₀ * δ := by
      rw [show ε₀ = δ * (2 * w₁ / ((k : ℝ) - 2)) from hε₀_eq]
      dsimp [K₀]; ring
    calc ‖subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 z₀ (y' ⟨0, by omega⟩) - x' ⟨0, by omega⟩‖
        = ‖(subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 z₀ (y' ⟨0, by omega⟩) - y' ⟨0, by omega⟩) +
            (y' ⟨0, by omega⟩ - x' ⟨0, by omega⟩)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖subsampleRotatedVec W ω.1 μ⁻¹ ω.2.2 z₀ (y' ⟨0, by omega⟩) - y' ⟨0, by omega⟩‖ +
            ‖y' ⟨0, by omega⟩ - x' ⟨0, by omega⟩‖ := norm_add_le _ _
      _ ≤ μ⁻¹ * (Real.sqrt d * ((k : ℝ) * ε₀ / 2)) + δ := add_le_add hqy_le hyx_le
      _ = K₀ * δ := hK₀_eq

private theorem bounded_diff_integrals {d s : ℕ} (hsd : s ≤ d)
    {f : ClientRand d → EuclideanSpace ℝ (Fin d)} {c : EuclideanSpace ℝ (Fin d)} {M : ℝ}
    (hmeas : Measurable f)
    (hae_bnd : ∀ᵐ ω ∂clientRandMeasure d s, ‖f ω - c‖ ≤ M) :
    Integrable f (clientRandMeasure d s) ∧
    Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) (clientRandMeasure d s) ∧
    (∫ ω, ‖f ω - c‖ ^ 2 ∂clientRandMeasure d s ≤ M ^ 2) ∧
    (‖(∫ ω, f ω ∂clientRandMeasure d s) - c‖ ^ 2 ≤ M ^ 2) := by
  have : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hsub_int : Integrable (fun ω ↦ f ω - c) (clientRandMeasure d s) :=
    Integrable.of_bound (hmeas.sub measurable_const).aestronglyMeasurable M hae_bnd
  have hint : Integrable f (clientRandMeasure d s) :=
    (hsub_int.add (integrable_const c)).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  have hsq_int : Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) (clientRandMeasure d s) := by
    refine Integrable.of_bound
      ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hae_bnd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hmse : ∫ ω, ‖f ω - c‖ ^ 2 ∂clientRandMeasure d s ≤ M ^ 2 := by
    have hle : ∫ ω, ‖f ω - c‖ ^ 2 ∂clientRandMeasure d s ≤
        ∫ _ω, M ^ 2 ∂clientRandMeasure d s := by
      refine integral_mono_ae hsq_int (integrable_const _) ?_
      filter_upwards [hae_bnd] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    rwa [integral_const, probReal_univ, one_smul] at hle
  have hbias : ‖(∫ ω, f ω ∂clientRandMeasure d s) - c‖ ^ 2 ≤ M ^ 2 := by
    have hsub_eq : (∫ ω, f ω ∂clientRandMeasure d s) - c =
        ∫ ω, (f ω - c) ∂clientRandMeasure d s := by
      rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul]
    rw [hsub_eq]
    have hnorm_le : ‖∫ ω, (f ω - c) ∂clientRandMeasure d s‖ ≤ M :=
      calc ‖∫ ω, (f ω - c) ∂clientRandMeasure d s‖
          ≤ ∫ ω, ‖f ω - c‖ ∂clientRandMeasure d s := norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, M ∂clientRandMeasure d s :=
            integral_mono_ae hsub_int.norm (integrable_const _) hae_bnd
        _ = M := by rw [integral_const, probReal_univ, one_smul]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact ⟨hint, hsq_int, hmse, hbias⟩

/-- Worst-case MSE and squared-bias bounds for client `0` under `twoStarChains`. -/
theorem twoStar_client0_bounds {n d s : ℕ}
    (hn : 3 ≤ n) (hs_pos : 1 ≤ s) (hsd : s ≤ d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) {δ Δ : ℝ} (hδ : 0 < δ) :
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let k := wynerZivK n
    let w₁ := chainSideParam n d 1
    let K₀ : ℝ := μ⁻¹ * Real.sqrt d * ((k : ℝ) * w₁ / ((k : ℝ) - 2)) + 1
    let Δs := refutationSideBounds n δ Δ
    let Δc := refutationPairBounds n δ
    let Q := chainProSharedEstimator n d d k (le_refl d) μ⁻¹ Δs Δc W (twoStarChains n (by omega))
    worstCaseMSE (clientRandMeasure d s) Δs Δc Q ⟨0, by omega⟩ ≤ ENNReal.ofReal ((K₀ * δ) ^ 2) ∧
    worstCaseSqBias (clientRandMeasure d s) Δs Δc Q ⟨0, by omega⟩ ≤
      ENNReal.ofReal ((K₀ * δ) ^ 2) := by
  intro μ k w₁ K₀ Δs Δc Q
  have hae_signs : ∀ᵐ ω ∂clientRandMeasure d s, ∀ m : Fin d, ω.1 m = 1 ∨ ω.1 m = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
  have hdata : ∀ x' y', ValidDistances x' y' Δs Δc →
      Measurable (Q.estimate ⟨0, by omega⟩ x' y') ∧
      Integrable (Q.estimate ⟨0, by omega⟩ x' y') (clientRandMeasure d s) ∧
      Integrable (fun ω ↦ ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩‖ ^ 2)
        (clientRandMeasure d s) ∧
      (∫ ω, ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩‖ ^ 2
        ∂clientRandMeasure d s ≤ (K₀ * δ) ^ 2) ∧
      (‖(∫ ω, Q.estimate ⟨0, by omega⟩ x' y' ω ∂clientRandMeasure d s) - x' ⟨0, by omega⟩‖ ^ 2 ≤
        (K₀ * δ) ^ 2) := by
    intro x' y' hxy
    rcases twoStar_client0_pointwise hn hs_pos hsd hW hδ hxy with ⟨hmeas, hpt⟩
    have hae_bnd : ∀ᵐ ω ∂clientRandMeasure d s,
        ‖Q.estimate ⟨0, by omega⟩ x' y' ω - x' ⟨0, by omega⟩‖ ≤ K₀ * δ := by
      filter_upwards [hae_signs] with ω hs; exact hpt ω hs
    exact ⟨hmeas, bounded_diff_integrals hsd hmeas hae_bnd⟩
  exact ⟨worstCaseMSE_le (fun x' y' hxy ↦ (hdata x' y' hxy).1.aestronglyMeasurable)
      (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.1) (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.2.1),
    worstCaseSqBias_le (fun x' y' hxy ↦ (hdata x' y' hxy).2.1)
      (fun x' y' hxy ↦ (hdata x' y' hxy).2.2.2.2)⟩

end Papers.arxiv_2102_02525
