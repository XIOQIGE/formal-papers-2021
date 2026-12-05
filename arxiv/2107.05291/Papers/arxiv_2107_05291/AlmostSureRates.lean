module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.AlmostSureIterateRate

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Almost Sure Convergence Rates (`theo:asrates`)

Formalization of Theorem `theo:asrates` (`\eqref{eq:asrateVn}`, `\eqref{eq:asrateSnSGN}`, and the
projected inverse rate repairing `\eqref{eq:asrateinvSnSGN}`) in
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`):

1. **Iterate rate (`\eqref{eq:asrateVn}`)**: `‖V̂_n - v*‖² = O(log n / n)` a.s. (imported from
   `AlmostSureIterateRate`).
2. **Preconditioner rate (`\eqref{eq:asrateSnSGN}`)**: combining the entrywise Freedman martingale
   rate `O(√(n log n) / n)` with the Lipschitz Cesàro bound
   `n⁻¹ ∑_{k=1}^n ‖V̂_{k-1} - v*‖ = O(n^{-β})` and the regularization tail bound
   `‖n⁻¹ R_n‖_F ≤ C_R n^{-β}` gives `‖S̄_n - G_*‖_F = O(n^{-β})` a.s.
3. **Projected inverse rate (sharp form of `\eqref{eq:asrateinvSnSGN}`)**: via the Schur
   resolvent identity `P_J S̄_n⁻¹ P_J - G_*⁻ = G_*⁻ (G_* - schurProjMat S̄_n) (P_J S̄_n⁻¹ P_J)`,
   we deduce `‖P_J S̄_n⁻¹ P_J - G_*⁻‖_F = O(n^{-β})` a.s.

## Source correspondence

* Section 3.2 (`theo:asrates`) and Section 6.2 of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Preconditioner Rate (`\eqref{eq:asrateSnSGN}`) -/

section PreconditionerRates

private lemma ae_sum_sgnSBar_mart_entry_le {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (a b : Fin J) :
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 1 n,
        ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp a *
         (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp b -
         gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) a b)| ≤
        C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas
  have hcont_G : Continuous (gradCov c ε μ ν) := continuous_gradCov c hε μ hν hν_sum hc_aem
  let F : X → EuclideanSpace ℝ (Fin J) → ℝ := fun x v ↦
    (gradhEps c ε ν x v).ofLp a * (gradhEps c ε ν x v).ofLp b
  have hF_comp : ∀ {m : MeasurableSpace Ω} {ξ : Ω → X} {v : Ω → EuclideanSpace ℝ (Fin J)},
      Measurable[m] ξ → Measurable[m] v → Measurable[m] (fun ω ↦ F (ξ ω) (v ω)) := by
    intro m ξ v hξ hv
    have hg := measurable_gradhEps_comp c ε ν hc_meas hξ hv
    exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) a).measurable.comp hg).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) b).measurable.comp hg)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hg_m := measurable_gradhEps_comp c ε ν hc_meas measurable_fst measurable_snd
    exact ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) a).measurable.comp hg_m).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) b).measurable.comp hg_m)
  have hF_bdd : ∀ x v, |F x v| ≤ 4 := fun x v ↦ by
    have ha : |(gradhEps c ε ν x v).ofLp a| ≤ 2 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradhEps c ε ν x v) a).trans (norm_gradhEps_le c ε hν hν_sum x v)
    have hb : |(gradhEps c ε ν x v).ofLp b| ≤ 2 := by
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradhEps c ε ν x v) b).trans (norm_gradhEps_le c ε hν hν_sum x v)
    rw [abs_mul]
    nlinarith [abs_nonneg ((gradhEps c ε ν x v).ofLp a),
      abs_nonneg ((gradhEps c ε ν x v).ofLp b)]
  have hG_ab_bdd : ∀ v, |gradCov c ε μ ν v a b| ≤ 4 := fun v ↦ by
    rw [gradCov_apply]
    calc |∫ x, F x v ∂μ| ≤ ∫ x, |F x v| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ F x v)
      _ ≤ ∫ _x, (4 : ℝ) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const 4) (ae_of_all _ fun x ↦ hF_bdd x v)
      _ = 4 := by simp
  let d : ℕ → Ω → ℝ := fun k ω ↦
    F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
      gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b
  have hd_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k) := fun k ↦ by
    have hV_k : Measurable[ℱ (k + 1)] (sgnV c ε ν Xseq V₀ 0 γ β k) :=
      (hadpV k).mono (ℱ.mono k.le_succ) le_rfl
    have h1 := hF_comp (hX_meas k) hV_k
    have h2 : Measurable[ℱ (k + 1)] (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b) :=
      (Continuous.matrix_elem hcont_G a b).measurable.comp hV_k
    exact (h1.sub h2).stronglyMeasurable
  have hd_bdd : ∀ k ω, |d k ω| ≤ 8 := fun k ω ↦ by
    calc |d k ω| ≤ |F (Xseq (k + 1) ω) _| + |gradCov c ε μ ν _ a b| := abs_sub _ _
      _ ≤ 4 + 4 := add_le_add (hF_bdd _ _) (hG_ab_bdd _)
      _ = 8 := by norm_num
  have hd_mean : ∀ k, μProb[d k | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
    have hF_int : Integrable (fun ω ↦
        F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb := by
      have h1 := hF_comp ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
        ((hadpV k).mono (ℱ.le k) le_rfl)
      exact Integrable.of_bound h1.stronglyMeasurable.aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bdd _ _)
    have hG_sm : StronglyMeasurable[ℱ k] (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b) :=
      (Continuous.matrix_elem hcont_G a b).comp_stronglyMeasurable (hadpV k).stronglyMeasurable
    have hG_int : Integrable (fun ω ↦
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b) μProb :=
      Integrable.of_bound (hG_sm.mono (ℱ.le k)).aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hG_ab_bdd _)
    have hcf := condExp_comp_of_indep (ℱ.le k) ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
      (hX_law k) (hX_indep k) (hadpV k) hF_meas hF_int
    have hcg : μProb[fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b | ℱ k] =
        fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b :=
      condExp_of_stronglyMeasurable (ℱ.le k) hG_sm hG_int
    have hd_eq : d k =
        (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) -
        fun ω ↦ gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω) a b := rfl
    filter_upwards [condExp_sub hF_int hG_int (ℱ k), hcf] with ω hsub h1
    change μProb[d k | ℱ k] ω = 0
    rw [hd_eq, hsub]
    dsimp only [Pi.sub_apply]
    rw [h1, hcg, ← gradCov_apply, sub_self]
  filter_upwards [ae_abs_sum_range_le_sqrt_mul_log (by norm_num : (0 : ℝ) ≤ 8)
    hd_meas hd_bdd hd_mean] with ω ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun n ↦ ?_⟩
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n,
      (F (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) -
        gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) a b) =
      ∑ m ∈ Finset.range n, d m ω := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_range_succ, ih]
      simp [d]
  rw [hsum_eq]
  exact hbd n

/-- **Preconditioner almost sure rate (`\eqref{eq:asrateSnSGN}`) under `1/2 < orthLambdaMin Γ_*`**:
`‖S̄_n - G_*‖_F = O(n^{-β})` a.s. -/
theorem ae_frobenius_norm_sgnSBar_sub_gradCov_le_of_half_lt_gamma {X Ω : Type*}
    [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    open scoped Matrix.Norms.Frobenius in
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖sgnSBar c ε ν Xseq V₀ 0 γ β n ω - gradCov c ε μ ν vStar‖ ≤ C * (n : ℝ) ^ (-β) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ_lt1 : β < 1 := by linarith
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  set G := gradCov c ε μ ν vStar
  have hV_rate := ae_norm_sq_sgnV_sub_le_log_div_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth
    hvStar_orth hvStar_min hGpos hΓ_gt
  have hm_mart : ∀ᵐ ω ∂μProb, ∀ a b : Fin J, ∃ C > 0, ∀ n : ℕ,
      |∑ k ∈ Finset.Icc 1 n,
        ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp a *
         (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp b -
         gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) a b)| ≤
        C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      ae_sum_sgnSBar_mart_entry_le c hε μProb μ hν hν_sum Xseq V₀ γ β hc_meas hc_int
        hX_meas hX_law hX_indep hV0_meas a b
  have hδ_pos : 0 < 1 / 2 - β := by linarith
  obtain ⟨B_log, _, hBlog⟩ := bounded_rpow_neg_mul_sqrt_log hδ_pos
  have hBlog_pos : 0 < B_log := by
    have := hBlog 1 le_rfl
    have hlog3 : 0 < Real.sqrt (Real.log ((1 : ℝ) + 2)) :=
      Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
    simp only [Nat.cast_one, Real.one_rpow, one_mul] at this
    exact lt_of_lt_of_le hlog3 this
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  let C_R : ℝ := Real.sqrt J * γ * Mν / (1 - β)
  have hCR_nn : 0 ≤ C_R := by
    have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
    have : 0 < 1 - β := sub_pos.mpr hβ_lt1
    positivity
  open scoped Matrix.Norms.Frobenius in
  filter_upwards [hV_rate, hm_mart] with ω ⟨C_V, hCV_pos, hCV⟩ hM_ω
  choose C_ab hCab_pos hCab using hM_ω
  let C_m : ℝ := (J : ℝ) * Finset.univ.sup' ⟨(⟨0, hJ⟩, ⟨0, hJ⟩), Finset.mem_univ _⟩
    (fun p : Fin J × Fin J ↦ C_ab p.1 p.2)
  have hCm_pos : 0 < C_m := by
    have h0 := hCab_pos ⟨0, hJ⟩ ⟨0, hJ⟩
    have hsup := Finset.le_sup' (fun p : Fin J × Fin J ↦ C_ab p.1 p.2)
      (Finset.mem_univ ((⟨0, hJ⟩, ⟨0, hJ⟩) : Fin J × Fin J))
    exact mul_pos (Nat.cast_pos.mpr hJ) (lt_of_lt_of_le h0 hsup)
  let C_V1 : ℝ := max (Real.sqrt C_V * B_log) ‖sgnV c ε ν Xseq V₀ 0 γ β 1 ω - vStar‖
  have hCV1_nn : 0 ≤ C_V1 := le_trans (by positivity) (le_max_left _ _)
  have hV_rpow : ∀ m : ℕ, 1 ≤ m →
      ‖sgnV c ε ν Xseq V₀ 0 γ β m ω - vStar‖ ≤ C_V1 * (m : ℝ) ^ (-β) := fun m hm1 ↦ by
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · simp only [Nat.cast_one, Real.one_rpow, mul_one]; exact le_max_right _ _
    · have hm2 : 2 ≤ m := hm_gt1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hbd1 : ‖sgnV c ε ν Xseq V₀ 0 γ β m ω - vStar‖ ≤
          Real.sqrt C_V * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log ((m : ℝ) + 2)) := by
        have h1 : ‖sgnV c ε ν Xseq V₀ 0 γ β m ω - vStar‖ ≤
            Real.sqrt (C_V * (Real.log (m : ℝ) / (m : ℝ))) := Real.le_sqrt_of_sq_le (hCV m hm2)
        have hlog : Real.sqrt (Real.log (m : ℝ)) ≤ Real.sqrt (Real.log ((m : ℝ) + 2)) :=
          Real.sqrt_le_sqrt (Real.log_le_log hm_pos (by linarith))
        calc ‖sgnV c ε ν Xseq V₀ 0 γ β m ω - vStar‖
            ≤ Real.sqrt (C_V * (Real.log (m : ℝ) / (m : ℝ))) := h1
          _ = Real.sqrt C_V * (Real.sqrt (m : ℝ))⁻¹ * Real.sqrt (Real.log (m : ℝ)) := by
              rw [Real.sqrt_mul hCV_pos.le, Real.sqrt_div (Real.log_nonneg (by exact_mod_cast hm1)),
                div_eq_mul_inv]
              ring
          _ ≤ Real.sqrt C_V * (m : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log ((m : ℝ) + 2)) := by
              rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_left hlog (by positivity)
      have hpow_split : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (-(1 / 2 - β)) * (m : ℝ) ^ (-β) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      calc ‖sgnV c ε ν Xseq V₀ 0 γ β m ω - vStar‖
          ≤ Real.sqrt C_V * ((m : ℝ) ^ (-(1 / 2 - β)) * (m : ℝ) ^ (-β)) *
              Real.sqrt (Real.log ((m : ℝ) + 2)) := by rwa [← hpow_split]
        _ = Real.sqrt C_V * ((m : ℝ) ^ (-(1 / 2 - β)) * Real.sqrt (Real.log ((m : ℝ) + 2))) *
              (m : ℝ) ^ (-β) := by ring
        _ ≤ Real.sqrt C_V * B_log * (m : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hBlog m hm1) (Real.sqrt_nonneg _))
              (Real.rpow_nonneg hm_pos.le _)
        _ ≤ C_V1 * (m : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
  let G0_norm : ℝ := ‖gradCov c ε μ ν (V₀ ω) - G‖
  let C_tot : ℝ := Real.sqrt J + C_R + Real.sqrt 2 * B_log * C_m +
    G0_norm + (4 * Real.sqrt J / ε) * C_V1 / (1 - β)
  have hCtot_pos : 0 < C_tot := by
    have h1mβ : 0 < 1 - β := sub_pos.mpr hβ_lt1
    have hG0_nn : 0 ≤ G0_norm := norm_nonneg _
    have hSJ : 0 < Real.sqrt J := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJ)
    positivity
  refine ⟨C_tot, hCtot_pos, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let M_n : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun a b ↦
    ∑ k ∈ Finset.Icc 1 n,
      ((gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp a *
       (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp b -
       gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) a b)
  let G_sum : Matrix (Fin J) (Fin J) ℝ :=
    ∑ k ∈ Finset.Icc 1 n, (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) - G)
  have hMG : M_n + G_sum =
      (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp) -
      (n : ℝ) • G := by
    ext a b
    dsimp only [M_n, G_sum]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
  have hsplit : sgnSBar c ε ν Xseq V₀ 0 γ β n ω - G =
      (n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) +
      (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n +
      (n : ℝ)⁻¹ • M_n +
      (n : ℝ)⁻¹ • G_sum := by
    rw [sgnSBar_def, sgnS_eq_one_add_sum]
    have hsmul_MG : (n : ℝ)⁻¹ • M_n + (n : ℝ)⁻¹ • G_sum =
        (n : ℝ)⁻¹ • (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω)).ofLp) - G := by
      rw [← smul_add, hMG, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    rw [add_assoc ((n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) +
        (n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n), hsmul_MG, smul_add, smul_add]
    abel
  have hinv_le_rpow : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-β) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hN1 : ‖(n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)‖ ≤ Real.sqrt J * (n : ℝ) ^ (-β) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      frobenius_norm_one_le, mul_comm]
    exact mul_le_mul_of_nonneg_left hinv_le_rpow (Real.sqrt_nonneg _)
  have hN2 : ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ ≤ C_R * (n : ℝ) ^ (-β) := by
    have hbd := frobenius_norm_inv_smul_sgnRegMatrix_le hJ (fun j ↦ (hν j).le) hγ.le hβ0.le hβ_lt1
      hn1
    calc ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖
        ≤ C_R / (n : ℝ) ^ β := hbd
      _ = C_R * (n : ℝ) ^ (-β) := by rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  have hN3 : ‖(n : ℝ)⁻¹ • M_n‖ ≤ (Real.sqrt 2 * B_log * C_m) * (n : ℝ) ^ (-β) := by
    let S_ab := Finset.univ.sup' ⟨(⟨0, hJ⟩, ⟨0, hJ⟩), Finset.mem_univ _⟩
      (fun p : Fin J × Fin J ↦ C_ab p.1 p.2)
    have hM_frob : ‖M_n‖ ≤ C_m * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
      rw [frobenius_norm_eq_sqrt_sum_sq]
      let L : ℝ := Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
      have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
      have hsq : ∑ a : Fin J, ∑ b : Fin J, (M_n a b) ^ 2 ≤ (C_m * L) ^ 2 := by
        calc ∑ a : Fin J, ∑ b : Fin J, (M_n a b) ^ 2
            ≤ ∑ _a : Fin J, ∑ _b : Fin J, (S_ab * L) ^ 2 := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              have h1 : |M_n a b| ≤ S_ab * L := (hCab a b n).trans
                (mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (fun p : Fin J × Fin J ↦ C_ab p.1 p.2)
                    (Finset.mem_univ (a, b))) hL_nn)
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (C_m * L) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, C_m]
              ring
      exact (Real.sqrt_le_iff.mpr ⟨mul_nonneg hCm_pos.le hL_nn, hsq⟩)
    have hnp1 : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrpow_eq : (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) = (n : ℝ) ^ (-(1 / 2 - β)) * (n : ℝ) ^ (-β) := by
      have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      rw [hsqrt, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc ‖(n : ℝ)⁻¹ • M_n‖
        = (n : ℝ)⁻¹ * ‖M_n‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * (C_m * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hM_frob (inv_nonneg.mpr hn_pos.le)
      _ = C_m * ((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ C_m * ((n : ℝ)⁻¹ * (Real.sqrt 2 * Real.sqrt (n : ℝ))) *
            Real.sqrt (Real.log ((n : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnp1 (inv_nonneg.mpr hn_pos.le))
              hCm_pos.le)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * C_m * (((n : ℝ) ^ (-(1 / 2 - β)) * Real.sqrt (Real.log ((n : ℝ) + 2))) *
            (n : ℝ) ^ (-β)) := by
          rw [show (n : ℝ)⁻¹ * (Real.sqrt 2 * Real.sqrt (n : ℝ)) =
            Real.sqrt 2 * ((n : ℝ)⁻¹ * Real.sqrt (n : ℝ)) by ring, hrpow_eq]; ring
      _ ≤ Real.sqrt 2 * C_m * (B_log * (n : ℝ) ^ (-β)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hBlog n hn1) (Real.rpow_nonneg hn_pos.le _))
            (by positivity)
      _ = (Real.sqrt 2 * B_log * C_m) * (n : ℝ) ^ (-β) := by ring
  have hN4 : ‖(n : ℝ)⁻¹ • G_sum‖ ≤
      (G0_norm + (4 * Real.sqrt J / ε) * C_V1 / (1 - β)) * (n : ℝ) ^ (-β) := by
    have hsplit_sum : G_sum =
        (gradCov c ε μ ν (V₀ ω) - G) +
          ∑ k ∈ Finset.Icc 2 n, (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) - G) := by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      dsimp only [G_sum]
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, sgnV_zero]
    have htail_bd :
        ‖∑ k ∈ Finset.Icc 2 n, (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) - G)‖ ≤
          (4 * Real.sqrt J / ε) * C_V1 * ((n : ℝ) ^ (1 - β) / (1 - β)) := by
      calc ‖∑ k ∈ Finset.Icc 2 n, (gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) - G)‖
          ≤ ∑ k ∈ Finset.Icc 2 n,
              ‖gradCov c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β (k - 1) ω) - G‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 n,
              (4 * Real.sqrt J / ε) * (C_V1 * ((k - 1 : ℕ) : ℝ) ^ (-β)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            exact (frobenius_norm_gradCov_sub_le c hε μ hν hν_sum hc_aem vStar _).trans
              (mul_le_mul_of_nonneg_left (hV_rpow (k - 1) (by omega)) (by positivity))
        _ = (4 * Real.sqrt J / ε) * C_V1 * ∑ k ∈ Finset.Icc 2 n, ((k - 1 : ℕ) : ℝ) ^ (-β) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ (4 * Real.sqrt J / ε) * C_V1 * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (-β) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hshift : ∑ k ∈ Finset.Icc 2 n, ((k - 1 : ℕ) : ℝ) ^ (-β) =
                ∑ m ∈ Finset.Icc 1 (n - 1), (m : ℝ) ^ (-β) :=
              Finset.sum_bij (fun k _ ↦ k - 1)
                (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
                (fun k₁ hk₁ k₂ hk₂ h ↦ by
                  simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
                (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega,
                  Nat.add_sub_cancel m 1⟩)
                (fun _ _ ↦ rfl)
            rw [hshift]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
              (fun m _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _)
        _ ≤ (4 * Real.sqrt J / ε) * C_V1 * ((n : ℝ) ^ (1 - β) / (1 - β)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hβ0.le hβ_lt1 n) (by positivity)
    have hinv_rpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β) = (n : ℝ) ^ (-β) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
      congr 1; ring
    calc ‖(n : ℝ)⁻¹ • G_sum‖
        = (n : ℝ)⁻¹ * ‖G_sum‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * (G0_norm + (4 * Real.sqrt J / ε) * C_V1 * ((n : ℝ) ^ (1 - β) / (1 - β))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          rw [hsplit_sum]
          exact (norm_add_le _ _).trans (add_le_add le_rfl htail_bd)
      _ = G0_norm * (n : ℝ)⁻¹ +
            ((4 * Real.sqrt J / ε) * C_V1 / (1 - β)) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 - β)) := by ring
      _ ≤ G0_norm * (n : ℝ) ^ (-β) +
            ((4 * Real.sqrt J / ε) * C_V1 / (1 - β)) * (n : ℝ) ^ (-β) := by
          rw [hinv_rpow]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hinv_le_rpow (show 0 ≤ G0_norm from norm_nonneg _))
            le_rfl
      _ = (G0_norm + (4 * Real.sqrt J / ε) * C_V1 / (1 - β)) * (n : ℝ) ^ (-β) := by ring
  calc ‖sgnSBar c ε ν Xseq V₀ 0 γ β n ω - G‖
      ≤ ‖(n : ℝ)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)‖ +
          ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ +
          ‖(n : ℝ)⁻¹ • M_n‖ +
          ‖(n : ℝ)⁻¹ • G_sum‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ Real.sqrt J * (n : ℝ) ^ (-β) + C_R * (n : ℝ) ^ (-β) +
          (Real.sqrt 2 * B_log * C_m) * (n : ℝ) ^ (-β) +
          (G0_norm + (4 * Real.sqrt J / ε) * C_V1 / (1 - β)) * (n : ℝ) ^ (-β) :=
        add_le_add (add_le_add (add_le_add hN1 hN2) hN3) hN4
    _ = C_tot * (n : ℝ) ^ (-β) := by dsimp only [C_tot]; ring

end PreconditionerRates

/-! ### 2. Projected-Inverse Rate and Combined Theorem `theo:asrates` -/

section ProjectedInverseAndMain

/-- **Projected-inverse almost sure rate (sharp form of `\eqref{eq:asrateinvSnSGN}`) under
`1/2 < orthLambdaMin Γ_*`**: `‖P_J S̄_n⁻¹ P_J - G_*⁻‖_F = O(n^{-β})` a.s. -/
theorem ae_frobenius_norm_proj_sgnSBar_inv_sub_le_of_half_lt_gamma {X Ω : Type*}
    [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    open scoped Matrix.Norms.Frobenius in
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C * (n : ℝ) ^ (-β) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ_lt1 : β < 1 := by linarith
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  set G := gradCov c ε μ ν vStar
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  obtain ⟨C_S, N_S, hCS_nn, hNS1, hschur⟩ :=
    frobenius_norm_schurProjMat_sub_gradCov_le hJ c ε μ hν hν_sum hc_aem Xseq V₀ 0 hγ
      hβ0.le hβ_lt1 vStar
  have hS_rate := ae_frobenius_norm_sgnSBar_sub_gradCov_le_of_half_lt_gamma c hε μProb μ hν hν_sum
    Xseq V₀ hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth
    hvStar_orth hvStar_min hGpos hΓ_gt
  set δ : ℝ := (2 * (eigMax G.covariancePseudoInverse + 1))⁻¹
  have heig_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  have hδ : 0 < δ := by positivity
  open scoped Matrix.Norms.Frobenius in
  filter_upwards [hS_rate] with ω ⟨C_Sbar, hCSbar_pos, hSbar⟩
  have hschur_rpow : ∀ n ≥ N_S,
      ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)‖ ≤
        (C_Sbar + C_S) * (n : ℝ) ^ (-β) := fun n hn ↦ by
    have hn1 : 1 ≤ n := hNS1.trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    calc ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)‖
        ≤ ‖sgnSBar c ε ν Xseq V₀ 0 γ β n ω - G‖ + C_S / (n : ℝ) ^ β := hschur n ω hn
      _ ≤ C_Sbar * (n : ℝ) ^ (-β) + C_S * (n : ℝ) ^ (-β) := by
          have hdiv : C_S / (n : ℝ) ^ β = C_S * (n : ℝ) ^ (-β) := by
            rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le]
          rw [hdiv]
          exact add_le_add (hSbar n hn1) le_rfl
      _ = (C_Sbar + C_S) * (n : ℝ) ^ (-β) := by ring
  have hrpow_lim : Tendsto (fun n : ℕ ↦ (C_Sbar + C_S) * (n : ℝ) ^ (-β)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h0.const_mul (C_Sbar + C_S)
  obtain ⟨N_sm, hNsm⟩ := eventually_atTop.mp (hrpow_lim.eventually (gt_mem_nhds hδ))
  let N₀ : ℕ := max N_S N_sm
  have hN0_1 : 1 ≤ N₀ := hNS1.trans (le_max_left _ _)
  let B : ℝ := ‖G.covariancePseudoInverse‖ * (Real.sqrt J * (2 * eigMax G.covariancePseudoInverse))
  let C_tail : ℝ := B * (C_Sbar + C_S)
  have hCtail_nn : 0 ≤ C_tail := by positivity
  let S_fin : Finset ℕ := Finset.Icc 1 N₀
  have hSfin_ne : S_fin.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN0_1⟩⟩
  let C_pre : ℝ := S_fin.sup' hSfin_ne fun n ↦ (n : ℝ) ^ β *
    ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J - G.covariancePseudoInverse‖
  let C_fin : ℝ := max C_tail (max C_pre 1)
  refine ⟨C_fin, by positivity, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  by_cases hnS : n ≤ N₀
  · have hmem : n ∈ S_fin := Finset.mem_Icc.mpr ⟨hn1, hnS⟩
    have hle : (n : ℝ) ^ β *
        ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
          G.covariancePseudoInverse‖ ≤ C_pre :=
      Finset.le_sup' (fun (m : ℕ) ↦ (m : ℝ) ^ β *
        ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β m ω)⁻¹ * projJ J -
          G.covariancePseudoInverse‖) hmem
    have hbd : ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
        G.covariancePseudoInverse‖ ≤ C_pre * (n : ℝ) ^ (-β) := by
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hn_pos β)).mpr hle
    exact hbd.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg hn_pos.le _))
  · have hn_ge : N₀ ≤ n := le_of_not_ge hnS
    have hn_NS : N_S ≤ n := (le_max_left _ _).trans hn_ge
    have hn_Nsm : N_sm ≤ n := (le_max_right _ _).trans hn_ge
    have hSn_pd : (sgnSBar c ε ν Xseq V₀ 0 γ β n ω).PosDef := by
      rw [sgnSBar_def]
      exact (sgnS_posDef c ε (ν := ν) Xseq V₀ 0 hγ.le β n ω).smul
        (inv_pos.mpr (Nat.cast_pos.mpr hn1))
    have hsmall : ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)‖ ≤ δ :=
      (hschur_rpow n hn_NS).trans (hNsm n hn_Nsm).le
    have heig_C : eigMax (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J) ≤
        2 * eigMax G.covariancePseudoInverse :=
      eigMax_proj_inv_le_of_frobenius_small hJ hSn_pd hG_psd hGv hGpos hsmall
    have hC_psd : (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J).PosSemidef := by
      have heq : projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J =
          (projJ J)ᴴ * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
      rw [heq]; exact hSn_pd.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)
    have hC_frob : ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J‖ ≤
        Real.sqrt J * (2 * eigMax G.covariancePseudoInverse) :=
      (frobenius_norm_le_sqrt_mul_eigMax_of_posSemidef hJ hC_psd).trans
        (mul_le_mul_of_nonneg_left heig_C (Real.sqrt_nonneg J))
    have hres := proj_inv_sub_pinv_eq hSn_pd hG_psd hGv hGpos
    have hdiff : ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
        G.covariancePseudoInverse‖ ≤ C_tail * (n : ℝ) ^ (-β) := by
      rw [hres]
      calc ‖G.covariancePseudoInverse *
              (G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)) *
              (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J)‖
          ≤ ‖G.covariancePseudoInverse *
                (G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω))‖ *
              ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J‖ :=
            Matrix.frobenius_norm_mul _ _
        _ ≤ (‖G.covariancePseudoInverse‖ *
                ‖G - schurProjMat (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)‖) *
              (Real.sqrt J * (2 * eigMax G.covariancePseudoInverse)) :=
            mul_le_mul (Matrix.frobenius_norm_mul _ _) hC_frob (norm_nonneg _) (by positivity)
        _ ≤ (‖G.covariancePseudoInverse‖ * ((C_Sbar + C_S) * (n : ℝ) ^ (-β))) *
              (Real.sqrt J * (2 * eigMax G.covariancePseudoInverse)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hschur_rpow n hn_NS) (norm_nonneg _)) (by positivity)
        _ = C_tail * (n : ℝ) ^ (-β) := by dsimp only [C_tail, B]; ring
    exact hdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hn_pos.le _))

/-- **Combined `theo:asrates` under `1/2 < orthLambdaMin Γ_*` and `V₀ ∈ L¹(μProb)`**. -/
theorem sgn_almostSureRates_of_half_lt_gamma {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1 / 2) (hγ : 0 < γ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_int : Integrable V₀ μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    open scoped Matrix.Norms.Frobenius in
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ))) ∧
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖sgnSBar c ε ν Xseq V₀ 0 γ β n ω - gradCov c ε μ ν vStar‖ ≤ C * (n : ℝ) ^ (-β)) ∧
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C * (n : ℝ) ^ (-β)) :=
  ⟨ae_norm_sq_sgnV_sub_le_log_div_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth hvStar_min
    hGpos hΓ_gt,
   ae_frobenius_norm_sgnSBar_sub_gradCov_le_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
    hvStar_min hGpos hΓ_gt,
   ae_frobenius_norm_proj_sgnSBar_inv_sub_le_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth
    hvStar_min hGpos hΓ_gt⟩

/-- **Theorem `theo:asrates` (`\eqref{eq:asrateVn}`, `\eqref{eq:asrateSnSGN}`, and projected
`\eqref{eq:asrateinvSnSGN}`)**: under `α = 0`, `0 < β < 1/2`, `0 < γ`, `V₀ ∈ L²(μProb)` in
`vJOrth J`, `0 < orthLambdaMin G_*`, and the repaired keystone condition
`max(ν) ≤ (1 + ε) orthLambdaMin (∇² H_ε(v*))`, we obtain:
1. `‖V̂_n - v*‖² = O(log n / n)` a.s.,
2. `‖S̄_n - G_*‖_F = O(n^{-β})` a.s., and
3. `‖P_J S̄_n⁻¹ P_J - G_*⁻‖_F = O(n^{-β})` a.s. -/
theorem sgn_almostSureRates {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar)) :
    open scoped Matrix.Norms.Frobenius in
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ))) ∧
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖sgnSBar c ε ν Xseq V₀ 0 γ β n ω - gradCov c ε μ ν vStar‖ ≤ C * (n : ℝ) ^ (-β)) ∧
    (∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ‖projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J -
        (gradCov c ε μ ν vStar).covariancePseudoInverse‖ ≤ C * (n : ℝ) ^ (-β)) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix_at_minimizer hJ2 c hε μ hν hν_sum hc_aem
    hgrad0 hGpos hcond
  exact sgn_almostSureRates_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas (hV0_L2.integrable one_le_two) hV0_orth
    hvStar_orth hvStar_min hGpos (by linarith)

end ProjectedInverseAndMain

end Papers.arxiv_2107_05291
