module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.LeastSquaresHighDimTheorem1Helpers

import Papers.arxiv_2106_02589.LeastSquaresHighDimLemmas
import Mathlib.Analysis.Matrix.PosDef

/-!
# High-Dimensional OLS Comparison (`arXiv:2106.02589`, Section 2.2)

Formalizes Theorem 1 (`main.tex:228--234`) of Section 2.2 / Appendix A.2 of
`arXiv:2106.02589` across the entire high-dimensional regime `γ ∈ [0, 1 / 2)`, under standard Lean
axioms:

* `Papers.arxiv_2106_02589.highdim_variance_ratio_tendsto`: for `K = 2` Gaussian clusters
  `X_{k,t} ~ N(1 μ_{k,t}^T, I)` (`t ∈ Fin 2`) with `m_{k,t} / n_k → λ_t⁻¹`, `p_k / n_k → γ`,
  `0 ≤ γ < 1 / 2`, `λ_t γ < 1`, and independent test covariate `x_* ~ N(0, I_p)`,
  `mergedCondVar X_k x_* / ensembleOptCondVar X_k x_* →_P (1 - 2 γ) / (1 - γ)`
  (including `γ = 0`, where the ratio converges to `1`).

The rank-interlacing bound (`abs_trace_inv_sub_trace_inv_le_of_rank_sub_le` together with
`rank_gramMatrix_sub_le_two` and `rank_gramMatrix_merged_sub_le_four`) holds uniformly in the
cluster means `μ_{k,t}`, so no uniform bound on `‖μ_{k,t}‖` is needed in the formalization.

## Source correspondence

* `main.tex` (lines 228--234, 467--598): Theorem 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_02589

private lemma measurable_gramMatrix (m p : ℕ) :
    Measurable (ProbabilityTheory.gramMatrix :
      Matrix (Fin m) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp_rw [ProbabilityTheory.gramMatrix_apply]
  exact Finset.measurable_fun_sum Finset.univ fun r _ ↦
    (Matrix.measurable_apply (i := r) (j := i)).mul
      (Matrix.measurable_apply (i := r) (j := j))

private lemma measurable_smul_gramMatrix (s : ℝ) (m p : ℕ) :
    Measurable (fun X : Matrix (Fin m) (Fin p) ℝ ↦ s • ProbabilityTheory.gramMatrix X) :=
  (measurable_gramMatrix m p).const_smul s

private lemma measurable_gramMatrix_add_smul (s : ℝ) (m₀ m₁ p : ℕ) :
    Measurable (fun q : Matrix (Fin m₀) (Fin p) ℝ × Matrix (Fin m₁) (Fin p) ℝ ↦
      s • (ProbabilityTheory.gramMatrix q.1 + ProbabilityTheory.gramMatrix q.2)) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ProbabilityTheory.gramMatrix_apply]
  refine Measurable.const_mul ?_ s
  exact (Finset.measurable_fun_sum Finset.univ fun r _ ↦
    ((Matrix.measurable_apply (i := r) (j := i)).comp measurable_fst).mul
      ((Matrix.measurable_apply (i := r) (j := j)).comp measurable_fst)).add
    (Finset.measurable_fun_sum Finset.univ fun r _ ↦
      ((Matrix.measurable_apply (i := r) (j := i)).comp measurable_snd).mul
        ((Matrix.measurable_apply (i := r) (j := j)).comp measurable_snd))

private lemma tendsto_prob_rayleigh_mono {p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    {E_all : ∀ k, Set (Ω k)}
    (h_all : Tendsto (fun k ↦ (P k).real (E_all k)) atTop (𝓝 0))
    {S : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ} {c_big c_small : ℝ}
    (hc_le : c_small ≤ c_big)
    (h_imp : ∀ k ω, ω ∉ E_all k →
      ∀ w : Fin (p k) → ℝ, c_big * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S k ω *ᵥ w)) :
    Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c_small * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S k ω *ᵥ w))}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_all
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  by_contra hnot
  apply hω
  intro w
  have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  exact (mul_le_mul_of_nonneg_right hc_le hww).trans (h_imp k ω hnot w)

/-- **Theorem 1 (`arXiv:2106.02589`, high-dimensional OLS variance ratio)**:
For `K = 2` shifted standard Gaussian clusters `X_{k,t} ~ N(1 μ_{k,t}^T, I)` (`t ∈ Fin 2`)
and independent test vector `x_* ~ N(0, I_p)`, if `p_k → ∞`, `m_{k,t} → ∞`,
`m_{k,t} / n_k → λ_t⁻¹`, `p_k / n_k → γ ∈ [0, 1 / 2)` (`n_k = m_{k,0} + m_{k,1}`), and
`λ_t γ < 1` for each `t`, then
`mergedCondVar X_k x_* / ensembleOptCondVar X_k x_* →_P (1 - 2 γ) / (1 - γ)`. -/
theorem highdim_variance_ratio_tendsto {p : ℕ → ℕ} {m : ℕ → Fin 2 → ℕ} {γ : ℝ}
    {lam : Fin 2 → ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) (1 / 2)) (hlam_pos : ∀ t, 0 < lam t)
    (hlam_lt : ∀ t, lam t * γ < 1) (hp : Tendsto p atTop atTop)
    (hm : ∀ t, Tendsto (fun k ↦ m k t) atTop atTop)
    (hm_ratio : ∀ t, Tendsto (fun k ↦ (m k t : ℝ) / (∑ s : Fin 2, m k s : ℕ))
      atTop (𝓝 (lam t)⁻¹))
    (hpn : Tendsto (fun k ↦ (p k : ℝ) / (∑ s : Fin 2, m k s : ℕ)) atTop (𝓝 γ))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    (μ : ∀ k, Fin 2 → Fin (p k) → ℝ)
    {X : ∀ k (t : Fin 2), Ω k → Matrix (Fin (m k t)) (Fin (p k)) ℝ}
    (hX_law : ∀ k t, HasLaw (X k t)
      (matrixNormalMeasure (Matrix.of fun _ j ↦ μ k t j) 1 1) (P k))
    (hX_indep : ∀ k, IndepFun (X k 0) (X k 1) (P k))
    {xStar : ∀ k, Ω k → Fin (p k) → ℝ}
    (hxStar_law : ∀ k, HasLaw (xStar k)
      (Measure.pi fun _ : Fin (p k) ↦ gaussianReal 0 1) (P k))
    (hxStar_indep : ∀ k, IndepFun (xStar k) (fun ω ↦ (X k 0 ω, X k 1 ω)) (P k)) :
    TendstoInProbSeq P
      (fun k ω ↦ mergedCondVar (fun t ↦ X k t ω) (xStar k ω) /
        ensembleOptCondVar (fun t ↦ X k t ω) (xStar k ω))
      ((1 - 2 * γ) / (1 - γ)) := by
  have hγ1 : γ < 1 := lt_trans hγ.2 (by norm_num)
  let n : ℕ → ℕ := fun k ↦ m k 0 + m k 1
  have hn_eq : ∀ k, (∑ s : Fin 2, m k s : ℕ) = n k := fun k ↦ Fin.sum_univ_two (m k)
  have hm_ratio' : ∀ t, Tendsto (fun k ↦ (m k t : ℝ) / n k) atTop (𝓝 (lam t)⁻¹) := fun t ↦ by
    simpa only [hn_eq] using hm_ratio t
  have hpn' : Tendsto (fun k ↦ (p k : ℝ) / n k) atTop (𝓝 γ) := by
    simpa only [hn_eq] using hpn
  have hn_tend : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ _) (hm 0)
  have hev_p : ∀ᶠ k in atTop, 0 < p k := hp.eventually (eventually_gt_atTop 0)
  have hev_m0 : ∀ᶠ k in atTop, 0 < m k 0 := (hm 0).eventually (eventually_gt_atTop 0)
  have hev_m1 : ∀ᶠ k in atTop, 0 < m k 1 := (hm 1).eventually (eventually_gt_atTop 0)
  have hev_n : ∀ᶠ k in atTop, 0 < n k := hn_tend.eventually (eventually_gt_atTop 0)
  have hlam_sum : (lam 0)⁻¹ + (lam 1)⁻¹ = 1 := by
    have hadd : Tendsto (fun k ↦ (m k 0 : ℝ) / n k + (m k 1 : ℝ) / n k) atTop
        (𝓝 ((lam 0)⁻¹ + (lam 1)⁻¹)) := (hm_ratio' 0).add (hm_ratio' 1)
    have h1 : Tendsto (fun k ↦ (m k 0 : ℝ) / n k + (m k 1 : ℝ) / n k) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_n] with k hk
      have hkR : (n k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [← add_div, show (m k 0 : ℝ) + m k 1 = (n k : ℝ) by dsimp only [n]; push_cast; rfl,
        div_self hkR]
    exact tendsto_nhds_unique hadd h1
  have hpm : ∀ t : Fin 2, Tendsto (fun k ↦ (p k : ℝ) / m k t) atTop (𝓝 (lam t * γ)) := by
    intro t
    have hdiv := hpn'.div (hm_ratio' t) (inv_ne_zero (hlam_pos t).ne')
    rw [div_inv_eq_mul, mul_comm γ (lam t)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [(hm t).eventually (eventually_gt_atTop 0), hev_n] with k hmk hnk
    have hmkR : (m k t : ℝ) ≠ 0 := by exact_mod_cast hmk.ne'
    have hnkR : (n k : ℝ) ≠ 0 := by exact_mod_cast hnk.ne'
    change ((p k : ℝ) / n k) / ((m k t : ℝ) / n k) = (p k : ℝ) / m k t
    field_simp [hmkR, hnkR]
  let Z : ∀ k (t : Fin 2), Ω k → Matrix (Fin (m k t)) (Fin (p k)) ℝ := fun k t ω ↦
    X k t ω - Matrix.of fun _ j ↦ μ k t j
  have hZ_law : ∀ k t, HasLaw (Z k t) (stdGaussianMatrix (m k t) (p k)) (P k) :=
    fun k t ↦ hasLaw_sub_mean_stdGaussianMatrix (hX_law k t)
  have hZ_indep : ∀ k, IndepFun (Z k 0) (Z k 1) (P k) := fun k ↦
    (hX_indep k).comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  let Z_M : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (p k)) ℝ := fun k ω ↦
    unsplitRows (Z k 0 ω) (Z k 1 ω)
  have hZM_law : ∀ k, HasLaw (Z_M k) (stdGaussianMatrix (n k) (p k)) (P k) :=
    fun k ↦ hasLaw_unsplitRows_stdGaussianMatrix (hZ_law k 0) (hZ_law k 1) (hZ_indep k)
  let SX_t : Fin 2 → ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun t k ω ↦
    (m k t : ℝ)⁻¹ • gramMatrix (X k t ω)
  let SZ_t : Fin 2 → ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun t k ω ↦
    (m k t : ℝ)⁻¹ • gramMatrix (Z k t ω)
  let SX_M : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω ↦
    (n k : ℝ)⁻¹ • gramMatrix (mergedDesign fun t ↦ X k t ω)
  let SZ_M : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun k ω ↦
    (n k : ℝ)⁻¹ • gramMatrix (Z_M k ω)
  obtain ⟨cX, hcX_pos, hcX_tend⟩ := tendsto_prob_minEigenvalue_clusters_and_merged_ge
    (K := 2) (by norm_num) hlam_lt hp hm hpm hX_law
  have hZ_mn : ∀ k (t : Fin 2), HasLaw (Z k t)
      (matrixNormalMeasure (Matrix.of fun (_ : Fin (m k t)) (_ : Fin (p k)) ↦ (0 : ℝ)) 1 1)
      (P k) := fun k t ↦ by
    have h0 : (Matrix.of fun (_ : Fin (m k t)) (_ : Fin (p k)) ↦ (0 : ℝ)) = 0 := by ext; rfl
    rw [h0, ← stdGaussianMatrix_def]
    exact hZ_law k t
  obtain ⟨cZ, hcZ_pos, hcZ_tend⟩ := tendsto_prob_minEigenvalue_clusters_and_merged_ge
    (K := 2) (by norm_num) hlam_lt hp hm hpm hZ_mn
  let c : ℝ := min cX cZ
  have hc_pos : 0 < c := lt_min hcX_pos hcZ_pos
  have hcX_le : c ≤ cX := min_le_left _ _
  have hcZ_le : c ≤ cZ := min_le_right _ _
  have hSX_ray : ∀ t : Fin 2, Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (SX_t t k ω *ᵥ w))}) atTop (𝓝 0) := fun t ↦
    tendsto_prob_rayleigh_mono hcX_tend hcX_le fun k ω hω ↦
      (not_not.mp hω).1 t
  have hSX_M_ray : Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (SX_M k ω *ᵥ w))}) atTop (𝓝 0) :=
    tendsto_prob_rayleigh_mono hcX_tend hcX_le fun k ω hω ↦ by
      have h2 := (not_not.mp hω).2
      simpa only [hn_eq] using h2
  have hSZ_ray : ∀ t : Fin 2, Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (SZ_t t k ω *ᵥ w))}) atTop (𝓝 0) := fun t ↦
    tendsto_prob_rayleigh_mono hcZ_tend hcZ_le fun k ω hω ↦
      (not_not.mp hω).1 t
  have hSZ_M_ray : Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (SZ_M k ω *ᵥ w))}) atTop (𝓝 0) :=
    tendsto_prob_rayleigh_mono hcZ_tend hcZ_le fun k ω hω ↦ by
      have hgm : gramMatrix (Z_M k ω) = gramMatrix (mergedDesign fun t ↦ Z k t ω) :=
        gramMatrix_unsplitRows_eq_merged (fun t ↦ Z k t ω)
      dsimp only [SZ_M]
      rw [hgm]
      have h2 := (not_not.mp hω).2
      simpa only [hn_eq] using h2
  have hSX_isSymm : ∀ t k ω, (SX_t t k ω).IsSymm := fun t k ω ↦ by
    dsimp only [SX_t]
    exact (gramMatrix_isSymm (X k t ω)).smul (m k t : ℝ)⁻¹
  have hSX_M_isSymm : ∀ k ω, (SX_M k ω).IsSymm := fun k ω ↦ by
    dsimp only [SX_M]
    exact (gramMatrix_isSymm (mergedDesign fun t ↦ X k t ω)).smul (n k : ℝ)⁻¹
  have hSX_symm : ∀ t k ω, (SX_t t k ω).IsHermitian := fun t k ω ↦ hSX_isSymm t k ω
  have hSZ_symm : ∀ t k ω, (SZ_t t k ω).IsHermitian := fun t k ω ↦ by
    dsimp only [SZ_t]
    exact (gramMatrix_isSymm (Z k t ω)).smul (m k t : ℝ)⁻¹
  have hSX_M_symm : ∀ k ω, (SX_M k ω).IsHermitian := fun k ω ↦ hSX_M_isSymm k ω
  have hSZ_M_symm : ∀ k ω, (SZ_M k ω).IsHermitian := fun k ω ↦ by
    dsimp only [SZ_M]
    exact (gramMatrix_isSymm (Z_M k ω)).smul (n k : ℝ)⁻¹
  have hrank_t : ∀ t k ω, (SX_t t k ω - SZ_t t k ω).rank ≤ 2 := fun t k ω ↦ by
    have hX_eq : X k t ω = Z k t ω + Matrix.of fun _ j ↦ μ k t j :=
      (sub_add_cancel _ _).symm
    dsimp only [SX_t, SZ_t]
    rw [hX_eq]
    exact rank_gramMatrix_sub_le_two (m k t : ℝ)⁻¹ (Z k t ω) (μ k t)
  have hrank_M : ∀ k ω, (SX_M k ω - SZ_M k ω).rank ≤ 4 := fun k ω ↦ by
    have hX_eq : (fun t ↦ X k t ω) = fun t ↦ Z k t ω + Matrix.of fun _ j ↦ μ k t j :=
      funext fun t ↦ (sub_add_cancel _ _).symm
    have hgm : gramMatrix (Z_M k ω) = gramMatrix (mergedDesign fun t ↦ Z k t ω) :=
      gramMatrix_unsplitRows_eq_merged (fun t ↦ Z k t ω)
    dsimp only [SX_M, SZ_M]
    rw [hX_eq, hgm]
    exact rank_gramMatrix_merged_sub_le_four (n k : ℝ)⁻¹ (fun t ↦ Z k t ω) (μ k)
  have htr_Z_t : ∀ t : Fin 2,
      TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SZ_t t k ω)⁻¹.trace) (1 - lam t * γ)⁻¹ := by
    intro t
    rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
    · have hpm0 : Tendsto (fun k ↦ (p k : ℝ) / m k t) atTop (𝓝 0) := by
        simpa only [mul_zero] using hpm t
      have h0 : TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SZ_t t k ω)⁻¹.trace) 1 := by
        dsimp only [SZ_t]
        exact (tendstoInProbSeq_def _ _ _).mpr
          (tendsto_prob_normTrace_inv_stdGaussian_zero hp (hm t) hpm0 (fun k ↦ hZ_law k t))
      simpa only [mul_zero, sub_zero, inv_one] using h0
    · dsimp only [SZ_t]
      exact (tendstoInProbSeq_def _ _ _).mpr
        (tendsto_prob_normTrace_inv_stdGaussian_pos (mul_pos (hlam_pos t) hγ_pos)
          (hlam_lt t) hp (hm t) (hpm t) (fun k ↦ hZ_law k t))
  have htr_Z_M :
      TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SZ_M k ω)⁻¹.trace) (1 - γ)⁻¹ := by
    rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
    · have h0 : TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SZ_M k ω)⁻¹.trace) 1 := by
        dsimp only [SZ_M]
        exact (tendstoInProbSeq_def _ _ _).mpr
          (tendsto_prob_normTrace_inv_stdGaussian_zero hp hn_tend hpn' hZM_law)
      simpa only [sub_zero, inv_one] using h0
    · dsimp only [SZ_M]
      exact (tendstoInProbSeq_def _ _ _).mpr
        (tendsto_prob_normTrace_inv_stdGaussian_pos hγ_pos hγ1 hp hn_tend hpn' hZM_law)
  have htr_X_t : ∀ t : Fin 2,
      TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SX_t t k ω)⁻¹.trace) (1 - lam t * γ)⁻¹ :=
    fun t ↦ (tendstoInProbSeq_def _ _ _).mpr
      (tendsto_prob_normTrace_inv_shifted_sub hp (hSX_symm t) (hSZ_symm t) (hrank_t t)
        hc_pos (hSX_ray t) (hSZ_ray t) ((tendstoInProbSeq_def _ _ _).mp (htr_Z_t t)))
  have htr_X_M :
      TendstoInProbSeq P (fun k ω ↦ (p k : ℝ)⁻¹ * (SX_M k ω)⁻¹.trace) (1 - γ)⁻¹ :=
    (tendstoInProbSeq_def _ _ _).mpr
      (tendsto_prob_normTrace_inv_shifted_sub hp hSX_M_symm hSZ_M_symm hrank_M hc_pos
        hSX_M_ray hSZ_M_ray ((tendstoInProbSeq_def _ _ _).mp htr_Z_M))
  let Q_t : Fin 2 → ∀ k, Ω k → ℝ := fun t k ω ↦
    (p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((SX_t t k ω)⁻¹ *ᵥ xStar k ω))
  let Q_M : ∀ k, Ω k → ℝ := fun k ω ↦
    (p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((SX_M k ω)⁻¹ *ᵥ xStar k ω))
  have hQ_t : ∀ t : Fin 2, TendstoInProbSeq P (Q_t t) (1 - lam t * γ)⁻¹ := by
    intro t
    have hmeas_t : ∀ k, AEMeasurable (SX_t t k) (P k) := fun k ↦
      (measurable_smul_gramMatrix (m k t : ℝ)⁻¹ (m k t) (p k)).comp_aemeasurable
        (hX_law k t).aemeasurable
    have hind_t : ∀ k, IndepFun (xStar k) (SX_t t k) (P k) := fun k ↦ by
      fin_cases t
      · let f0 : Matrix (Fin (m k 0)) (Fin (p k)) ℝ × Matrix (Fin (m k 1)) (Fin (p k)) ℝ →
            Matrix (Fin (p k)) (Fin (p k)) ℝ := fun q ↦ (m k 0 : ℝ)⁻¹ • gramMatrix q.1
        have hf0 : Measurable f0 :=
          (measurable_smul_gramMatrix (m k 0 : ℝ)⁻¹ (m k 0) (p k)).comp measurable_fst
        exact (hxStar_indep k).comp measurable_id hf0
      · let f1 : Matrix (Fin (m k 0)) (Fin (p k)) ℝ × Matrix (Fin (m k 1)) (Fin (p k)) ℝ →
            Matrix (Fin (p k)) (Fin (p k)) ℝ := fun q ↦ (m k 1 : ℝ)⁻¹ • gramMatrix q.2
        have hf1 : Measurable f1 :=
          (measurable_smul_gramMatrix (m k 1 : ℝ)⁻¹ (m k 1) (p k)).comp measurable_snd
        exact (hxStar_indep k).comp measurable_id hf1
    have hdiff' := tendsto_prob_quadForm_inv_sub_normTrace (S := SX_t t) hp hxStar_law hmeas_t
      (hSX_isSymm t) hind_t hc_pos (hSX_ray t)
    have hdiff : TendstoInProbSeq P (fun k ω ↦
        (p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((SX_t t k ω)⁻¹ *ᵥ xStar k ω)) -
          (p k : ℝ)⁻¹ * (SX_t t k ω)⁻¹.trace) 0 := by
      rw [tendstoInProbSeq_def]
      intro ε hε
      simpa only [sub_zero] using hdiff' ε hε
    have hsum := tendstoInProbSeq_add hdiff (htr_X_t t)
    rw [zero_add] at hsum
    exact tendstoInProbSeq_congr_eventually (.of_forall fun k ω ↦ by dsimp only [Q_t]; ring) hsum
  have hQ_M : TendstoInProbSeq P Q_M (1 - γ)⁻¹ := by
    have hSX_M_pair : ∀ k ω,
        SX_M k ω = (n k : ℝ)⁻¹ • (gramMatrix (X k 0 ω) + gramMatrix (X k 1 ω)) := fun k ω ↦ by
      dsimp only [SX_M]
      rw [gramMatrix_mergedDesign_eq_sum, Fin.sum_univ_two]
    have hmeas_M : ∀ k, AEMeasurable (SX_M k) (P k) := fun k ↦ by
      let fM : Matrix (Fin (m k 0)) (Fin (p k)) ℝ × Matrix (Fin (m k 1)) (Fin (p k)) ℝ →
          Matrix (Fin (p k)) (Fin (p k)) ℝ :=
        fun q ↦ (n k : ℝ)⁻¹ • (gramMatrix q.1 + gramMatrix q.2)
      have hfM : Measurable fM := measurable_gramMatrix_add_smul (n k : ℝ)⁻¹ (m k 0) (m k 1) (p k)
      have heq : SX_M k = fM ∘ fun ω ↦ (X k 0 ω, X k 1 ω) := funext fun ω ↦ hSX_M_pair k ω
      rw [heq]
      exact hfM.comp_aemeasurable
        ((hX_law k 0).aemeasurable.prodMk (hX_law k 1).aemeasurable)
    have hind_M : ∀ k, IndepFun (xStar k) (SX_M k) (P k) := fun k ↦ by
      let fM : Matrix (Fin (m k 0)) (Fin (p k)) ℝ × Matrix (Fin (m k 1)) (Fin (p k)) ℝ →
          Matrix (Fin (p k)) (Fin (p k)) ℝ :=
        fun q ↦ (n k : ℝ)⁻¹ • (gramMatrix q.1 + gramMatrix q.2)
      have hfM : Measurable fM := measurable_gramMatrix_add_smul (n k : ℝ)⁻¹ (m k 0) (m k 1) (p k)
      exact ((hxStar_indep k).comp measurable_id hfM).congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun ω ↦ (hSX_M_pair k ω).symm)
    have hdiff' := tendsto_prob_quadForm_inv_sub_normTrace (S := SX_M) hp hxStar_law hmeas_M
      hSX_M_isSymm hind_M hc_pos hSX_M_ray
    have hdiff : TendstoInProbSeq P (fun k ω ↦
        (p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((SX_M k ω)⁻¹ *ᵥ xStar k ω)) -
          (p k : ℝ)⁻¹ * (SX_M k ω)⁻¹.trace) 0 := by
      rw [tendstoInProbSeq_def]
      intro ε hε
      simpa only [sub_zero] using hdiff' ε hε
    have hsum := tendstoInProbSeq_add hdiff htr_X_M
    rw [zero_add] at hsum
    exact tendstoInProbSeq_congr_eventually (.of_forall fun k ω ↦ by dsimp only [Q_M]; ring) hsum
  have hQ_t_inv : ∀ t : Fin 2, TendstoInProbSeq P (fun k ω ↦ (Q_t t k ω)⁻¹) (1 - lam t * γ) :=
    fun t ↦ by
      have hne : (1 - lam t * γ)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr (hlam_lt t)).ne'
      simpa only [inv_inv] using tendstoInProbSeq_inv hne (hQ_t t)
  have hterm : ∀ t : Fin 2,
      TendstoInProbSeq P (fun k ω ↦ ((m k t : ℝ) / n k) * (Q_t t k ω)⁻¹)
        ((lam t)⁻¹ * (1 - lam t * γ)) :=
    fun t ↦ tendstoInProbSeq_const_seq_mul (hm_ratio' t) (hQ_t_inv t)
  have hsum_term :
      TendstoInProbSeq P
        (fun k ω ↦ ((m k 0 : ℝ) / n k) * (Q_t 0 k ω)⁻¹ + ((m k 1 : ℝ) / n k) * (Q_t 1 k ω)⁻¹)
        (1 - 2 * γ) := by
    have hlim_eq : (lam 0)⁻¹ * (1 - lam 0 * γ) + (lam 1)⁻¹ * (1 - lam 1 * γ) = 1 - 2 * γ := by
      have h0 : (lam 0)⁻¹ * (1 - lam 0 * γ) = (lam 0)⁻¹ - γ := by
        rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (hlam_pos 0).ne', one_mul]
      have h1 : (lam 1)⁻¹ * (1 - lam 1 * γ) = (lam 1)⁻¹ - γ := by
        rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ (hlam_pos 1).ne', one_mul]
      rw [h0, h1]
      linarith [hlam_sum]
    rw [← hlim_eq]
    exact tendstoInProbSeq_add (hterm 0) (hterm 1)
  have hprod :
      TendstoInProbSeq P
        (fun k ω ↦ Q_M k ω *
          (((m k 0 : ℝ) / n k) * (Q_t 0 k ω)⁻¹ + ((m k 1 : ℝ) / n k) * (Q_t 1 k ω)⁻¹))
        ((1 - 2 * γ) / (1 - γ)) := by
    rw [show (1 - 2 * γ) / (1 - γ) = (1 - γ)⁻¹ * (1 - 2 * γ) by ring]
    exact tendstoInProbSeq_mul hQ_M hsum_term
  refine tendstoInProbSeq_congr_eventually ?_ hprod
  filter_upwards [hev_p, hev_m0, hev_m1, hev_n] with k hpk hm0 hm1 hnk
  intro ω
  have hpR : (p k : ℝ) ≠ 0 := by exact_mod_cast hpk.ne'
  have hm0R : (m k 0 : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hm1R : (m k 1 : ℝ) ≠ 0 := by exact_mod_cast hm1.ne'
  have hnR : (n k : ℝ) ≠ 0 := by exact_mod_cast hnk.ne'
  have hQM_eq : Q_M k ω = ((n k : ℝ) / p k) * mergedCondVar (fun t ↦ X k t ω) (xStar k ω) := by
    have hinv_M : (SX_M k ω)⁻¹ = (n k : ℝ) • (∑ t : Fin 2, gramMatrix (X k t ω))⁻¹ := by
      dsimp only [SX_M]
      rw [gramMatrix_mergedDesign_eq_sum, inv_smul_eq_inv_smul_inv (inv_ne_zero hnR), inv_inv]
    dsimp only [Q_M]
    rw [hinv_M, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mergedCondVar_def, ← mul_assoc,
      div_eq_inv_mul]
  have hQt_eq : ∀ t : Fin 2, (m k t : ℝ) ≠ 0 →
      ((m k t : ℝ) / n k) * (Q_t t k ω)⁻¹ =
        ((p k : ℝ) / n k) * (clusterCondVar (X k t ω) (xStar k ω))⁻¹ := fun t hmt ↦ by
    have hinv_t : (SX_t t k ω)⁻¹ = (m k t : ℝ) • (gramMatrix (X k t ω))⁻¹ := by
      dsimp only [SX_t]
      rw [inv_smul_eq_inv_smul_inv (inv_ne_zero hmt), inv_inv]
    dsimp only [Q_t]
    rw [hinv_t, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, clusterCondVar_def, ← mul_assoc,
      mul_inv, mul_inv, inv_inv, ← mul_assoc]
    have hcoef : ((m k t : ℝ) / n k) * ((p k : ℝ) * (m k t : ℝ)⁻¹) = (p k : ℝ) / n k := by
      field_simp [hmt, hnR]
    rw [hcoef]
  rw [hQM_eq, hQt_eq 0 hm0R, hQt_eq 1 hm1R, ← mul_add, ensembleOptCondVar_def, Fin.sum_univ_two,
    div_inv_eq_mul]
  have hcancel : ((n k : ℝ) / p k) * ((p k : ℝ) / n k) = 1 := by field_simp [hpR, hnR]
  calc (((n k : ℝ) / p k) * mergedCondVar (fun t ↦ X k t ω) (xStar k ω)) *
        (((p k : ℝ) / n k) * ((clusterCondVar (X k 0 ω) (xStar k ω))⁻¹ +
          (clusterCondVar (X k 1 ω) (xStar k ω))⁻¹))
      = (((n k : ℝ) / p k) * ((p k : ℝ) / n k)) *
          (mergedCondVar (fun t ↦ X k t ω) (xStar k ω) *
            ((clusterCondVar (X k 0 ω) (xStar k ω))⁻¹ +
              (clusterCondVar (X k 1 ω) (xStar k ω))⁻¹)) := by ring
    _ = mergedCondVar (fun t ↦ X k t ω) (xStar k ω) *
          ((clusterCondVar (X k 0 ω) (xStar k ω))⁻¹ +
            (clusterCondVar (X k 1 ω) (xStar k ω))⁻¹) := by rw [hcancel, one_mul]

end Papers.arxiv_2106_02589
