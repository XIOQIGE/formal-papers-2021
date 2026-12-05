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

public import Papers.arxiv_2107_05291.ProjectedInverse

import PaperLib.Probability.StochasticApproximation.StepSize
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Almost Sure Iterate Convergence Rate (`\eqref{eq:asrateVn}`)

Almost sure convergence rate `‖V̂_n - v*‖² = O(log n / n)` (`\eqref{eq:asrateVn}` of Theorem
`theo:asrates` in `arXiv:2107.05291`) for the stochastic Gauss–Newton iterate sequence with
`α = 0`, `0 < β < 1/2`, and `0 < γ`.

We prove the result under the sharp spectral gap condition `1/2 < orthLambdaMin Γ_*` (plus
`0 < orthLambdaMin G_*` and `V₀ ∈ L¹(μProb)`), using Freedman concentration on the truncated
martingale difference sequence `(CFC.sqrt G_* * A_n^*) ξ_{n+1}` and Chung's harmonic rate lemma
`ProbabilityTheory.chung_rate_harmonic_bigO` applied to `‖W_n‖ / √(log(n + 3))`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Linear-Algebraic, Scaling, and Measurability Helpers -/

section Helpers

private lemma toEuclideanLin_mul_apply {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma eigMax_zero_mat {J : ℕ} (hJ : 0 < J) :
    eigMax (0 : Matrix (Fin J) (Fin J) ℝ) = 0 := by
  obtain ⟨v, _, hveq⟩ := exists_unit_eq_eigMax hJ (0 : Matrix (Fin J) (Fin J) ℝ)
  simpa using hveq.symm

private lemma measurable_const_mul_mat {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    (C : Matrix (Fin J) (Fin J) ℝ) {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) :
    Measurable[m] (fun ω ↦ C * A ω) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (hA.eval_matrix (i := l) (j := j))

private lemma measurable_mat_mul_const {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (C : Matrix (Fin J) (Fin J) ℝ) :
    Measurable[m] (fun ω ↦ A ω * C) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (hA.eval_matrix (i := i) (j := l)).mul measurable_const

private lemma measurable_mat_toEuclideanLin_pair {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} {v : Ω → EuclideanSpace ℝ (Fin J)}
    (hA : Measurable[m] A) (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hcomp : ∀ i : Fin J, Measurable[m] (fun ω ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hA.eval_matrix (i := i) (j := j)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv)
  have heq : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) := by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcomp)

private lemma sgnS_inv_eq_inv_smul_sgnSBar_inv {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ =
      (n : ℝ)⁻¹ • (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
  have hSbar_pd : (sgnSBar c ε ν Xseq V₀ α γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).smul
      (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have hSbar_inv : (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * sgnSBar c ε ν Xseq V₀ α γ β n ω = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSbar_pd.det_pos.ne')
  have hmul :
      ((n : ℝ)⁻¹ • (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹) * sgnS c ε ν Xseq V₀ α γ β n ω = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← sgnSBar_def, hSbar_inv]
  exact Matrix.inv_eq_left_inv hmul

private lemma cfc_sqrt_mulVec_vJOrth {J : ℕ} (hJ : 0 < J) {G : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (v : EuclideanSpace ℝ (Fin J)) :
    (CFC.sqrt G).toEuclideanLin v ∈ vJOrth J := by
  refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
  rw [← toEuclideanLin_mul_apply, projJ_mul_cfc_sqrt hG hGv]

private lemma matrix_mul_posSemidef_toEuclideanLin_le {J : ℕ} (hJ : 0 < J)
    {A B : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (v : EuclideanSpace ℝ (Fin J)) :
    ‖(A * B).toEuclideanLin v‖ ≤ eigMax A * eigMax B * ‖v‖ := by
  rw [toEuclideanLin_mul_apply]
  have heigA : 0 ≤ eigMax A := eigMax_nonneg_of_posSemidef hJ hA
  calc ‖A.toEuclideanLin (B.toEuclideanLin v)‖
      ≤ eigMax A * ‖B.toEuclideanLin v‖ := norm_mulVec_le_eigMax_mul hJ hA _
    _ ≤ eigMax A * (eigMax B * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ hB v) heigA
    _ = eigMax A * eigMax B * ‖v‖ := by ring

lemma measurable_sgnSBar {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hc : ∀ j, Measurable (fun x ↦ c x j))
    (hX : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0 : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    Measurable[ℱ n] (sgnSBar c ε ν Xseq V₀ α γ β n) := by
  have hadpS := adapted_sgnS c ε ν Xseq V₀ α γ β hc hX hV0 n
  have hcont : Continuous (fun M : Matrix (Fin J) (Fin J) ℝ ↦ (n : ℝ)⁻¹ • M) :=
    continuous_const_smul _
  have heq : sgnSBar c ε ν Xseq V₀ α γ β n =
      fun ω ↦ (n : ℝ)⁻¹ • sgnS c ε ν Xseq V₀ α γ β n ω :=
    funext fun ω ↦ sgnSBar_def c ε ν Xseq V₀ α γ β n ω
  rw [heq]
  exact hcont.measurable.comp hadpS

lemma measurable_proj_sgnSBar_inv {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (ν : Fin J → ℝ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (α γ β : ℝ) (hc : ∀ j, Measurable (fun x ↦ c x j))
    (hX : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0 : StronglyMeasurable[ℱ 0] V₀) (n : ℕ) :
    Measurable[ℱ n] (fun ω ↦ projJ J * (sgnSBar c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) := by
  have hS := measurable_sgnSBar c ε ν Xseq V₀ α γ β hc hX hV0 n
  have hSinv := TauCeti.measurable_matrix_inv.comp hS
  exact measurable_mat_mul_const (measurable_const_mul_mat (projJ J) hSinv) (projJ J)

lemma bounded_rpow_neg_mul_sqrt_log {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (-δ) * Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ B := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_mul_sqrt_log_zero hδ).eventually (gt_mem_nhds one_pos))
  let S : Finset ℕ := Finset.Icc 1 (max N₀ 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N₀ 1⟩⟩
  let B₀ : ℝ := S.sup' hS_ne (fun n ↦ (n : ℝ) ^ (-δ) * Real.sqrt (Real.log ((n : ℝ) + 2)))
  refine ⟨max B₀ 1, le_max_right B₀ 1, fun n hn ↦ ?_⟩
  by_cases hnS : n ≤ max N₀ 1
  · exact (Finset.le_sup' (s := S)
      (f := fun m : ℕ ↦ (m : ℝ) ^ (-δ) * Real.sqrt (Real.log ((m : ℝ) + 2)))
      (Finset.mem_Icc.mpr ⟨hn, hnS⟩)).trans (le_max_left B₀ 1)
  · have hnN : N₀ ≤ n := (le_max_left N₀ 1).trans (le_of_not_ge hnS)
    exact (hN₀ n hnN).le.trans (le_max_right B₀ 1)

private lemma inv_sq_le_four_div_succ_sq {n : ℕ} (hn1 : 1 ≤ n) :
    (n : ℝ)⁻¹ ^ 2 ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have h1 : (n : ℝ)⁻¹ ≤ 2 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hnp1_pos, inv_mul_le_iff₀ hn_pos]; linarith
  calc (n : ℝ)⁻¹ ^ 2 ≤ (2 / ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = 4 / ((n : ℝ) + 1) ^ 2 := by rw [div_pow]; norm_num

private lemma sqrt_succ_div_succ_sq_eq {n : ℕ} :
    Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 =
      (((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)))⁻¹ := by
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr : ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) =
      ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.rpow_add hnp1_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hr]
  field_simp [hnp1_pos.ne', (Real.sqrt_pos.mpr hnp1_pos).ne']
  rw [Real.sq_sqrt hnp1_pos.le]

end Helpers

/-! ### 2. Freedman Concentration on Truncated Preconditioned Noise -/

section TruncatedNoise

private noncomputable def sgnNoise {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin J) :=
  gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
    gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)

private lemma sgnNoise_stronglyMeasurable {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (sgnNoise c ε μ ν Xseq V₀ γ β k) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  have hV_k1 : Measurable[ℱ (k + 1)] (sgnV c ε ν Xseq V₀ 0 γ β k) :=
    hadpV.mono (ℱ.mono k.le_succ) le_rfl
  have h1 := (measurable_gradhEps_comp c ε ν hc_meas (hX_meas k) hV_k1).stronglyMeasurable
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  exact h1.sub (hcont_g.comp_stronglyMeasurable hV_k1.stronglyMeasurable)

private lemma norm_sgnNoise_le {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (_hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (_hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ) (k : ℕ) (ω : Ω) :
    ‖sgnNoise c ε μ ν Xseq V₀ γ β k ω‖ ≤ 4 := by
  calc ‖gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω) -
          gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖
      ≤ ‖gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖ +
          ‖gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)‖ := norm_sub_le _ _
    _ ≤ 2 + 2 :=
        add_le_add (norm_gradhEps_le c ε hν hν_sum _ _)
          (norm_gradHEps_le c ε μ hν hν_sum _)
    _ = 4 := by norm_num

private lemma condExp_sgnNoise_coord {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (γ β : ℝ) (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (k : ℕ) (l : Fin J) :
    μProb[fun ω ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l | ℱ k] =ᵐ[μProb] 0 := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hadpV := adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas k
  let F : X → EuclideanSpace ℝ (Fin J) → ℝ := fun x v ↦ (gradhEps c ε ν x v).ofLp l
  have hF_meas : Measurable (Function.uncurry F) := by
    have hg := measurable_gradhEps_comp c ε ν hc_meas measurable_fst measurable_snd
    exact (PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) l).measurable.comp hg
  have hF_bdd : ∀ x v, |F x v| ≤ 2 := fun x v ↦ by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (gradhEps c ε ν x v) l).trans (norm_gradhEps_le c ε hν hν_sum x v)
  have hF_int : Integrable (fun ω ↦
      F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) μProb := by
    have hg := measurable_gradhEps_comp c ε ν hc_meas
      ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl) (hadpV.mono (ℱ.le k) le_rfl)
    have hm := (PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) l).measurable.comp hg
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bdd _ _)
  have hcf := condExp_comp_of_indep (ℱ.le k) ((hX_meas k).mono (ℱ.le (k + 1)) le_rfl)
    (hX_law k) (hX_indep k) hadpV hF_meas hF_int
  have hcont_g : Continuous (gradHEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasFDerivAt_gradHEps c hε μ hν hν_sum hc_aem v).differentiableAt.continuousAt
  have hG_sm : StronglyMeasurable[ℱ k]
      (fun ω ↦ (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)).ofLp l) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) l).comp hcont_g).comp_stronglyMeasurable
      hadpV.stronglyMeasurable
  have hG_int : Integrable
      (fun ω ↦ (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)).ofLp l) μProb := by
    refine Integrable.of_bound (hG_sm.mono (ℱ.le k)).aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)) l).trans
        (norm_gradHEps_le c ε μ hν hν_sum _)
  have hcg : μProb[fun ω ↦ (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)).ofLp l | ℱ k] =
      fun ω ↦ (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)).ofLp l :=
    condExp_of_stronglyMeasurable (ℱ.le k) hG_sm hG_int
  have hproj_int : ∀ v : EuclideanSpace ℝ (Fin J),
      ∫ x, F x v ∂μ = (gradHEps c ε μ ν v).ofLp l := fun v ↦ by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) l).integral_comp_comm
      (integrable_gradhEps c ε μ hν hν_sum hc_aem v)
    simpa [F, EuclideanSpace.coe_proj, gradHEps_def] using hcomm
  have hsub_eq : (fun ω ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l) =
      (fun ω ↦ F (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β k ω)) -
        fun ω ↦ (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β k ω)).ofLp l := rfl
  rw [hsub_eq]
  filter_upwards [condExp_sub hF_int hG_int (ℱ k), hcf] with ω hs h1
  simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 ⊢
  rw [hs, h1, hcg, hproj_int, sub_self]

private lemma projSgnSBarInv_posSemidef {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J).PosSemidef := by
  have hSbar_pd : (sgnSBar c ε ν Xseq V₀ 0 γ β n ω).PosDef := by
    rw [sgnSBar_def]
    exact (sgnS_posDef c ε (ν := ν) Xseq V₀ 0 hγ β n ω).smul (inv_pos.mpr (Nat.cast_pos.mpr hn))
  have heq : projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J =
      (projJ J)ᴴ * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]
  rw [heq]
  exact hSbar_pd.inv.posSemidef.conjTranspose_mul_mul_same (projJ J)

private noncomputable def sgnProjSBarInv {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J

private noncomputable def sgnTruncAStar {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β R_A : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  if n = 0 then 0
  else if eigMax (sgnProjSBarInv c ε ν Xseq V₀ γ β n ω) ≤ R_A then
    sgnProjSBarInv c ε ν Xseq V₀ γ β n ω
  else 0

private noncomputable def sgnTruncStep {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (γ β R_A : ℝ) (vStar : EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  if n = 0 then 0
  else (CFC.sqrt (gradCov c ε μ ν vStar) * sgnTruncAStar c ε ν Xseq V₀ γ β R_A n ω).toEuclideanLin
    (sgnNoise c ε μ ν Xseq V₀ γ β n ω)

private lemma ae_norm_sum_truncStep_le {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ : ℝ} (hγ : 0 < γ) (β : ℝ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (vStar : EuclideanSpace ℝ (Fin J)) :
    let G := gradCov c ε μ ν vStar
    let R_A := 2 * eigMax G.covariancePseudoInverse + 1
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ,
      ‖∑ k ∈ Finset.range n, sgnTruncStep c ε μ ν Xseq V₀ γ β R_A vStar k ω‖ ≤
        C * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) := by
  intro G R_A
  let A_mat := sgnProjSBarInv c ε ν Xseq V₀ γ β
  let A_star := sgnTruncAStar c ε ν Xseq V₀ γ β R_A
  let d_step := sgnTruncStep c ε μ ν Xseq V₀ γ β R_A vStar
  have hG_sqrt_psd : (CFC.sqrt G).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have heigG_nn : 0 ≤ eigMax (CFC.sqrt G) := eigMax_nonneg_of_posSemidef hJ hG_sqrt_psd
  have heigGinv_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  have hRA_pos : 0 < R_A := by dsimp only [R_A]; linarith
  have hAstar_psd : ∀ n ω, (A_star n ω).PosSemidef := fun n ω ↦ by
    dsimp only [A_star, sgnTruncAStar]
    split_ifs with hn _
    · exact Matrix.PosSemidef.zero
    · exact projSgnSBarInv_posSemidef c ε ν Xseq V₀ hγ.le β (Nat.pos_of_ne_zero hn) ω
    · exact Matrix.PosSemidef.zero
  have hAstar_eig : ∀ n ω, eigMax (A_star n ω) ≤ R_A := fun n ω ↦ by
    dsimp only [A_star, sgnTruncAStar]
    split_ifs with _ hle
    · rw [eigMax_zero_mat hJ]; exact hRA_pos.le
    · exact hle
    · rw [eigMax_zero_mat hJ]; exact hRA_pos.le
  have hAstar_meas : ∀ n, Measurable[ℱ n] (A_star n) := fun n ↦ by
    by_cases hn : n = 0
    · have h0 : A_star n = 0 := by ext ω i j; simp [A_star, sgnTruncAStar, hn]
      rw [h0]; exact measurable_const
    · have heq : A_star n = fun ω ↦
          if eigMax (A_mat n ω) ≤ R_A then A_mat n ω else 0 := by
        ext ω; simp [A_star, sgnTruncAStar, A_mat, hn]
      rw [heq]
      have hAm : Measurable[ℱ n] (A_mat n) :=
        measurable_proj_sgnSBar_inv c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas n
      have heig_m : Measurable[ℱ n] (fun ω ↦ eigMax (A_mat n ω)) :=
        continuous_eigMax.measurable.comp hAm
      exact Measurable.ite (heig_m measurableSet_Iic) hAm measurable_const
  let R_d : ℝ := 4 * eigMax (CFC.sqrt G) * R_A
  have hR_d_nn : 0 ≤ R_d := by positivity
  have hd_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d_step k) := fun k ↦ by
    by_cases hk : k = 0
    · have hd0 : d_step k = 0 := by ext ω j; simp [d_step, sgnTruncStep, hk]
      rw [hd0]; exact stronglyMeasurable_const
    · have heq : d_step k = fun ω ↦
          (CFC.sqrt G * A_star k ω).toEuclideanLin (sgnNoise c ε μ ν Xseq V₀ γ β k ω) := by
        ext ω; simp [d_step, sgnTruncStep, A_star, hk, G]
      rw [heq]
      have hMk : Measurable[ℱ (k + 1)] (fun ω ↦ CFC.sqrt G * A_star k ω) :=
        measurable_const_mul_mat (CFC.sqrt G) ((hAstar_meas k).mono (ℱ.mono k.le_succ) le_rfl)
      have hξ := (sgnNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
        hX_meas hV0_meas k).measurable
      exact (measurable_mat_toEuclideanLin_pair hMk hξ).stronglyMeasurable
  have hd_bdd : ∀ k ω, ‖d_step k ω‖ ≤ R_d := fun k ω ↦ by
    dsimp only [d_step, sgnTruncStep]
    split_ifs with hk
    · rw [norm_zero]; exact hR_d_nn
    · calc ‖(CFC.sqrt G * A_star k ω).toEuclideanLin (sgnNoise c ε μ ν Xseq V₀ γ β k ω)‖
          ≤ eigMax (CFC.sqrt G) * eigMax (A_star k ω) *
              ‖sgnNoise c ε μ ν Xseq V₀ γ β k ω‖ :=
            matrix_mul_posSemidef_toEuclideanLin_le hJ hG_sqrt_psd (hAstar_psd k ω) _
        _ ≤ eigMax (CFC.sqrt G) * R_A * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hAstar_eig k ω) heigG_nn)
              (norm_sgnNoise_le c hε μ hν hν_sum hc_int Xseq V₀ γ β k ω)
              (norm_nonneg _) (mul_nonneg heigG_nn hRA_pos.le)
        _ = R_d := by dsimp only [R_d]; ring
  have hd_mean : ∀ k, μProb[d_step k | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
    by_cases hk : k = 0
    · have hd0 : d_step k = 0 := by ext ω j; simp [d_step, sgnTruncStep, hk]
      rw [hd0, condExp_zero]
    have hd_int : Integrable (d_step k) μProb :=
      Integrable.of_bound ((hd_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable R_d
        (ae_of_all _ (hd_bdd k))
    have hMk_f : Measurable[ℱ k] (fun ω ↦ CFC.sqrt G * A_star k ω) :=
      measurable_const_mul_mat (CFC.sqrt G) (hAstar_meas k)
    have hcoord : ∀ j : Fin J,
        μProb[fun ω' ↦ (d_step k ω').ofLp j | ℱ k] =ᵐ[μProb] 0 := fun j ↦ by
      have hterm_eq : (fun ω' ↦ (d_step k ω').ofLp j) =
          ∑ l : Fin J, fun ω' ↦ (CFC.sqrt G * A_star k ω') j l *
            (sgnNoise c ε μ ν Xseq V₀ γ β k ω').ofLp l := by
        ext ω'
        simp [d_step, sgnTruncStep, A_star, G, hk, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]
      have hM_sm : ∀ l : Fin J,
          StronglyMeasurable[ℱ k] (fun ω ↦ (CFC.sqrt G * A_star k ω) j l) := fun l ↦
        ((Matrix.measurable_apply (i := j) (j := l)).comp hMk_f).stronglyMeasurable
      have hM_bdd : ∀ l : Fin J, ∀ ω, |(CFC.sqrt G * A_star k ω) j l| ≤
          eigMax (CFC.sqrt G) * R_A := fun l ω ↦ by
        have h1 : |(CFC.sqrt G * A_star k ω) j l| ≤
            ‖(CFC.sqrt G * A_star k ω).toEuclideanLin (EuclideanSpace.single l 1)‖ := by
          have hcomp : ((CFC.sqrt G * A_star k ω).toEuclideanLin
              (EuclideanSpace.single l 1)).ofLp j = (CFC.sqrt G * A_star k ω) j l := by
            rw [show (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin J)) =
              PiLp.single 2 l 1 from rfl]
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.mul_apply]
          rw [← hcomp]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
            ((CFC.sqrt G * A_star k ω).toEuclideanLin (EuclideanSpace.single l 1)) j
        calc |(CFC.sqrt G * A_star k ω) j l|
            ≤ ‖(CFC.sqrt G * A_star k ω).toEuclideanLin (EuclideanSpace.single l 1)‖ := h1
          _ ≤ eigMax (CFC.sqrt G) * eigMax (A_star k ω) *
                ‖(EuclideanSpace.single l 1 : EuclideanSpace ℝ (Fin J))‖ :=
              matrix_mul_posSemidef_toEuclideanLin_le hJ hG_sqrt_psd (hAstar_psd k ω) _
          _ ≤ eigMax (CFC.sqrt G) * R_A * 1 := by
              rw [show (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin J)) =
                PiLp.single 2 l 1 from rfl, PiLp.norm_single, norm_one, mul_one, mul_one]
              exact mul_le_mul_of_nonneg_left (hAstar_eig k ω) heigG_nn
          _ = eigMax (CFC.sqrt G) * R_A := mul_one _
      have hξ_int : ∀ l : Fin J, Integrable
          (fun ω ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l) μProb := fun l ↦ by
        have hsm := (sgnNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
          hX_meas hV0_meas k).mono (ℱ.le (k + 1))
        exact (EuclideanSpace.proj (𝕜 := ℝ) l).integrable_comp
          (Integrable.of_bound hsm.aestronglyMeasurable 4
            (ae_of_all _ (norm_sgnNoise_le c hε μ hν hν_sum hc_int Xseq V₀ γ β k)))
      have hterm_int : ∀ l : Fin J, Integrable (fun ω ↦ (CFC.sqrt G * A_star k ω) j l *
          (sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l) μProb := fun l ↦ by
        refine Integrable.of_bound (((hM_sm l).mono (ℱ.le k)).aestronglyMeasurable.mul
          (hξ_int l).aestronglyMeasurable) R_d (ae_of_all _ fun ω ↦ ?_)
        have hξl : |(sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l| ≤ 4 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (sgnNoise c ε μ ν Xseq V₀ γ β k ω) l).trans
            (norm_sgnNoise_le c hε μ hν hν_sum hc_int Xseq V₀ γ β k ω)
        rw [Real.norm_eq_abs, abs_mul]
        calc |(CFC.sqrt G * A_star k ω) j l| * |(sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l|
            ≤ (eigMax (CFC.sqrt G) * R_A) * 4 :=
              mul_le_mul (hM_bdd l ω) hξl (abs_nonneg _) (mul_nonneg heigG_nn hRA_pos.le)
          _ = R_d := by dsimp only [R_d]; ring
      have hsum_ce := condExp_finsetSum (μ := μProb) (s := Finset.univ)
        (fun l _ ↦ hterm_int l) (ℱ k)
      have hzero_l : ∀ l : Fin J, μProb[fun ω ↦ (CFC.sqrt G * A_star k ω) j l *
          (sgnNoise c ε μ ν Xseq V₀ γ β k ω).ofLp l | ℱ k] =ᵐ[μProb] 0 := fun l ↦ by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hM_sm l) (hterm_int l) (hξ_int l)
        have hce0 := condExp_sgnNoise_coord c hε μProb μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
          hX_meas hX_law hX_indep hV0_meas k l
        filter_upwards [hpull, hce0] with ω hp h0
        change μProb[(fun ω' ↦ (CFC.sqrt G * A_star k ω') j l) *
            fun ω' ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω').ofLp l | ℱ k] ω =
          ((fun ω' ↦ (CFC.sqrt G * A_star k ω') j l) *
            μProb[fun ω' ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω').ofLp l | ℱ k]) ω at hp
        change μProb[fun ω' ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω').ofLp l | ℱ k] ω = 0 at h0
        change μProb[(fun ω' ↦ (CFC.sqrt G * A_star k ω') j l) *
            fun ω' ↦ (sgnNoise c ε μ ν Xseq V₀ γ β k ω').ofLp l | ℱ k] ω = 0
        rw [hp, Pi.mul_apply, h0, mul_zero]
      rw [hterm_eq]
      filter_upwards [hsum_ce, ae_all_iff.mpr hzero_l] with ω hsum hzl
      rw [hsum]; simp [hzl]
    have hproj_all : ∀ᵐ ω ∂μProb, ∀ j : Fin J, (μProb[d_step k | ℱ k] ω).ofLp j = 0 := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_condExp_comm hd_int (m := ℱ k)
      filter_upwards [hcomm, hcoord j] with ω hc h0
      exact hc.trans h0
    filter_upwards [hproj_all] with ω hω
    exact PiLp.ext hω
  exact ae_norm_sum_range_euclidean_le_sqrt_mul_log hR_d_nn hd_meas hd_bdd hd_mean

end TruncatedNoise

/-! ### 3. Pathwise Chung Reduction and Iterate Rate Theorem (`\eqref{eq:asrateVn}`) -/

section IterateRate

private lemma chung_sqrt_log_rate_of_path {J : ℕ} (hJ : 0 < J)
    {G H : Matrix (Fin J) (Fin J) ℝ} (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0)
    (hGpos : 0 < orthLambdaMin G) (hH : H.PosSemidef)
    {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ_eq : Γ = gammaMatrix G H) (hΓ_psd : Γ.PosSemidef)
    (hΓ_gt : 1 / 2 < orthLambdaMin Γ) {ε : ℝ} (hε : 0 < ε)
    {Vseq : ℕ → EuclideanSpace ℝ (Fin J)} {vStar : EuclideanSpace ℝ (Fin J)}
    (hV_orth : ∀ n, Vseq n ∈ vJOrth J) (hvStar_orth : vStar ∈ vJOrth J)
    (hV_lim : Tendsto Vseq atTop (𝓝 vStar))
    {A_mat : ℕ → Matrix (Fin J) (Fin J) ℝ}
    (hA_lim : Tendsto A_mat atTop (𝓝 G.covariancePseudoInverse))
    {gradH : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)}
    (hTaylor : ∀ v, ‖gradH v - H.toEuclideanLin (v - vStar)‖ ≤
      (Real.sqrt 2 / (2 * ε ^ 2)) * ‖v - vStar‖ ^ 2)
    {d_step : ℕ → EuclideanSpace ℝ (Fin J)} {R_A R_d C_d : ℝ} (hRA : 0 < R_A) (hRd : 0 ≤ R_d)
    (hCd : 0 < C_d) (hd_orth : ∀ k, d_step k ∈ vJOrth J) (hd_bdd : ∀ k, ‖d_step k‖ ≤ R_d)
    (hd_sum_bdd : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, d_step k‖ ≤
      C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)))
    {N_A : ℕ} (hNA1 : 1 ≤ N_A)
    (hstep : ∀ n ≥ N_A, (CFC.sqrt G).toEuclideanLin (Vseq (n + 1) - vStar) =
      (CFC.sqrt G).toEuclideanLin (Vseq n - vStar) -
        (n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin (gradH (Vseq n)) -
        (n : ℝ)⁻¹ • d_step n)
    (hA_psd : ∀ n ≥ N_A, (A_mat n).PosSemidef)
    (hA_eig : ∀ n ≥ N_A, eigMax (A_mat n) ≤ R_A) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖Vseq n - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
  let Uhat : ℕ → EuclideanSpace ℝ (Fin J) :=
    fun n ↦ (CFC.sqrt G).toEuclideanLin (Vseq n - vStar)
  let S_d : ℕ → EuclideanSpace ℝ (Fin J) := fun n ↦ ∑ k ∈ Finset.range n, d_step k
  let Qprime : ℕ → EuclideanSpace ℝ (Fin J) :=
    fun n ↦ if n = 0 then 0 else (n : ℝ)⁻¹ • S_d n
  let W : ℕ → EuclideanSpace ℝ (Fin J) := fun n ↦ Uhat n + Qprime n
  have hW_orth : ∀ n, W n ∈ vJOrth J := fun n ↦ by
    have hU : Uhat n ∈ vJOrth J := cfc_sqrt_mulVec_vJOrth hJ hG hGv _
    have hQ : Qprime n ∈ vJOrth J := by
      dsimp only [Qprime]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ hd_orth k)
    exact Submodule.add_mem _ hU hQ
  have hV_from_U : ∀ n,
      (CFC.sqrt G.covariancePseudoInverse).toEuclideanLin (Uhat n) = Vseq n - vStar := fun n ↦ by
    dsimp only [Uhat]
    rw [← toEuclideanLin_mul_apply,
      cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG hGv hGpos]
    exact (projJ_mulVec_eq_self_iff hJ _).mpr (Submodule.sub_mem _ (hV_orth n) hvStar_orth)
  have hG_sqrt_psd : (CFC.sqrt G).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hGinv_sqrt_psd : (CFC.sqrt G.covariancePseudoInverse).PosSemidef :=
    Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  let C_G : ℝ := eigMax (CFC.sqrt G.covariancePseudoInverse)
  have hCG_nn : 0 ≤ C_G := eigMax_nonneg_of_posSemidef hJ hGinv_sqrt_psd
  have hV_le_U : ∀ n, ‖Vseq n - vStar‖ ≤ C_G * ‖Uhat n‖ := fun n ↦ by
    rw [← hV_from_U n]
    exact norm_mulVec_le_eigMax_mul hJ hGinv_sqrt_psd (Uhat n)
  have hU_le_WQ : ∀ n, ‖Uhat n‖ ≤ ‖W n‖ + ‖Qprime n‖ := fun n ↦ by
    have heq : Uhat n = W n - Qprime n := by simp [W]
    rw [heq]; exact norm_sub_le _ _
  have hGamma_lin : ∀ n,
      (CFC.sqrt G * G.covariancePseudoInverse).toEuclideanLin
        (H.toEuclideanLin (Vseq n - vStar)) = Γ.toEuclideanLin (Uhat n) := fun n ↦ by
    rw [← hV_from_U n, hΓ_eq,
      ← cfc_sqrt_mul_pinv_mul_mul_cfc_sqrt_pinv H hG hGv hGpos]
    simp only [toEuclideanLin_mul_apply]
  let ρ₁ : ℝ := (1 / 2 + orthLambdaMin Γ) / 2
  let ρ'' : ℝ := (1 / 2 + ρ₁) / 2
  have hρ₁_lt : ρ₁ < orthLambdaMin Γ := by dsimp only [ρ₁]; linarith
  have hρ''_gt : 1 / 2 < ρ'' := by dsimp only [ρ'', ρ₁]; linarith
  have hρ''_lt : ρ'' < ρ₁ := by dsimp only [ρ'', ρ₁]; linarith
  have hN_contr : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ‖W n - (n : ℝ)⁻¹ • Γ.toEuclideanLin (W n)‖ ≤ (1 - ρ₁ / (n : ℝ)) * ‖W n‖ := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt
      (max ((eigMax Γ) ^ 2 / (2 * (orthLambdaMin Γ - ρ₁))) ρ₁)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hn)
    have hdiff_pos : 0 < 2 * (orthLambdaMin Γ - ρ₁) := by linarith
    have hn_gt : (eigMax Γ) ^ 2 / (2 * (orthLambdaMin Γ - ρ₁)) < (n : ℝ) :=
      (le_max_left _ _).trans_lt (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)))
    have hn1 : (eigMax Γ) ^ 2 ≤ 2 * (orthLambdaMin Γ - ρ₁) * (n : ℝ) := by
      linarith [((div_lt_iff₀ hdiff_pos).mp hn_gt).le]
    have hn2 : ρ₁ ≤ (n : ℝ) :=
      ((le_max_right _ _).trans_lt
        (hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)))).le
    exact norm_sub_inv_smul_toEuclideanLin_le hJ hΓ_psd (by linarith) hρ₁_lt hn1 hn2 hn0
      (hW_orth n)
  obtain ⟨N_c, hW_contr⟩ := hN_contr
  let diffMat : ℕ → Matrix (Fin J) (Fin J) ℝ :=
    fun n ↦ CFC.sqrt G * (A_mat n - G.covariancePseudoInverse)
  have hdiff_zero : Tendsto
      (fun n ↦ Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (diffMat n i j) ^ 2)) atTop (𝓝 0) := by
    have hM_lim : ∀ i j : Fin J, Tendsto (fun n ↦ diffMat n i j) atTop (𝓝 0) := fun i j ↦ by
      have hsum0 : (∑ l : Fin J, (CFC.sqrt G) i l * (0 : ℝ)) = 0 := by simp
      have hEq : (fun n ↦ diffMat n i j) =
          fun n ↦ ∑ l : Fin J, (CFC.sqrt G) i l *
            (A_mat n l j - G.covariancePseudoInverse l j) := by
        ext n; simp [diffMat, Matrix.mul_apply]
      rw [hEq, ← hsum0]
      refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
      have hAlj : Tendsto (fun n ↦ A_mat n l j) atTop (𝓝 (G.covariancePseudoInverse l j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA_lim l) j
      have hsub : Tendsto (fun n ↦ A_mat n l j - G.covariancePseudoInverse l j) atTop (𝓝 0) := by
        simpa using hAlj.sub (tendsto_const_nhds (x := G.covariancePseudoInverse l j))
      exact (tendsto_const_nhds (x := (CFC.sqrt G) i l)).mul hsub
    have hsum : Tendsto (fun n ↦ ∑ i : Fin J, ∑ j : Fin J, (diffMat n i j) ^ 2)
        atTop (𝓝 0) := by
      have h0 : (∑ _i : Fin J, ∑ _j : Fin J, (0 : ℝ)) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      simpa using ((hM_lim i j).pow 2)
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hsum
    rwa [Real.sqrt_zero] at hsq
  let δ_A : ℕ → ℝ := fun n ↦
    Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (diffMat n i j) ^ 2) * eigMax H
  let δ_T : ℕ → ℝ := fun n ↦
    eigMax (CFC.sqrt G) * R_A * (Real.sqrt 2 / (2 * ε ^ 2)) * ‖Vseq n - vStar‖
  let δ_tot : ℕ → ℝ := fun n ↦ (δ_A n + δ_T n) * C_G
  have hδA_lim : Tendsto δ_A atTop (𝓝 0) := by
    simpa [δ_A] using hdiff_zero.mul_const (eigMax H)
  have hδT_lim : Tendsto δ_T atTop (𝓝 0) := by
    have hvn : Tendsto (fun n ↦ ‖Vseq n - vStar‖) atTop (𝓝 0) := by
      simpa using (hV_lim.sub (tendsto_const_nhds (x := vStar))).norm
    simpa [δ_T] using hvn.const_mul _
  have hδtot_lim : Tendsto δ_tot atTop (𝓝 0) := by
    simpa [δ_tot] using (hδA_lim.add hδT_lim).mul_const C_G
  obtain ⟨N_δ, hN_δ⟩ := eventually_atTop.mp
    ((hδtot_lim.eventually (gt_mem_nhds (sub_pos.mpr hρ''_lt))).mono fun _ h ↦ h.le)
  let N₀ : ℕ := max (max N_A N_c) N_δ
  have hQ_bound : ∀ n : ℕ, 1 ≤ n →
      ‖Qprime n‖ ≤ C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / (n : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [Qprime]
    rw [ite_eq_right (by omega : n ≠ 0), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn_pos.le), div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left (hd_sum_bdd n) (inv_nonneg.mpr hn_pos.le)
  have hlog3_pos : 0 < Real.sqrt (Real.log 3) :=
    Real.sqrt_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 3))
  have hlog3_le : ∀ n : ℕ, Real.sqrt (Real.log 3) ≤ Real.sqrt (Real.log ((n : ℝ) + 3)) := fun n ↦
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  let K_err : ℝ :=
    2 * C_d + 2 * R_d / Real.sqrt (Real.log 3) + 4 * eigMax Γ * C_d + 4 * (ρ₁ - ρ'') * C_d
  have hK_err_nn : 0 ≤ K_err := by
    have heigΓ : 0 ≤ eigMax Γ := eigMax_nonneg_of_posSemidef hJ hΓ_psd
    have hρ_diff : 0 ≤ ρ₁ - ρ'' := (sub_pos.mpr hρ''_lt).le
    positivity
  let u : ℕ → ℝ := fun n ↦ ‖W n‖ / Real.sqrt (Real.log ((n : ℝ) + 3))
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hu_rec : ∀ n ≥ N₀,
      u (n + 1) ≤ (1 - ρ'' / ((n : ℝ) + 1)) * u n +
        K_err / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := fun n hn ↦ by
    have hnA : N_A ≤ n := (le_max_left _ _).trans (le_max_left _ _) |>.trans hn
    have hnC : N_c ≤ n := (le_max_right _ _).trans (le_max_left _ _) |>.trans hn
    have hnδ : N_δ ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := hNA1.trans hnA
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog23 : Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ Real.sqrt (Real.log ((n : ℝ) + 3)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
    have heq_W : W (n + 1) =
        (W n - (n : ℝ)⁻¹ • Γ.toEuclideanLin (W n)) +
        (((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹) • (S_d n + d_step n) +
        (n : ℝ)⁻¹ • Γ.toEuclideanLin (Qprime n) -
        (n : ℝ)⁻¹ • (diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar)) -
        (n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin
          (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar)) := by
      have hgrad_split : gradH (Vseq n) = H.toEuclideanLin (Vseq n - vStar) +
          (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar)) := (add_sub_cancel _ _).symm
      have hA_split : (CFC.sqrt G * A_mat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar)) =
          Γ.toEuclideanLin (Uhat n) +
            (diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar)) := by
        have hm : CFC.sqrt G * A_mat n = CFC.sqrt G * G.covariancePseudoInverse + diffMat n := by
          dsimp only [diffMat]; rw [Matrix.mul_sub, add_sub_cancel]
        rw [hm, map_add, LinearMap.add_apply, hGamma_lin n]
      have hU_next : Uhat (n + 1) = Uhat n - (n : ℝ)⁻¹ • Γ.toEuclideanLin (Uhat n) -
          (n : ℝ)⁻¹ • (diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar)) -
          (n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin
            (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar)) -
          (n : ℝ)⁻¹ • d_step n := by
        dsimp only [Uhat]
        rw [hstep n hnA]
        conv_lhs => rw [hgrad_split, map_add, hA_split]
        dsimp only [Uhat]
        module
      have hQ_next : Qprime (n + 1) = Qprime n +
          (((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹) • (S_d n + d_step n) + (n : ℝ)⁻¹ • d_step n := by
        have hsd : S_d (n + 1) = S_d n + d_step n := Finset.sum_range_succ d_step n
        dsimp only [Qprime]
        rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by omega : n ≠ 0), hsd]
        push_cast; module
      have hG_W : Γ.toEuclideanLin (W n) =
          Γ.toEuclideanLin (Uhat n) + Γ.toEuclideanLin (Qprime n) := map_add _ _ _
      dsimp only [W]; rw [hU_next, hQ_next, hG_W]; module
    have hT2 : ‖(((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹) • (S_d n + d_step n)‖ ≤
        (2 * C_d + 2 * R_d / Real.sqrt (Real.log 3)) *
          Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
      have hcoef : |((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹| = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ := by
        have heq : ((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹ = -(((n : ℝ) * ((n : ℝ) + 1))⁻¹) := by
          field_simp [hn_pos.ne', hnp1_pos.ne']; ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      have hden_le : ((n : ℝ) * ((n : ℝ) + 1))⁻¹ ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
        have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        rw [le_div_iff₀ (sq_pos_of_pos hnp1_pos)]
        calc ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ((n : ℝ) + 1) ^ 2
            = ((n : ℝ) + 1) / (n : ℝ) := by field_simp [hn_pos.ne', hnp1_pos.ne']
          _ ≤ 2 := (div_le_iff₀ hn_pos).mpr h2n
      have h1_scale : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
        Real.one_le_sqrt.mpr (by linarith)
      have hR_scale : R_d ≤ (R_d / Real.sqrt (Real.log 3)) * Real.sqrt ((n : ℝ) + 1) *
          Real.sqrt (Real.log ((n : ℝ) + 3)) := by
        calc R_d = (R_d / Real.sqrt (Real.log 3)) * 1 * Real.sqrt (Real.log 3) := by
              field_simp [hlog3_pos.ne']
          _ ≤ (R_d / Real.sqrt (Real.log 3)) * Real.sqrt ((n : ℝ) + 1) *
                Real.sqrt (Real.log ((n : ℝ) + 3)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1_scale (by positivity))
                (hlog3_le n) hlog3_pos.le (by positivity)
      calc ‖(((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹) • (S_d n + d_step n)‖
          = ((n : ℝ) * ((n : ℝ) + 1))⁻¹ * ‖S_d n + d_step n‖ := by
            rw [norm_smul, Real.norm_eq_abs, hcoef]
        _ ≤ (2 / ((n : ℝ) + 1) ^ 2) *
              (C_d * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 3)) +
                (R_d / Real.sqrt (Real.log 3)) * Real.sqrt ((n : ℝ) + 1) *
                  Real.sqrt (Real.log ((n : ℝ) + 3))) := by
            refine mul_le_mul hden_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
              (norm_nonneg _) (by positivity)
            · calc ‖S_d n‖ ≤ C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) :=
                    hd_sum_bdd n
                _ = C_d * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
                    rw [Real.sqrt_mul hnp1_pos.le, mul_assoc]
                _ ≤ C_d * Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 3)) :=
                    mul_le_mul_of_nonneg_left hlog23 (by positivity)
            · exact (hd_bdd n).trans hR_scale
        _ = (2 * C_d + 2 * R_d / Real.sqrt (Real.log 3)) *
              (Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) *
              Real.sqrt (Real.log ((n : ℝ) + 3)) := by ring
        _ = (2 * C_d + 2 * R_d / Real.sqrt (Real.log 3)) *
              Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
            rw [sqrt_succ_div_succ_sq_eq]; ring
    have hQ_tail_gen : ∀ K : ℝ, 0 ≤ K →
        (n : ℝ)⁻¹ * (K * ‖Qprime n‖) ≤
          (4 * K * C_d) * Real.sqrt (Real.log ((n : ℝ) + 3)) /
            ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := fun K hK ↦ by
      calc (n : ℝ)⁻¹ * (K * ‖Qprime n‖)
          ≤ (n : ℝ)⁻¹ *
              (K * (C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ_bound n hn1) hK)
              (inv_nonneg.mpr hn_pos.le)
        _ = K * C_d * (n : ℝ)⁻¹ ^ 2 *
              (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 2))) := by
            rw [Real.sqrt_mul hnp1_pos.le]; ring
        _ ≤ K * C_d * (4 / ((n : ℝ) + 1) ^ 2) *
              (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 3))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_sq_le_four_div_succ_sq hn1)
              (mul_nonneg hK hCd.le)) (mul_le_mul_of_nonneg_left hlog23 (Real.sqrt_nonneg _))
              (by positivity) (by positivity)
        _ = (4 * K * C_d) * (Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2) *
              Real.sqrt (Real.log ((n : ℝ) + 3)) := by ring
        _ = (4 * K * C_d) * Real.sqrt (Real.log ((n : ℝ) + 3)) /
              ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
            rw [sqrt_succ_div_succ_sq_eq]; ring
    have hT3 : ‖(n : ℝ)⁻¹ • Γ.toEuclideanLin (Qprime n)‖ ≤
        (4 * eigMax Γ * C_d) *
          Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
      have heigΓ : 0 ≤ eigMax Γ := eigMax_nonneg_of_posSemidef hJ hΓ_psd
      calc ‖(n : ℝ)⁻¹ • Γ.toEuclideanLin (Qprime n)‖
          = (n : ℝ)⁻¹ * ‖Γ.toEuclideanLin (Qprime n)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        _ ≤ (n : ℝ)⁻¹ * (eigMax Γ * ‖Qprime n‖) :=
            mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ hΓ_psd _)
              (inv_nonneg.mpr hn_pos.le)
        _ ≤ _ := hQ_tail_gen (eigMax Γ) heigΓ
    have hT4 : ‖(n : ℝ)⁻¹ • (diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar))‖ ≤
        (n : ℝ)⁻¹ * (δ_A n * ‖Vseq n - vStar‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      calc ‖(diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar))‖
          ≤ Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (diffMat n i j) ^ 2) *
              ‖H.toEuclideanLin (Vseq n - vStar)‖ := l2_toEuclideanLin_le_sqrt_sum_sq _ _
        _ ≤ Real.sqrt (∑ i : Fin J, ∑ j : Fin J, (diffMat n i j) ^ 2) *
              (eigMax H * ‖Vseq n - vStar‖) :=
            mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ hH _) (Real.sqrt_nonneg _)
        _ = δ_A n * ‖Vseq n - vStar‖ := by dsimp only [δ_A]; ring
    have hT5 : ‖(n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin
          (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar))‖ ≤
        (n : ℝ)⁻¹ * (δ_T n * ‖Vseq n - vStar‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      have heigG_nn : 0 ≤ eigMax (CFC.sqrt G) := eigMax_nonneg_of_posSemidef hJ hG_sqrt_psd
      calc ‖(CFC.sqrt G * A_mat n).toEuclideanLin
              (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar))‖
          ≤ eigMax (CFC.sqrt G) * eigMax (A_mat n) *
              ‖gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar)‖ :=
            matrix_mul_posSemidef_toEuclideanLin_le hJ hG_sqrt_psd (hA_psd n hnA) _
        _ ≤ (eigMax (CFC.sqrt G) * R_A) *
              ((Real.sqrt 2 / (2 * ε ^ 2)) * ‖Vseq n - vStar‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hA_eig n hnA) heigG_nn) (hTaylor (Vseq n))
              (norm_nonneg _) (mul_nonneg heigG_nn hRA.le)
        _ = δ_T n * ‖Vseq n - vStar‖ := by dsimp only [δ_T]; ring
    have hT45 : (n : ℝ)⁻¹ * (δ_A n * ‖Vseq n - vStar‖) +
          (n : ℝ)⁻¹ * (δ_T n * ‖Vseq n - vStar‖) ≤
        ((ρ₁ - ρ'') / (n : ℝ)) * ‖W n‖ +
          (4 * (ρ₁ - ρ'') * C_d) *
            Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
      have hV_bd : (δ_A n + δ_T n) * ‖Vseq n - vStar‖ ≤
          (ρ₁ - ρ'') * (‖W n‖ + ‖Qprime n‖) := by
        have hH_nn : 0 ≤ eigMax H := eigMax_nonneg_of_posSemidef hJ hH
        have hG_nn : 0 ≤ eigMax (CFC.sqrt G) := eigMax_nonneg_of_posSemidef hJ hG_sqrt_psd
        have h1 : 0 ≤ δ_A n + δ_T n := by dsimp only [δ_A, δ_T]; positivity
        calc (δ_A n + δ_T n) * ‖Vseq n - vStar‖
            ≤ (δ_A n + δ_T n) * (C_G * ‖Uhat n‖) := mul_le_mul_of_nonneg_left (hV_le_U n) h1
          _ = δ_tot n * ‖Uhat n‖ := by dsimp only [δ_tot]; ring
          _ ≤ (ρ₁ - ρ'') * ‖Uhat n‖ := mul_le_mul_of_nonneg_right (hN_δ n hnδ) (norm_nonneg _)
          _ ≤ (ρ₁ - ρ'') * (‖W n‖ + ‖Qprime n‖) :=
              mul_le_mul_of_nonneg_left (hU_le_WQ n) (sub_pos.mpr hρ''_lt).le
      calc (n : ℝ)⁻¹ * (δ_A n * ‖Vseq n - vStar‖) + (n : ℝ)⁻¹ * (δ_T n * ‖Vseq n - vStar‖)
          = (n : ℝ)⁻¹ * ((δ_A n + δ_T n) * ‖Vseq n - vStar‖) := by ring
        _ ≤ (n : ℝ)⁻¹ * ((ρ₁ - ρ'') * (‖W n‖ + ‖Qprime n‖)) :=
            mul_le_mul_of_nonneg_left hV_bd (inv_nonneg.mpr hn_pos.le)
        _ = ((ρ₁ - ρ'') / (n : ℝ)) * ‖W n‖ + (n : ℝ)⁻¹ * ((ρ₁ - ρ'') * ‖Qprime n‖) := by ring
        _ ≤ ((ρ₁ - ρ'') / (n : ℝ)) * ‖W n‖ +
              (4 * (ρ₁ - ρ'') * C_d) * Real.sqrt (Real.log ((n : ℝ) + 3)) /
                ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) :=
            add_le_add le_rfl (hQ_tail_gen (ρ₁ - ρ'') (sub_pos.mpr hρ''_lt).le)
    have htri : ‖W (n + 1)‖ ≤
        (1 - ρ'' / ((n : ℝ) + 1)) * ‖W n‖ +
          K_err * Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
      have h1 : ‖W (n + 1)‖ ≤
          ‖W n - (n : ℝ)⁻¹ • Γ.toEuclideanLin (W n)‖ +
          ‖(((n : ℝ) + 1)⁻¹ - (n : ℝ)⁻¹) • (S_d n + d_step n)‖ +
          ‖(n : ℝ)⁻¹ • Γ.toEuclideanLin (Qprime n)‖ +
          ‖(n : ℝ)⁻¹ • (diffMat n).toEuclideanLin (H.toEuclideanLin (Vseq n - vStar))‖ +
          ‖(n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin
            (gradH (Vseq n) - H.toEuclideanLin (Vseq n - vStar))‖ := by
        rw [heq_W]
        exact (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
      have hcoeff_le : 1 - ρ'' / (n : ℝ) ≤ 1 - ρ'' / ((n : ℝ) + 1) := by
        have hdiv : ρ'' / ((n : ℝ) + 1) ≤ ρ'' / (n : ℝ) :=
          div_le_div_of_nonneg_left (by linarith : 0 ≤ ρ'') hn_pos (by linarith)
        linarith
      have hW_lin : (1 - ρ₁ / (n : ℝ)) * ‖W n‖ + ((ρ₁ - ρ'') / (n : ℝ)) * ‖W n‖ ≤
          (1 - ρ'' / ((n : ℝ) + 1)) * ‖W n‖ := by
        calc (1 - ρ₁ / (n : ℝ)) * ‖W n‖ + ((ρ₁ - ρ'') / (n : ℝ)) * ‖W n‖
            = (1 - ρ'' / (n : ℝ)) * ‖W n‖ := by ring
          _ ≤ (1 - ρ'' / ((n : ℝ) + 1)) * ‖W n‖ :=
              mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      have hW_c := hW_contr n hnC
      have hK_eq :
          ((2 * C_d + 2 * R_d / Real.sqrt (Real.log 3)) *
            Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ))) +
          ((4 * eigMax Γ * C_d) *
            Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ))) +
          ((4 * (ρ₁ - ρ'') * C_d) *
            Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ))) =
          K_err * Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
        dsimp only [K_err]; ring
      linarith
    have hlog3n : 0 < Real.sqrt (Real.log ((n : ℝ) + 3)) :=
      lt_of_lt_of_le hlog3_pos (hlog3_le n)
    have hlog_mono : Real.sqrt (Real.log ((n : ℝ) + 3)) ≤
        Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 3)) := by
      refine Real.sqrt_le_sqrt (Real.log_le_log (by positivity) ?_)
      push_cast; linarith
    calc u (n + 1)
        = ‖W (n + 1)‖ / Real.sqrt (Real.log (((n + 1 : ℕ) : ℝ) + 3)) := rfl
      _ ≤ ‖W (n + 1)‖ / Real.sqrt (Real.log ((n : ℝ) + 3)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hlog3n hlog_mono
      _ ≤ ((1 - ρ'' / ((n : ℝ) + 1)) * ‖W n‖ +
            K_err * Real.sqrt (Real.log ((n : ℝ) + 3)) / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ))) /
            Real.sqrt (Real.log ((n : ℝ) + 3)) :=
          div_le_div_of_nonneg_right htri hlog3n.le
      _ = (1 - ρ'' / ((n : ℝ) + 1)) * u n +
            K_err / ((n : ℝ) + 1) ^ (1 + (1 / 2 : ℝ)) := by
          dsimp only [u]; field_simp [hlog3n.ne']
  obtain ⟨M, _, hM⟩ := chung_rate_harmonic_bigO hu_nn zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) hρ''_gt hK_err_nn hu_rec
  let C_U : ℝ := M + 2 * C_d
  have hU_rate : ∀ n : ℕ, 1 ≤ n →
      ‖Uhat n‖ ≤ C_U * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hW_bd : ‖W n‖ ≤ M * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by
      have hm := hM n
      rw [← Real.sqrt_eq_rpow] at hm
      have hlog3n : 0 < Real.sqrt (Real.log ((n : ℝ) + 3)) :=
        lt_of_lt_of_le hlog3_pos (hlog3_le n)
      calc ‖W n‖ = (u n) * Real.sqrt (Real.log ((n : ℝ) + 3)) := by
            dsimp only [u]; field_simp [hlog3n.ne']
        _ ≤ (M / Real.sqrt ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 3)) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog3n.le
            exact (le_div_iff₀' (Real.sqrt_pos.mpr hnp1_pos)).mpr hm
        _ = M * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by
            rw [Real.sqrt_div (Real.log_nonneg (by linarith))]; ring
    have hQ_bd : ‖Qprime n‖ ≤ 2 * C_d * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by
      have hlog23 : Real.sqrt (Real.log ((n : ℝ) + 2)) ≤ Real.sqrt (Real.log ((n : ℝ) + 3)) :=
        Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))
      have hnp1_le_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have hsqrt_inv : Real.sqrt ((n : ℝ) + 1) / (n : ℝ) ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hnp1_pos), ← Real.sqrt_mul hnp1_pos.le,
          Real.sqrt_mul_self hnp1_pos.le]
        exact hnp1_le_2n
      calc ‖Qprime n‖ ≤ C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2)) / (n : ℝ) :=
            hQ_bound n hn1
        _ = C_d * (Real.sqrt ((n : ℝ) + 1) / (n : ℝ)) * Real.sqrt (Real.log ((n : ℝ) + 2)) := by
            rw [Real.sqrt_mul hnp1_pos.le]; ring
        _ ≤ C_d * (2 / Real.sqrt ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_inv hCd.le) hlog23
              (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * C_d * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by
            rw [Real.sqrt_div (Real.log_nonneg (by linarith))]; ring
    calc ‖Uhat n‖ ≤ ‖W n‖ + ‖Qprime n‖ := hU_le_WQ n
      _ ≤ M * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) +
            2 * C_d * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) :=
          add_le_add hW_bd hQ_bd
      _ = C_U * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by ring
  let C_fin : ℝ := max (3 * (C_G * C_U) ^ 2) 1
  refine ⟨C_fin, by positivity, fun n hn2 ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (by decide) hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpow3 : (n : ℝ) + 3 ≤ (n : ℝ) ^ 3 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [sq_nonneg (n : ℝ)]
  have hlog_le3 : Real.log ((n : ℝ) + 3) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log ((n : ℝ) + 3) ≤ Real.log ((n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hpow3
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_div : Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1) ≤ 3 * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)
        ≤ (3 * Real.log (n : ℝ)) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hlog_le3 (by positivity)
      _ ≤ (3 * Real.log (n : ℝ)) / (n : ℝ) := by
          refine div_le_div_of_nonneg_left ?_ hn_pos (by linarith)
          exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn1))
      _ = 3 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
  have hV_bd : ‖Vseq n - vStar‖ ≤
      (C_G * C_U) * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by
    calc ‖Vseq n - vStar‖ ≤ C_G * ‖Uhat n‖ := hV_le_U n
      _ ≤ C_G * (C_U * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hU_rate n hn1) hCG_nn
      _ = (C_G * C_U) * Real.sqrt (Real.log ((n : ℝ) + 3) / ((n : ℝ) + 1)) := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hV_bd 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))] at hsq
  calc ‖Vseq n - vStar‖ ^ 2
      ≤ (C_G * C_U) ^ 2 * (3 * (Real.log (n : ℝ) / (n : ℝ))) :=
        hsq.trans (mul_le_mul_of_nonneg_left hlog_div (sq_nonneg _))
    _ = 3 * (C_G * C_U) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    _ ≤ C_fin * (Real.log (n : ℝ) / (n : ℝ)) := by
        refine mul_le_mul_of_nonneg_right (le_max_left _ _) ?_
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) hn_pos.le

private lemma sgn_cfc_sqrt_step {X Ω : Type*} [MeasurableSpace X]
    {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (_hε : 0 < ε)
    (μ : Measure X) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ : ℝ} (hγ : 0 < γ) (β : ℝ) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (R_A : ℝ) (ω : Ω) {n : ℕ} (hn1 : 1 ≤ n)
    (hle : eigMax (sgnProjSBarInv c ε ν Xseq V₀ γ β n ω) ≤ R_A) :
    (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
        (sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar) =
      (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
          (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) -
        (n : ℝ)⁻¹ • (CFC.sqrt (gradCov c ε μ ν vStar) *
            sgnProjSBarInv c ε ν Xseq V₀ γ β n ω).toEuclideanLin
          (gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β n ω)) -
        (n : ℝ)⁻¹ • sgnTruncStep c ε μ ν Xseq V₀ γ β R_A vStar n ω := by
  have hn0 : n ≠ 0 := by omega
  have hsucc := sgnV_succ_eq_sub_projJ hJ c ε hν hν_sum Xseq V₀ 0 γ β hV0_orth n ω
  have hSinv := sgnS_inv_eq_inv_smul_sgnSBar_inv c ε ν Xseq V₀ 0 hγ.le β hn1 ω
  have hV_rec : sgnV c ε ν Xseq V₀ 0 γ β (n + 1) ω - vStar =
      (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar) -
        (n : ℝ)⁻¹ • (sgnProjSBarInv c ε ν Xseq V₀ γ β n ω).toEuclideanLin
          (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω)) := by
    rw [hsucc, Real.rpow_zero, one_smul, hSinv]
    dsimp only [sgnProjSBarInv]
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, LinearMap.smul_apply]
    abel
  have hgrad_decomp : gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ 0 γ β n ω) =
      gradHEps c ε μ ν (sgnV c ε ν Xseq V₀ 0 γ β n ω) + sgnNoise c ε μ ν Xseq V₀ γ β n ω := by
    dsimp only [sgnNoise]; abel
  have hAstar_eq : sgnTruncAStar c ε ν Xseq V₀ γ β R_A n ω =
      sgnProjSBarInv c ε ν Xseq V₀ γ β n ω := by
    dsimp only [sgnTruncAStar]; rw [ite_eq_right hn0, ite_eq_left hle]
  have hd_eq : sgnTruncStep c ε μ ν Xseq V₀ γ β R_A vStar n ω =
      (CFC.sqrt (gradCov c ε μ ν vStar) *
          sgnProjSBarInv c ε ν Xseq V₀ γ β n ω).toEuclideanLin
        (sgnNoise c ε μ ν Xseq V₀ γ β n ω) := by
    dsimp only [sgnTruncStep]; rw [ite_eq_right hn0, hAstar_eq]
  rw [hV_rec, map_sub, map_smul, ← toEuclideanLin_mul_apply, hgrad_decomp, map_add, smul_add,
    ← hd_eq]
  abel

private lemma norm_sq_sgnV_sub_le_log_div_of_path_aux {X Ω : Type*} [MeasurableSpace X]
    {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ : ℝ} (hγ : 0 < γ) (β : ℝ) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (G H Γ : Matrix (Fin J) (Fin J) ℝ)
    (hG_eq : G = gradCov c ε μ ν vStar) (hH_eq : H = hessHEps c ε μ ν vStar)
    (hΓ_eq : Γ = gammaMatrix G H)
    (hGpos : 0 < orthLambdaMin G) (hΓ_gt : 1 / 2 < orthLambdaMin Γ)
    (R_A R_d C_d : ℝ) (hRA_eq : R_A = 2 * eigMax G.covariancePseudoInverse + 1)
    (hRd_eq : R_d = 4 * eigMax (CFC.sqrt G) * R_A) (hCd : 0 < C_d) (ω : Ω)
    (Vseq : ℕ → EuclideanSpace ℝ (Fin J)) (hVseq_eq : ∀ n, Vseq n = sgnV c ε ν Xseq V₀ 0 γ β n ω)
    (A_mat : ℕ → Matrix (Fin J) (Fin J) ℝ)
    (hAmat_eq : ∀ n, A_mat n = sgnProjSBarInv c ε ν Xseq V₀ γ β n ω)
    (d_step : ℕ → EuclideanSpace ℝ (Fin J))
    (hdstep_eq : ∀ k, d_step k = sgnTruncStep c ε μ ν Xseq V₀ γ β R_A vStar k ω)
    (hV_lim : Tendsto Vseq atTop (𝓝 vStar))
    (hA_lim : Tendsto A_mat atTop (𝓝 G.covariancePseudoInverse))
    (hd_sum : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, d_step k‖ ≤
      C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖Vseq n - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hG_psd : G.PosSemidef := hG_eq ▸ gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := hG_eq ▸ gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hH_psd : H.PosSemidef := hH_eq ▸ hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar
  have hΓ_psd : Γ.PosSemidef := by
    rw [hΓ_eq]; exact gammaMatrix_posSemidef G hH_psd
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have heigGinv_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  have hRA_pos : 0 < R_A := by rw [hRA_eq]; linarith
  have hG_sqrt_psd : (CFC.sqrt G).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have heigG_nn : 0 ≤ eigMax (CFC.sqrt G) := eigMax_nonneg_of_posSemidef hJ hG_sqrt_psd
  have hRd_nn : 0 ≤ R_d := by rw [hRd_eq]; positivity
  have heig_lim : Tendsto (fun n ↦ eigMax (A_mat n)) atTop (𝓝 (eigMax G.covariancePseudoInverse)) :=
    continuous_eigMax.continuousAt.tendsto.comp hA_lim
  have hev_eig : ∀ᶠ n in atTop, eigMax (A_mat n) ≤ R_A :=
    (heig_lim.eventually (gt_mem_nhds (by rw [hRA_eq]; linarith))).mono fun _ h ↦ h.le
  obtain ⟨N_A, hNA⟩ := eventually_atTop.mp (hev_eig.and (eventually_ge_atTop 1))
  have hNA1 : 1 ≤ N_A := (hNA N_A le_rfl).2
  have hV_orth : ∀ n, Vseq n ∈ vJOrth J := fun n ↦ by
    rw [hVseq_eq n]; exact sgnV_mem_vJOrth hJ c ε ν Xseq V₀ 0 γ β hV0_orth n ω
  have hTaylor : ∀ v, ‖gradHEps c ε μ ν v - H.toEuclideanLin (v - vStar)‖ ≤
      (Real.sqrt 2 / (2 * ε ^ 2)) * ‖v - vStar‖ ^ 2 := by
    rw [hH_eq]; exact norm_gradHEps_sub_hessHEps_le_of_eq_zero c hε μ hν hν_sum hc_aem hgrad0
  have hd_orth : ∀ k, d_step k ∈ vJOrth J := fun k ↦ by
    rw [hdstep_eq k]; dsimp only [sgnTruncStep]
    split_ifs
    · exact Submodule.zero_mem _
    · rw [toEuclideanLin_mul_apply, ← hG_eq]; exact cfc_sqrt_mulVec_vJOrth hJ hG_psd hGv _
  have hd_bdd : ∀ k, ‖d_step k‖ ≤ R_d := fun k ↦ by
    rw [hdstep_eq k]; dsimp only [sgnTruncStep]
    split_ifs with hk
    · rw [norm_zero]; exact hRd_nn
    · have hAstar_psd : (sgnTruncAStar c ε ν Xseq V₀ γ β R_A k ω).PosSemidef := by
        dsimp only [sgnTruncAStar]
        split_ifs
        · exact projSgnSBarInv_posSemidef c ε ν Xseq V₀ hγ.le β (Nat.pos_of_ne_zero hk) ω
        · exact Matrix.PosSemidef.zero
      have hAstar_eig : eigMax (sgnTruncAStar c ε ν Xseq V₀ γ β R_A k ω) ≤ R_A := by
        dsimp only [sgnTruncAStar]
        split_ifs with hle
        · exact hle
        · rw [eigMax_zero_mat hJ]; exact hRA_pos.le
      rw [← hG_eq, hRd_eq]
      calc ‖(CFC.sqrt G * sgnTruncAStar c ε ν Xseq V₀ γ β R_A k ω).toEuclideanLin
              (sgnNoise c ε μ ν Xseq V₀ γ β k ω)‖
          ≤ eigMax (CFC.sqrt G) * eigMax (sgnTruncAStar c ε ν Xseq V₀ γ β R_A k ω) *
              ‖sgnNoise c ε μ ν Xseq V₀ γ β k ω‖ :=
            matrix_mul_posSemidef_toEuclideanLin_le hJ hG_sqrt_psd hAstar_psd _
        _ ≤ eigMax (CFC.sqrt G) * R_A * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAstar_eig heigG_nn)
              (norm_sgnNoise_le c hε μ hν hν_sum hc_int Xseq V₀ γ β k ω)
              (norm_nonneg _) (mul_nonneg heigG_nn hRA_pos.le)
        _ = 4 * eigMax (CFC.sqrt G) * R_A := by ring
  have hstep : ∀ n ≥ N_A, (CFC.sqrt G).toEuclideanLin (Vseq (n + 1) - vStar) =
      (CFC.sqrt G).toEuclideanLin (Vseq n - vStar) -
        (n : ℝ)⁻¹ • (CFC.sqrt G * A_mat n).toEuclideanLin (gradHEps c ε μ ν (Vseq n)) -
        (n : ℝ)⁻¹ • d_step n := fun n hn ↦ by
    have h1 := sgn_cfc_sqrt_step hJ c hε μ hν hν_sum Xseq V₀ hγ β hV0_orth
      (vStar := vStar) R_A ω (hNA n hn).2 (by rw [← hAmat_eq n]; exact (hNA n hn).1)
    rwa [← hG_eq, ← hVseq_eq (n + 1), ← hVseq_eq n, ← hAmat_eq n, ← hdstep_eq n] at h1
  have hA_psd : ∀ n ≥ N_A, (A_mat n).PosSemidef := fun n hn ↦ by
    rw [hAmat_eq n]; exact projSgnSBarInv_posSemidef c ε ν Xseq V₀ hγ.le β (hNA n hn).2 ω
  have hA_eig : ∀ n ≥ N_A, eigMax (A_mat n) ≤ R_A := fun n hn ↦ (hNA n hn).1
  exact chung_sqrt_log_rate_of_path
    (G := G) (H := H) (Γ := Γ) (Vseq := Vseq) (A_mat := A_mat)
    (gradH := gradHEps c ε μ ν) (d_step := d_step)
    (R_A := R_A) (R_d := R_d) (C_d := C_d) (N_A := N_A)
    hJ hG_psd hGv hGpos hH_psd hΓ_eq hΓ_psd hΓ_gt hε
    hV_orth hvStar_orth hV_lim hA_lim hTaylor hRA_pos hRd_nn hCd hd_orth hd_bdd hd_sum
    hNA1 hstep hA_psd hA_eig

private lemma norm_sq_sgnV_sub_le_log_div_of_path {X Ω : Type*} [MeasurableSpace X]
    {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {γ : ℝ} (hγ : 0 < γ) (β : ℝ) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    (ω : Ω)
    (hV_lim : Tendsto (fun n ↦ sgnV c ε ν Xseq V₀ 0 γ β n ω) atTop (𝓝 vStar))
    (hA_lim : Tendsto
      (fun n ↦ projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β n ω)⁻¹ * projJ J) atTop
      (𝓝 (gradCov c ε μ ν vStar).covariancePseudoInverse))
    {C_d : ℝ} (hCd : 0 < C_d)
    (hd_sum : ∀ n : ℕ,
      ‖∑ k ∈ Finset.range n, sgnTruncStep c ε μ ν Xseq V₀ γ β
        (2 * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse + 1) vStar k ω‖ ≤
        C_d * Real.sqrt (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) :=
  norm_sq_sgnV_sub_le_log_div_of_path_aux hJ c hε μ hν hν_sum Xseq V₀ hγ β hc_int hV0_orth
    hvStar_orth hvStar_min
    (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)
    (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))
    rfl rfl rfl hGpos hΓ_gt
    (2 * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse + 1)
    (4 * eigMax (CFC.sqrt (gradCov c ε μ ν vStar)) *
      (2 * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse + 1))
    C_d rfl rfl hCd ω
    (fun n ↦ sgnV c ε ν Xseq V₀ 0 γ β n ω) (fun _ ↦ rfl)
    (fun n ↦ sgnProjSBarInv c ε ν Xseq V₀ γ β n ω) (fun _ ↦ rfl)
    (fun k ↦ sgnTruncStep c ε μ ν Xseq V₀ γ β
      (2 * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse + 1) vStar k ω)
    (fun _ ↦ rfl)
    hV_lim hA_lim hd_sum

/-- **Iterate almost sure rate (`\eqref{eq:asrateVn}`) under `1/2 < orthLambdaMin Γ_*`**:
for `α = 0`, `0 < β < 1/2`, `0 < γ`, `0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`,
and `V₀ ∈ L¹(μProb)`, `‖V̂_n - v*‖² = O(log n / n)` a.s. -/
theorem ae_norm_sq_sgnV_sub_le_log_div_of_half_lt_gamma {X Ω : Type*} [MeasurableSpace X]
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
    ∀ᵐ ω ∂μProb, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ‖sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hV_ae := ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ le_rfl hβ0.le
    (by linarith : 0 + β < 1 / 2) hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int
    hV0_orth hvStar_orth hvStar_min
  have hA_ae := ae_tendsto_proj_sgnSBar_inv c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth hvStar_min hGpos
  have hd_ae := ae_norm_sum_truncStep_le hJ c hε μProb μ hν hν_sum hc_meas hc_int Xseq V₀ hγ β
    hX_meas hX_law hX_indep hV0_meas vStar
  filter_upwards [hV_ae, hA_ae, hd_ae] with ω hV_lim hA_lim ⟨C_d, hCd, hd_sum⟩
  exact norm_sq_sgnV_sub_le_log_div_of_path hJ c hε μ hν hν_sum Xseq V₀ hγ β hc_int hV0_orth
    hvStar_orth hvStar_min hGpos hΓ_gt ω hV_lim hA_lim hCd hd_sum

end IterateRate

end Papers.arxiv_2107_05291
