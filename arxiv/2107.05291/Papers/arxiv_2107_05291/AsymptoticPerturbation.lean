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

public import Papers.arxiv_2107_05291.AsymptoticLinearization

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Martingale Orthogonality and Preconditioner Perturbation Negligibility

Negligibility in probability of the random-preconditioner martingale perturbation
`√n (Q_n^{full} - Q_n^{clean}) →_P 0` in Section 6.3 (`subsec:an-conv-proof`) of `arXiv:2107.05291`:

1. **Coordinate-wise `L²` martingale orthogonality (`integral_norm_sum_Icc_sq_eq_sum`)**:
   Pythagorean identity `E[‖∑_{k=1}^n M_k‖²] = ∑_{k=1}^n E[‖M_k‖²]` for `EuclideanSpace ℝ (Fin J)`
   martingale differences.
2. **Preconditioner perturbation negligibility
   (`tendsto_measureReal_sqrt_mul_Qfull_sub_Qclean_zero`)**: truncation of `A_k - G_*^{-1/2}`
   in Frobenius norm, weighted Cesàro `L²` decay (`tendsto_sum_Icc_weight_mul_zero`), and Markov/DCT
   convergence in probability `√n (Q_n^{full} - Q_n^{clean}) →_P 0`.

## Source correspondence

* Section 6.3 (`subsec:an-conv-proof`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Matrix Measurability and `L²` Martingale Orthogonality -/

section MartingalePerturbation

private lemma measurable_const_mul_mat_pert {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    (C : Matrix (Fin J) (Fin J) ℝ) {A : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) :
    Measurable[m] (fun ω ↦ C * A ω) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.mul (hA.eval_matrix (i := l) (j := j))

private lemma measurable_mat_toEuclideanLin_pair_pert {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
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

/-- Pointwise product of two `L²` real functions is integrable. -/
lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μProb : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μProb) (hg : MemLp g 2 μProb) :
    Integrable (fun ω ↦ f ω * g ω) μProb := by
  have hsq : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) μProb := hf.integrable_sq.add hg.integrable_sq
  refine hsq.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [sq_nonneg (f ω + g ω)]
  · nlinarith [sq_nonneg (f ω - g ω)]

/-- Coordinate projection preserves conditional expectation zero in `EuclideanSpace ℝ (Fin J)`. -/
lemma condExp_proj_zero {Ω : Type*} [m0 : MeasurableSpace Ω] {J : ℕ}
    (μProb : Measure Ω) {m : MeasurableSpace Ω}
    (X : Ω → EuclideanSpace ℝ (Fin J)) (hX_int : Integrable X μProb)
    (hX_zero : μProb[X | m] =ᵐ[μProb] 0) (j : Fin J) :
    μProb[fun ω ↦ (X ω).ofLp j | m] =ᵐ[μProb] 0 := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) j
  have hp := (p.comp_condExp_comm hX_int (m := m)).symm
  filter_upwards [hp, hX_zero] with ω hω hz
  change μProb[⇑p ∘ X | m] ω = 0
  rw [hω]
  dsimp only [Function.comp_def]
  rw [hz]
  exact map_zero p

/-- **Pythagorean `L²` martingale orthogonality in `EuclideanSpace ℝ (Fin J)`**: for increments
`M k` adapted to `ℱ (k + 1)` with `μProb[M k | ℱ k] = 0` a.s.,
`E[‖∑_{k=1}^n M k‖²] = ∑_{k=1}^n E[‖M k‖²]`. -/
lemma integral_norm_sum_Icc_sq_eq_sum {Ω : Type*} [m0 : MeasurableSpace Ω] {J : ℕ}
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] {ℱ : Filtration ℕ m0}
    (M : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (hM_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M k))
    (hM_L2 : ∀ k, MemLp (M k) 2 μProb)
    (hM_zero : ∀ k, μProb[M k | ℱ k] =ᵐ[μProb] 0) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.Icc 1 n, M k ω‖ ^ 2 ∂μProb =
      ∑ k ∈ Finset.Icc 1 n, ∫ ω, ‖M k ω‖ ^ 2 ∂μProb := by
  induction n with
  | zero => simp
  | succ m ih =>
    let S : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ ∑ k ∈ Finset.Icc 1 m, M k ω
    have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.Icc 1 (m + 1), M k ω) =
        fun ω ↦ S ω + M (m + 1) ω := by
      ext ω i
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m)]
    have hS_sm : StronglyMeasurable[ℱ (m + 1)] S :=
      Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 m) fun k hk ↦
        (hM_meas k).mono (ℱ.mono (Nat.succ_le_succ (Finset.mem_Icc.mp hk).2))
    have hS_L2 : MemLp S 2 μProb := by
      have hS_fn : S = ∑ k ∈ Finset.Icc 1 m, M k := funext fun ω ↦ (Finset.sum_apply ω _ M).symm
      rw [hS_fn]
      exact Finset.sum_induction (p := fun f ↦ MemLp f 2 μProb) (f := M)
        (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun k _ ↦ hM_L2 k
    have hS_sq_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μProb :=
      (memLp_two_iff_integrable_sq_norm
        ((hS_sm.mono (ℱ.le (m + 1))).aestronglyMeasurable)).mp hS_L2
    have hM_sq_int : Integrable (fun ω ↦ ‖M (m + 1) ω‖ ^ 2) μProb :=
      (memLp_two_iff_integrable_sq_norm
        (((hM_meas (m + 1)).mono (ℱ.le (m + 2))).aestronglyMeasurable)).mp (hM_L2 (m + 1))
    have hcoord_zero : ∀ j : Fin J,
        ∫ ω, (S ω).ofLp j * (M (m + 1) ω).ofLp j ∂μProb = 0 := fun j ↦ by
      let p := EuclideanSpace.proj (𝕜 := ℝ) j
      have hpS : MemLp (fun ω ↦ (S ω).ofLp j) 2 μProb := p.comp_memLp' hS_L2
      have hpM : MemLp (fun ω ↦ (M (m + 1) ω).ofLp j) 2 μProb :=
        p.comp_memLp' (hM_L2 (m + 1))
      have hprod_int : Integrable (fun ω ↦ (S ω).ofLp j * (M (m + 1) ω).ofLp j) μProb :=
        integrable_mul_of_memLp_two hpS hpM
      have hSj_sm : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ (S ω).ofLp j) :=
        p.continuous.comp_stronglyMeasurable hS_sm
      have hM_int : Integrable (M (m + 1)) μProb := (hM_L2 (m + 1)).integrable one_le_two
      have hMj_int : Integrable (fun ω ↦ (M (m + 1) ω).ofLp j) μProb := p.integrable_comp hM_int
      have hpull := condExp_mul_of_stronglyMeasurable_left hSj_sm hprod_int hMj_int
      have hcz := condExp_proj_zero μProb (m := ℱ (m + 1)) (M (m + 1)) hM_int (hM_zero (m + 1)) j
      rw [← integral_condExp (ℱ.le (m + 1))]
      have h0 : μProb[fun ω ↦ (S ω).ofLp j * (M (m + 1) ω).ofLp j | ℱ (m + 1)] =ᵐ[μProb] 0 := by
        filter_upwards [hpull, hcz] with ω h1 h2
        have hpeq : ((fun ω' ↦ (S ω').ofLp j) * (fun ω' ↦ (M (m + 1) ω').ofLp j)) =
            fun ω' ↦ (S ω').ofLp j * (M (m + 1) ω').ofLp j := rfl
        rw [hpeq] at h1
        dsimp only [Pi.mul_apply, Pi.zero_apply] at h1 h2
        change μProb[fun ω' ↦ (S ω').ofLp j * (M (m + 1) ω').ofLp j | ℱ (m + 1)] ω = 0
        rw [h1, h2, mul_zero]
      rw [integral_congr_ae h0]
      simp only [Pi.zero_apply, integral_zero]
    have hinner_int : Integrable (fun ω ↦ ⟪S ω, M (m + 1) ω⟫_ℝ) μProb := by
      have heq : (fun ω ↦ ⟪S ω, M (m + 1) ω⟫_ℝ) =
          fun ω ↦ ∑ j : Fin J, (S ω).ofLp j * (M (m + 1) ω).ofLp j := by
        ext ω
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq]
      refine integrable_finsetSum Finset.univ fun j _ ↦ integrable_mul_of_memLp_two
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hS_L2)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hM_L2 (m + 1)))
    have hinner_zero : ∫ ω, ⟪S ω, M (m + 1) ω⟫_ℝ ∂μProb = 0 := by
      have heq : (fun ω ↦ ⟪S ω, M (m + 1) ω⟫_ℝ) =
          fun ω ↦ ∑ j : Fin J, (S ω).ofLp j * (M (m + 1) ω).ofLp j := by
        ext ω
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq, integral_finsetSum]
      · simp [hcoord_zero]
      · intro j _
        exact integrable_mul_of_memLp_two
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hS_L2)
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hM_L2 (m + 1)))
    have hexpand : (fun ω ↦ ‖S ω + M (m + 1) ω‖ ^ 2) =
        fun ω ↦ (‖S ω‖ ^ 2 + 2 * ⟪S ω, M (m + 1) ω⟫_ℝ) + ‖M (m + 1) ω‖ ^ 2 := by
      ext ω
      rw [norm_add_sq_real]
    have hadd1 := integral_add (hS_sq_int.add (hinner_int.const_mul 2)) hM_sq_int
    have hadd2 := integral_add hS_sq_int (hinner_int.const_mul 2)
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ← ih]
    simp_rw [congrFun hsum_eq, congrFun hexpand]
    rw [hadd1, hadd2, integral_const_mul, hinner_zero, mul_zero, add_zero]

/-! ### 2. Preconditioner Perturbation Negligibility -/

/-- **Negligibility in probability of the preconditioner perturbation**:
`√n (Q_n^{full} - Q_n^{clean}) →_P 0` under `0 < β < 1/2`, `0 < γ`, `0 < orthLambdaMin G_*`,
`1/2 < orthLambdaMin Γ_*`, and `V₀ ∈ L¹(μProb)`. -/
theorem tendsto_measureReal_sqrt_mul_Qfull_sub_Qclean_zero {X Ω : Type*} [MeasurableSpace X]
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
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ ↦ μProb.real {ω | η ≤ ‖(Real.sqrt (n : ℝ)) •
        (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω -
          sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω)‖}) atTop (𝓝 0) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  set G := gradCov c ε μ ν vStar
  set H := hessHEps c ε μ ν vStar
  set Γ := gammaMatrix G H
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hGv : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hH_psd : H.PosSemidef := hessHEps_posSemidef hJ c hε.le μ hν hc_aem vStar
  have hΓ_herm : Γ.IsHermitian := gammaMatrix_isHermitian G hH_psd.isHermitian
  have hΓv : Γ.mulVec (vJ J).ofLp = 0 := gammaMatrix_mulVec_vJ H hG_psd.isHermitian hGv
  have hΓ_psd : Γ.PosSemidef := gammaMatrix_posSemidef G hH_psd
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  let ρ : ℝ := (1 / 2 + min 1 (orthLambdaMin Γ)) / 2
  have hρ_half : 1 / 2 < ρ := by
    have : 1 / 2 < min 1 (orthLambdaMin Γ) := lt_min (by norm_num) hΓ_gt
    dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by
    have : min 1 (orthLambdaMin Γ) ≤ 1 := min_le_left _ _
    dsimp only [ρ]; linarith
  have hρ_le : ρ ≤ orthLambdaMin Γ := by
    have : min 1 (orthLambdaMin Γ) ≤ orthLambdaMin Γ := min_le_right _ _
    dsimp only [ρ]; linarith
  obtain ⟨κ, hκ0, hκ⟩ := norm_pMat_toEuclideanLin_le hΓ_herm hΓv hΓ_psd hΓpos hρ0 hρ_le
  let D : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ := fun k ω ↦
    sgnAsympAmat c ε μ ν Xseq V₀ γ β vStar k ω - CFC.sqrt G.covariancePseudoInverse
  let frobSq : Matrix (Fin J) (Fin J) ℝ → ℝ := fun M ↦ ∑ i : Fin J, ∑ j : Fin J, (M i j) ^ 2
  let D_tr : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ := fun k ω ↦
    if frobSq (D k ω) ≤ 1 then D k ω else 0
  have hD_meas : ∀ k, Measurable[ℱ k] (D k) := fun k ↦
    (sgnAsympAmat_measurable c ε μ ν Xseq V₀ γ β vStar hc_meas hX_meas hV0_meas k).sub_const _
  have hfrob_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ frobSq (D k ω)) := fun k ↦
    Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp (hD_meas k)).pow_const 2
  have hDtr_meas : ∀ k, Measurable[ℱ k] (D_tr k) := fun k ↦
    Measurable.ite (measurableSet_le (hfrob_meas k) measurable_const) (hD_meas k) measurable_const
  have hfrob_tr_le : ∀ k ω, frobSq (D_tr k ω) ≤ 1 := fun k ω ↦ by
    dsimp only [D_tr]
    split_ifs with h
    · exact h
    · simp [frobSq]
  have hfrob_tr_nn : ∀ k ω, 0 ≤ frobSq (D_tr k ω) := fun k ω ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hD_eq_mul : ∀ k ω, D k ω = CFC.sqrt G *
      (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J - G.covariancePseudoInverse) :=
    fun k ω ↦ by
      dsimp only [D]
      rw [sgnAsympAmat_def, Matrix.mul_sub, cfc_sqrt_mul_covariancePseudoInverse hG_psd hGv hGpos]
  have hPinv_ae := ae_tendsto_proj_sgnSBar_inv c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_int hV0_orth hvStar_orth hvStar_min hGpos
  have hD_ae : ∀ᵐ ω ∂μProb, Tendsto (fun k ↦ frobSq (D k ω)) atTop (𝓝 0) := by
    filter_upwards [hPinv_ae] with ω hlim
    have hDlim : Tendsto (fun k ↦ D k ω) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J -
          G.covariancePseudoInverse) atTop (𝓝 0) := by
        simpa only [sub_self] using hlim.sub_const (gradCov c ε μ ν vStar).covariancePseudoInverse
      have hmul : Tendsto (fun k ↦ CFC.sqrt G *
          (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J - G.covariancePseudoInverse))
          atTop (𝓝 0) := by
        refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
        simp_rw [Matrix.mul_apply]
        have hsum : Tendsto (fun k ↦ ∑ l : Fin J, CFC.sqrt G i l *
            (projJ J * (sgnSBar c ε ν Xseq V₀ 0 γ β k ω)⁻¹ * projJ J -
              G.covariancePseudoInverse) l j) atTop (𝓝 (∑ _l : Fin J, (0 : ℝ))) := by
          refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
          simpa only [Matrix.zero_apply, mul_zero] using
            ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hsub l) j)).const_mul (CFC.sqrt G i l)
        simpa using hsum
      exact hmul.congr fun k ↦ (hD_eq_mul k ω).symm
    have h0 : frobSq (0 : Matrix (Fin J) (Fin J) ℝ) = 0 := by simp [frobSq]
    rw [← h0]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    simpa only [Matrix.zero_apply] using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hDlim i) j)).pow 2
  let Q_diff : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n ω ↦
    sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω - sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω
  let Q_tr : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun n ω ↦
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
      ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
  have hQdiff_eq : ∀ n ω, Q_diff n ω =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
        ((D k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := fun n ω ↦ by
    dsimp only [Q_diff]
    rw [sgnAsympQfull_def, sgnAsympQclean_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G, H, Γ]
    rw [← smul_sub, ← map_sub]
    congr 1
    ext i
    simp [D, G, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hQtr_sm : ∀ n, StronglyMeasurable (Q_tr n) := fun n ↦ by
    refine Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 n) fun k _ ↦ ?_
    have hm := measurable_const_mul_mat_pert ((k : ℝ)⁻¹ • pMat Γ k n)
      ((hDtr_meas k).mono (ℱ.le k) le_rfl)
    have hN := ((sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
      hX_meas hV0_meas k).mono (ℱ.le (k + 1))).measurable
    have heq : (fun ω ↦ ((k : ℝ)⁻¹ • pMat Γ k n * D_tr k ω).toEuclideanLin
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) =
        fun ω ↦ (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
          ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := by
      ext ω i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    exact heq ▸ (measurable_mat_toEuclideanLin_pair_pert hm hN).stronglyMeasurable
  have hQdiff_sm : ∀ n, StronglyMeasurable (Q_diff n) := fun n ↦
    ((sgnAsympQfull_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β vStar hX_meas
      hV0_meas n).mono (ℱ.le (n + 1))).sub
      ((sgnAsympQclean_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β vStar hX_meas
        hV0_meas n).mono (ℱ.le (n + 1)))
  have hpre_ae : ∀ᵐ ω ∂μProb,
      Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)) atTop (𝓝 0) := by
    filter_upwards [hD_ae] with ω hDfrob
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hDfrob.eventually (gt_mem_nhds one_pos))
    have hDtr_eq : ∀ k ≥ K, D_tr k ω = D k ω := fun k hk ↦ by
      simp only [D_tr, (hK k hk).le, ↓reduceIte]
    let C_pre : ℝ := ∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * κ * ((k : ℝ) + 1) ^ ρ *
      ‖(D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖
    have hpre_bd : ∀ n : ℕ, ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)‖ ≤
        C_pre * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := fun n ↦ by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hCpre_nn : 0 ≤ C_pre := Finset.sum_nonneg fun _ _ ↦ by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsub_eq : Q_diff n ω - Q_tr n ω =
          ∑ k ∈ Finset.Icc 1 (min n K), (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
            ((D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) := by
        rw [hQdiff_eq]
        dsimp only [Q_tr]
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : ℕ, (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
              ((D k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) -
            (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
              ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) =
            (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
              ((D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) :=
          fun k ↦ by
            rw [← smul_sub, ← map_sub]
            congr 1
            ext i
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        simp_rw [hterm]
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n K)) fun k hk hnk ↦ ?_
        have hk_gt : K < k := by
          simp only [Finset.mem_Icc, not_and, not_le] at hk hnk
          omega
        rw [hDtr_eq k hk_gt.le, sub_self, map_zero, LinearMap.zero_apply, map_zero, smul_zero]
      have hdiff_bd : ‖Q_diff n ω - Q_tr n ω‖ ≤ C_pre * ((n : ℝ) + 1) ^ (-ρ) := by
        rw [hsub_eq]
        calc ‖∑ k ∈ Finset.Icc 1 (min n K), (k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
                ((D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))‖
            ≤ ∑ k ∈ Finset.Icc 1 (min n K), ‖(k : ℝ)⁻¹ • (pMat Γ k n).toEuclideanLin
                ((D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 (min n K),
                ((k : ℝ)⁻¹ * κ * ((k : ℝ) + 1) ^ ρ *
                  ‖(D k ω - D_tr k ω).toEuclideanLin
                    (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖) * ((n : ℝ) + 1) ^ (-ρ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2.trans (min_le_left n K)
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hk_pos.le)]
              have hp := hκ k n hkn
                ((D k ω - D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
              rw [Real.div_rpow (by positivity) hnp1_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hnp1_pos.le] at hp
              calc (k : ℝ)⁻¹ * ‖(pMat Γ k n).toEuclideanLin _‖
                  ≤ (k : ℝ)⁻¹ * (κ * (((k : ℝ) + 1) ^ ρ * ((n : ℝ) + 1) ^ (-ρ)) * ‖_‖) :=
                    mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hk_pos.le)
                _ = _ := by ring
          _ ≤ ∑ k ∈ Finset.Icc 1 K,
                ((k : ℝ)⁻¹ * κ * ((k : ℝ) + 1) ^ ρ *
                  ‖(D k ω - D_tr k ω).toEuclideanLin
                    (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖) * ((n : ℝ) + 1) ^ (-ρ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (min_le_right n K)) fun _ _ _ ↦ by positivity
          _ = C_pre * ((n : ℝ) + 1) ^ (-ρ) := by rw [← Finset.sum_mul]
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow hn_nn (by linarith) (by norm_num)
      calc Real.sqrt (n : ℝ) * ‖Q_diff n ω - Q_tr n ω‖
          ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * (C_pre * ((n : ℝ) + 1) ^ (-ρ)) :=
            mul_le_mul hsqrt_le hdiff_bd (norm_nonneg _) (by positivity)
        _ = C_pre * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (-ρ)) := by ring
        _ = C_pre * ((n : ℝ) + 1) ^ (1 / 2 - ρ) := by
            rw [← Real.rpow_add hnp1_pos, show (1 / 2 : ℝ) + (-ρ) = 1 / 2 - ρ by ring]
    have hneg : 0 < -(1 / 2 - ρ) := by linarith
    have hrhs : Tendsto (fun n : ℕ ↦ C_pre * ((n : ℝ) + 1) ^ (1 / 2 - ρ)) atTop (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop hneg).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa [Function.comp_def, neg_neg, mul_zero] using ht.const_mul C_pre
    exact squeeze_zero_norm hpre_bd hrhs
  let d_seq : ℕ → ℝ := fun k ↦ ∫ ω, frobSq (D_tr k ω) ∂μProb
  have hd_nn : ∀ k, 0 ≤ d_seq k := fun k ↦ integral_nonneg fun ω ↦ hfrob_tr_nn k ω
  have hd_lim : Tendsto d_seq atTop (𝓝 0) := by
    have hmeas_tr : ∀ k, AEStronglyMeasurable (fun ω ↦ frobSq (D_tr k ω)) μProb := fun k ↦
      (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        (((hDtr_meas k).mono (ℱ.le k) le_rfl).eval_matrix
          (i := i) (j := j)).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    have hae_lim : ∀ᵐ ω ∂μProb, Tendsto (fun k ↦ frobSq (D_tr k ω)) atTop (𝓝 0) := by
      filter_upwards [hD_ae] with ω hDfrob
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hDfrob.eventually (gt_mem_nhds one_pos))
      have hev : ∀ᶠ k in atTop, frobSq (D_tr k ω) = frobSq (D k ω) :=
        eventually_atTop.mpr ⟨K, fun k hk ↦ by simp only [D_tr, (hK k hk).le, ↓reduceIte]⟩
      exact hDfrob.congr' (hev.mono fun k hk ↦ hk.symm)
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas_tr
      (integrable_const 1) (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfrob_tr_nn k ω)]
        exact hfrob_tr_le k ω) hae_lim
    simpa only [integral_zero] using hdom
  have hQtr_L2_lim : Tendsto (fun n : ℕ ↦
      ∫ ω, ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ ^ 2 ∂μProb) atTop (𝓝 0) := by
    have hweight_lim := tendsto_sum_Icc_weight_mul_zero hρ_half hρ1 hd_nn hd_lim
    have hrhs : Tendsto (fun n : ℕ ↦ (16 * κ ^ 2) * ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d_seq k)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hweight_lim.const_mul (16 * κ ^ 2)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hrhs
    let M : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun k ω ↦
      if k ≤ n then
        (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) • (pMat Γ k n).toEuclideanLin
          ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
      else 0
    let Mat : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ := fun k ω ↦
      if k ≤ n then (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) • (pMat Γ k n * D_tr k ω) else 0
    have hM_eq_Mat : ∀ k ω, M k ω = (Mat k ω).toEuclideanLin
        (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω) := fun k ω ↦ by
      by_cases hkn : k ≤ n
      · simp only [M, Mat, hkn, ↓reduceIte]
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      · simp [M, Mat, hkn]
    have hMat_meas : ∀ k, Measurable[ℱ k] (Mat k) := fun k ↦ by
      dsimp only [Mat]
      split_ifs
      · exact (measurable_const_mul_mat_pert (pMat Γ k n) (hDtr_meas k)).const_smul
          (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹)
      · exact measurable_const
    have hM_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (M k) := fun k ↦ by
      have hsm := measurable_mat_toEuclideanLin_pair_pert
        ((hMat_meas k).mono (ℱ.mono k.le_succ) le_rfl)
        (sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
          hX_meas hV0_meas k).measurable
      have heq : (fun ω ↦ (Mat k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)) =
          M k := funext fun ω ↦ (hM_eq_Mat k ω).symm
      exact heq ▸ hsm.stronglyMeasurable
    have hM_bdd : ∀ k ω, ‖M k ω‖ ≤ if k ≤ n then
        (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) * (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * 4)
        else 0 := fun k ω ↦ by
      by_cases hkn : k ≤ n
      · simp only [M, hkn, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hp := hκ k n hkn
          ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
        have hD_lin : ‖(D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖ ≤ 4 := by
          have hl2 := l2_toEuclideanLin_le_sqrt_sum_sq (D_tr k ω)
            (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)
          have hsq : Real.sqrt (frobSq (D_tr k ω)) ≤ 1 := by
            simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hfrob_tr_le k ω)
          have hns := norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β k ω
          calc ‖(D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖
              ≤ Real.sqrt (frobSq (D_tr k ω)) *
                  ‖sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω‖ := hl2
            _ ≤ 1 * 4 := mul_le_mul hsq hns (norm_nonneg _) zero_le_one
            _ = 4 := one_mul 4
        exact hp.trans (mul_le_mul_of_nonneg_left hD_lin (by positivity))
      · simp [M, hkn]
    have hM_L2 : ∀ k, MemLp (M k) 2 μProb := fun k ↦ by
      have hsm_amb : StronglyMeasurable (M k) := (hM_meas k).mono (ℱ.le (k + 1))
      refine (memLp_two_iff_integrable_sq_norm hsm_amb.aestronglyMeasurable).mpr ?_
      let C_k : ℝ := if k ≤ n then
        (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) * (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * 4)
        else 0
      refine Integrable.of_bound
        (((continuous_pow 2).comp_stronglyMeasurable hsm_amb.norm).aestronglyMeasurable) (C_k ^ 2)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM_bdd k ω) 2
    have hM_zero : ∀ k, μProb[M k | ℱ k] =ᵐ[μProb] 0 := fun k ↦ by
      by_cases hkn : k ≤ n
      · have hM_int : Integrable (M k) μProb := (hM_L2 k).integrable one_le_two
        have hN_int : Integrable (sgnAsympNoise c ε μ ν Xseq V₀ γ β k) μProb := by
          have hsm := (sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
            hX_meas hV0_meas k).mono (ℱ.le (k + 1))
          exact Integrable.of_bound hsm.aestronglyMeasurable 4
            (ae_of_all _ (norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β k))
        have hN_cz := condExp_sgnAsympNoise_eq_zero c hε μProb μ hν hν_sum hc_meas hc_int Xseq V₀
          γ β hX_meas hX_law hX_indep hV0_meas k
        have hMat_bd : ∃ R_m : ℝ, ∀ i j ω, |Mat k ω i j| ≤ R_m := by
          have h1 : ∀ i j ω, |Mat k ω i j| ≤ (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) *
              (Real.sqrt (frobSq (pMat Γ k n)) * 1) := by
            intro i j ω
            simp only [Mat, hkn, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcs : |∑ l : Fin J, pMat Γ k n i l * D_tr k ω l j| ≤
                Real.sqrt (∑ l : Fin J, (pMat Γ k n i l) ^ 2) *
                  Real.sqrt (∑ l : Fin J, (D_tr k ω l j) ^ 2) := by
              calc |∑ l : Fin J, pMat Γ k n i l * D_tr k ω l j|
                  ≤ ∑ l : Fin J, |pMat Γ k n i l| * |D_tr k ω l j| := by
                    simpa only [abs_mul] using
                      Finset.abs_sum_le_sum_abs (fun l ↦ pMat Γ k n i l * D_tr k ω l j) Finset.univ
                _ ≤ Real.sqrt (∑ l : Fin J, |pMat Γ k n i l| ^ 2) *
                      Real.sqrt (∑ l : Fin J, |D_tr k ω l j| ^ 2) :=
                    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
                _ = _ := by simp only [sq_abs]
            have hp_le : ∑ l : Fin J, (pMat Γ k n i l) ^ 2 ≤ frobSq (pMat Γ k n) :=
              Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _)
                (Finset.mem_univ i)
            have hd_le : ∑ l : Fin J, (D_tr k ω l j) ^ 2 ≤ frobSq (D_tr k ω) := by
              calc ∑ l : Fin J, (D_tr k ω l j) ^ 2
                  ≤ ∑ l : Fin J, ∑ s : Fin J, (D_tr k ω l s) ^ 2 :=
                    Finset.sum_le_sum fun l _ ↦ Finset.single_le_sum
                      (fun s _ ↦ sq_nonneg _) (Finset.mem_univ j)
                _ = frobSq (D_tr k ω) := rfl
            have hD1 : Real.sqrt (frobSq (D_tr k ω)) ≤ 1 := by
              simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hfrob_tr_le k ω)
            exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hp_le)
              ((Real.sqrt_le_sqrt hd_le).trans hD1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          exact ⟨Real.sqrt (n : ℝ) * (k : ℝ)⁻¹ * Real.sqrt (frobSq (pMat Γ k n)) + 1,
            fun i j ω ↦ by simpa only [mul_one] using (h1 i j ω).trans (lt_add_one _).le⟩
        obtain ⟨R_m, hRm⟩ := hMat_bd
        have hcoord : ∀ i : Fin J, μProb[fun ω ↦ (M k ω).ofLp i | ℱ k] =ᵐ[μProb] 0 := fun i ↦ by
          have hM_coord : (fun ω ↦ (M k ω).ofLp i) =
              ∑ j : Fin J, fun ω ↦
                Mat k ω i j * (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j := by
            ext ω
            rw [hM_eq_Mat k ω, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            simp [Matrix.mulVec, dotProduct]
          have hterm_int : ∀ j : Fin J, Integrable
              (fun ω ↦ Mat k ω i j * (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j) μProb := by
            intro j
            have hm_ij : Measurable (fun ω ↦ Mat k ω i j) :=
              ((hMat_meas k).mono (ℱ.le k) le_rfl).eval_matrix (i := i) (j := j)
            have hm_sm : StronglyMeasurable (fun ω ↦ Mat k ω i j) := hm_ij.stronglyMeasurable
            let pj := EuclideanSpace.proj (𝕜 := ℝ) j
            have hN_j : AEStronglyMeasurable
                (fun ω ↦ (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j) μProb :=
              (pj.continuous.comp_stronglyMeasurable
                ((sgnAsympNoise_stronglyMeasurable c hε μ hν hν_sum hc_meas hc_int Xseq V₀ γ β
                  hX_meas hV0_meas k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
            refine Integrable.of_bound (hm_sm.aestronglyMeasurable.mul hN_j) (R_m * 4)
              (ae_of_all _ fun ω ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have hnj : |(sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j| ≤ 4 := by
              have h1 := PiLp.norm_apply_le (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω) j
              simpa [Real.norm_eq_abs] using h1.trans (norm_sgnAsympNoise_le c ε μ hν hν_sum
                Xseq V₀ γ β k ω)
            exact mul_le_mul (hRm i j ω) hnj (abs_nonneg _)
              (le_trans (abs_nonneg _) (hRm i j ω))
          have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset (Fin J)))
            (fun j _ ↦ hterm_int j) (ℱ k)
          have hpull : ∀ j : Fin J,
              μProb[fun ω ↦ Mat k ω i j * (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j | ℱ k]
                =ᵐ[μProb] 0 := fun j ↦ by
            let p := EuclideanSpace.proj (𝕜 := ℝ) j
            have hNj_int : Integrable
                (fun ω ↦ (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω).ofLp j) μProb :=
              p.integrable_comp hN_int
            have hMat_sm : StronglyMeasurable[ℱ k] (fun ω ↦ Mat k ω i j) :=
              ((Matrix.measurable_apply (i := i) (j := j)).comp (hMat_meas k)).stronglyMeasurable
            have h1 := condExp_mul_of_stronglyMeasurable_left hMat_sm (hterm_int j) hNj_int
            have h2 := condExp_proj_zero μProb (m := ℱ k) (sgnAsympNoise c ε μ ν Xseq V₀ γ β k)
              hN_int hN_cz j
            filter_upwards [h1, h2] with ω ha hb
            have hmeq : ((fun ω' ↦ Mat k ω' i j) *
                (fun ω' ↦ (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp j)) =
                fun ω' ↦ Mat k ω' i j * (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp j := rfl
            rw [hmeq] at ha
            dsimp only [Pi.mul_apply, Pi.zero_apply] at ha hb
            change μProb[fun ω' ↦ Mat k ω' i j *
              (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp j | ℱ k] ω = 0
            rw [ha, hb, mul_zero]
          have hall := ae_all_iff.mpr hpull
          filter_upwards [hsum_ce, hall] with ω hs hj0
          have hs' : μProb[fun ω' ↦ (M k ω').ofLp i | ℱ k] ω =
              ∑ j : Fin J, μProb[fun ω' ↦ Mat k ω' i j *
                (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω').ofLp j | ℱ k] ω := by
            rw [hM_coord]
            simpa only [Finset.sum_apply] using hs
          change μProb[fun ω' ↦ (M k ω').ofLp i | ℱ k] ω = 0
          rw [hs']
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simpa only [Pi.zero_apply] using hj0 j
        have hcomp_ce : ∀ i : Fin J, ∀ᵐ ω ∂μProb, (μProb[M k | ℱ k] ω).ofLp i = 0 := fun i ↦ by
          let p := EuclideanSpace.proj (𝕜 := ℝ) i
          have hc := p.comp_condExp_comm hM_int (m := ℱ k)
          filter_upwards [hc, hcoord i] with ω h1 h2
          have hpeq : (⇑p ∘ M k) = fun ω' ↦ (M k ω').ofLp i := rfl
          rw [hpeq] at h1
          dsimp only [Function.comp_apply, Pi.zero_apply] at h1 h2
          change p (μProb[M k | ℱ k] ω) = 0
          rw [h1, h2]
        filter_upwards [ae_all_iff.mpr hcomp_ce] with ω hω
        ext i
        exact hω i
      · have hM_zero_fun : M k = 0 := by ext ω i; simp [M, hkn]
        rw [hM_zero_fun, condExp_zero]
    have hsum_Qtr : (fun ω ↦ (Real.sqrt (n : ℝ)) • Q_tr n ω) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 n, M k ω := by
      ext ω i
      dsimp only [Q_tr]
      rw [Finset.smul_sum]
      refine congrArg (fun v : EuclideanSpace ℝ (Fin J) ↦ v.ofLp i)
        (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      simp only [M, hkn, ↓reduceIte, smul_smul]
    simp_rw [congrFun hsum_Qtr]
    rw [integral_norm_sum_Icc_sq_eq_sum μProb M hM_meas hM_L2 hM_zero n, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hM_sq_int : Integrable (fun ω ↦ ‖M k ω‖ ^ 2) μProb :=
      (memLp_two_iff_integrable_sq_norm
        ((hM_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mp (hM_L2 k)
    have hfrob_int : Integrable (fun ω ↦
        (16 * κ ^ 2) * (((n : ℝ) / (k : ℝ) ^ 2) *
          (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * frobSq (D_tr k ω))) μProb := by
      have hm_meas : Measurable (fun ω ↦ frobSq (D_tr k ω)) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((Matrix.measurable_apply (i := i) (j := j)).comp
            ((hDtr_meas k).mono (ℱ.le k) le_rfl)).pow_const 2
      have hm : AEStronglyMeasurable (fun ω ↦ frobSq (D_tr k ω)) μProb :=
        hm_meas.stronglyMeasurable.aestronglyMeasurable
      have hint_f : Integrable (fun ω ↦ frobSq (D_tr k ω)) μProb :=
        Integrable.of_bound hm 1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfrob_tr_nn k ω)]
          exact hfrob_tr_le k ω)
      exact (hint_f.const_mul _).const_mul _
    have hpt : ∀ ω, ‖M k ω‖ ^ 2 ≤
        (16 * κ ^ 2) * (((n : ℝ) / (k : ℝ) ^ 2) *
          (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * frobSq (D_tr k ω)) := fun ω ↦ by
      have hM_bd1 : ‖M k ω‖ ≤ (Real.sqrt (n : ℝ) * (k : ℝ)⁻¹) *
          (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * (4 * Real.sqrt (frobSq (D_tr k ω)))) := by
        simp only [M, hkn, ↓reduceIte]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hp := hκ k n hkn
          ((D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω))
        have hD_lin : ‖(D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖ ≤
            4 * Real.sqrt (frobSq (D_tr k ω)) := by
          have hl2 := l2_toEuclideanLin_le_sqrt_sum_sq (D_tr k ω)
            (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)
          have hns := norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀ γ β k ω
          calc ‖(D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖
              ≤ Real.sqrt (frobSq (D_tr k ω)) * 4 :=
                hl2.trans (mul_le_mul_of_nonneg_left hns (Real.sqrt_nonneg _))
            _ = 4 * Real.sqrt (frobSq (D_tr k ω)) := by ring
        exact hp.trans (mul_le_mul_of_nonneg_left hD_lin (by positivity))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hM_bd1 2
      simp_rw [mul_pow] at hsq
      rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (hfrob_tr_nn k ω),
        ← Real.rpow_natCast ((((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) 2,
        ← Real.rpow_mul (by positivity)] at hsq
      refine hsq.trans_eq ?_
      simp only [Nat.cast_ofNat, mul_comm ρ 2]
      rw [div_eq_mul_inv, inv_pow]
      ring
    calc ∫ ω, ‖M k ω‖ ^ 2 ∂μProb
        ≤ ∫ ω, (16 * κ ^ 2) * (((n : ℝ) / (k : ℝ) ^ 2) *
            (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * frobSq (D_tr k ω)) ∂μProb :=
          integral_mono hM_sq_int hfrob_int hpt
      _ = (16 * κ ^ 2) * (((n : ℝ) / (k : ℝ) ^ 2) *
            (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d_seq k) := by
          rw [integral_const_mul, integral_const_mul]
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  have hpre_prob : Tendsto (fun n : ℕ ↦ μProb.real {ω | η / 2 ≤
      ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)‖}) atTop (𝓝 0) := by
    have hae_m : ∀ n : ℕ,
        AEMeasurable (fun ω ↦ (Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)) μProb :=
      fun n ↦ (((hQdiff_sm n).sub (hQtr_sm n)).const_smul
        (Real.sqrt (n : ℝ))).aestronglyMeasurable.aemeasurable
    simpa only [dist_zero_right] using tendsto_measureReal_dist_ge_of_tendsto_ae hae_m hpre_ae hη2
  have hQtr_prob : Tendsto (fun n : ℕ ↦ μProb.real {ω | η / 2 ≤
      ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖}) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n : ℕ ↦
        (∫ ω, ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ ^ 2 ∂μProb) / (η / 2) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hQtr_L2_lim.div_const ((η / 2) ^ 2)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hrhs
    have hsq_int : Integrable (fun ω ↦ ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ ^ 2) μProb := by
      have hsm : StronglyMeasurable (fun ω ↦ (Real.sqrt (n : ℝ)) • Q_tr n ω) :=
        (hQtr_sm n).const_smul (Real.sqrt (n : ℝ))
      have hbd : ∃ R_n : ℝ, ∀ ω, ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ ^ 2 ≤ R_n := by
        let R_n : ℝ := ((Real.sqrt (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ *
          (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * 4)) ^ 2
        refine ⟨R_n, fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_))
          (Real.sqrt_nonneg _)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
        refine mul_le_mul_of_nonneg_left ((hκ k n hkn _).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hl2 := l2_toEuclideanLin_le_sqrt_sum_sq (D_tr k ω)
          (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)
        have hsq1 : Real.sqrt (frobSq (D_tr k ω)) ≤ 1 := by
          simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hfrob_tr_le k ω)
        calc ‖(D_tr k ω).toEuclideanLin (sgnAsympNoise c ε μ ν Xseq V₀ γ β k ω)‖
            ≤ Real.sqrt (frobSq (D_tr k ω)) * 4 :=
              hl2.trans (mul_le_mul_of_nonneg_left (norm_sgnAsympNoise_le c ε μ hν hν_sum Xseq V₀
                γ β k ω) (Real.sqrt_nonneg _))
          _ ≤ 1 * 4 := mul_le_mul_of_nonneg_right hsq1 zero_le_four
          _ = 4 := one_mul 4
      obtain ⟨R_n, hRn⟩ := hbd
      exact Integrable.of_bound
        (((continuous_pow 2).comp_stronglyMeasurable hsm.norm).aestronglyMeasurable) R_n
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hRn ω)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _) hsq_int
      ((η / 2) ^ 2)
    have hset_eq : {ω | η / 2 ≤ ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖} =
        {ω | (η / 2) ^ 2 ≤ ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq]; exact (sq_le_sq₀ hη2.le (norm_nonneg _)).symm
    rw [hset_eq]
    exact (le_div_iff₀' (sq_pos_of_pos hη2)).mpr hmarkov
  have hzero : Tendsto (fun n : ℕ ↦
      μProb.real {ω | η / 2 ≤ ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)‖} +
      μProb.real {ω | η / 2 ≤ ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hpre_prob.add hQtr_prob
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hzero
  have hsub_set : {ω | η ≤ ‖(Real.sqrt (n : ℝ)) • (sgnAsympQfull c ε μ ν Xseq V₀ γ β vStar n ω -
        sgnAsympQclean c ε μ ν Xseq V₀ γ β vStar n ω)‖} ⊆
      {ω | η / 2 ≤ ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)‖} ∪
      {ω | η / 2 ≤ ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hsplit : (Real.sqrt (n : ℝ)) • Q_diff n ω =
        (Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω) + (Real.sqrt (n : ℝ)) • Q_tr n ω := by
      rw [← smul_add, sub_add_cancel]
    have hlt_norm : ‖(Real.sqrt (n : ℝ)) • Q_diff n ω‖ < η := by
      rw [hsplit]
      calc ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω) + (Real.sqrt (n : ℝ)) • Q_tr n ω‖
          ≤ ‖(Real.sqrt (n : ℝ)) • (Q_diff n ω - Q_tr n ω)‖ +
              ‖(Real.sqrt (n : ℝ)) • Q_tr n ω‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := add_lt_add hlt.1 hlt.2
        _ = η := add_halves η
    exact (not_le_of_gt hlt_norm) hω
  exact (measureReal_mono hsub_set).trans (measureReal_union_le _ _)

end MartingalePerturbation

end Papers.arxiv_2107_05291
