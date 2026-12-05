module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqing Qi, Fang Li, Shengli Tan, Xiangyun
   Zhang, "Training Generative Adversarial Networks with Adaptive Composite Gradient",
   arXiv:2111.05508 (v1), https://arxiv.org/abs/2111.05508. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05508.Defs
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bilinear Game Convergence for OMD and ACG Case 1

Formalization of linear convergence under spectral radius contraction, the Optimistic Mirror Descent
(OMD) non-asymptotic complexity bound on zero-sum bilinear games, and the Case 1 reduction of
Algorithm 1 to OMD from Qi, Li, Tan, and Zhang (`arXiv:2111.05508v1`).

## Main declarations

* `Papers.arxiv_2111_05508.linear_convergence_of_spectralRadius_lt_one`,
  `Papers.arxiv_2111_05508.linear_convergence_of_spectralRadius_lt_one_fintype`: linear
  convergence to `0` of `x_{k+1} = F x_k` whenever `\rho(F) < 1`.
* `Papers.arxiv_2111_05508.omdStep`, `Papers.arxiv_2111_05508.isHermitian_mul_transpose_self`,
  `Papers.arxiv_2111_05508.maxEigAAT`, `Papers.arxiv_2111_05508.minEigAAT`,
  `Papers.arxiv_2111_05508.minEigAAT_pos`: Optimistic Mirror Descent update operator and
  extremal eigenvalues of `A A^T`.
* `Papers.arxiv_2111_05508.omd_bilinear_convergence`,
  `Papers.arxiv_2111_05508.omd_bilinear_convergence_exact`,
  `Papers.arxiv_2111_05508.omd_bilinear_convergence_prodNorm`: non-asymptotic OMD convergence
  bounds on zero-sum bilinear games.
* `Papers.arxiv_2111_05508.acgBilinearStep_case1_eq_omdStep`,
  `Papers.arxiv_2111_05508.acgBilinearStep_case1_bilinearZeroSumLoss_eq_omdStep`,
  `Papers.arxiv_2111_05508.acgBilinearStep_case1_simultaneousGrad_eq_omdStep`,
  `Papers.arxiv_2111_05508.acg_bilinear_case1_convergence`,
  `Papers.arxiv_2111_05508.acg_affine_bilinear_case1_convergence`: Case 1 reduction of Algorithm 1
  (`\alpha = 2\beta = 2\eta`) to OMD and trajectory convergence on bilinear and affine bilinear
  games.

## Source correspondence

Read against `ACG.tex` (`arXiv:2111.05508v1`, Section 5.1):

* `Theorem \ref{t1}` (`ACG.tex` lines 417–419): `linear_convergence_of_spectralRadius_lt_one` and
  `linear_convergence_of_spectralRadius_lt_one_fintype` (strictly generalized by dropping the
  unneeded nonsingularity assumption on `F`).
* `Theorem \ref{omd}` (`ACG.tex` lines 421–434): `omdStep`, `maxEigAAT`, `minEigAAT`,
  `minEigAAT_pos`, `omd_bilinear_convergence`, `omd_bilinear_convergence_exact`, and
  `omd_bilinear_convergence_prodNorm`.
* Case 1 analysis & `\eqref{f1}` (`ACG.tex` lines 402–415, 438–454):
  `acgBilinearStep_case1_eq_omdStep`, `acgBilinearStep_case1_bilinearZeroSumLoss_eq_omdStep`,
  `acgBilinearStep_case1_simultaneousGrad_eq_omdStep`, `acg_bilinear_case1_convergence`, and
  `acg_affine_bilinear_case1_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_05508

noncomputable section

open scoped Matrix RealInnerProductSpace

/-! ### Linear convergence under spectral radius `< 1` -/

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_pow_apply {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : ℕ, x (k + 1) = Matrix.toEuclideanLin F (x k)) (k : ℕ) :
    x k = Matrix.toEuclideanLin (F ^ k) (x 0) := by
  induction k with
  | zero => rw [pow_zero, toEuclideanLin_one_apply]
  | succ k ih => rw [hx k, ih, pow_succ', toEuclideanLin_mul_apply]

private lemma matrix_map_pow {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    (F ^ k).map (algebraMap ℝ ℂ) = (F.map (algebraMap ℝ ℂ)) ^ k := by
  induction k with
  | zero => ext i j; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply]

private lemma spectralRadius_toContinuousLinearMap_toEuclideanLin {d : ℕ}
    (FC : Matrix (Fin d) (Fin d) ℂ) :
    spectralRadius ℂ (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin FC : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))) =
      spectralRadius ℂ FC := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
  suffices hspec :
      spectrum ℂ (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin FC : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d))) =
        spectrum ℂ FC by rw [hspec]
  rw [← Matrix.spectrum_toLpLin (2 : ENNReal)]
  ext z
  simp only [spectrum.mem_iff, not_iff_not]
  set f : EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    algebraMap ℂ (EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) z -
      Matrix.toLpLin 2 2 FC
  have hmap :
      algebraMap ℂ (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) z -
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin FC) =
      LinearMap.toContinuousLinearMap f := by ext v; rfl
  rw [hmap]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨f, u.inv.toLinearMap, ?_, ?_⟩, rfl⟩
    · refine LinearMap.ext fun v ↦ ?_
      have h1 := DFunLike.congr_fun u.mul_inv v; rw [hu] at h1; exact h1
    · refine LinearMap.ext fun v ↦ ?_
      have h2 := DFunLike.congr_fun u.inv_mul v; rw [hu] at h2; exact h2
  · rintro ⟨u, hu⟩
    refine ⟨⟨LinearMap.toContinuousLinearMap f, LinearMap.toContinuousLinearMap u.inv, ?_, ?_⟩,
      rfl⟩
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 := DFunLike.congr_fun u.mul_inv v; rw [hu] at h1; exact h1
    · refine ContinuousLinearMap.ext fun v ↦ ?_
      have h2 := DFunLike.congr_fun u.inv_mul v; rw [hu] at h2; exact h2

private lemma exists_bound_norm_clm_pow_of_spectralRadius_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hrho : spectralRadius ℂ T < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖T ^ k‖ ≤ C * r ^ k := by
  obtain ⟨r₀, hr_lo, hr_hi⟩ := exists_between hrho
  have hr₀_ne_top : r₀ ≠ ⊤ := ne_top_of_lt hr_hi
  set r₁ : NNReal := r₀.toNNReal
  have hr₁_coe : (r₁ : ENNReal) = r₀ := ENNReal.coe_toNNReal hr₀_ne_top
  have hr₁_lt_one : (r₁ : ℝ) < 1 := by
    rw [← ENNReal.coe_one, ← hr₁_coe] at hr_hi; exact_mod_cast hr_hi
  set r : NNReal := max r₁ (1 / 2)
  have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_right (r₁ : ℝ) (1 / 2))
  have hr_lt_one : (r : ℝ) < 1 := max_lt hr₁_lt_one (by norm_num)
  have hr_gt_rho : spectralRadius ℂ T < (r : ENNReal) :=
    lt_of_lt_of_le hr_lo (hr₁_coe ▸ ENNReal.coe_le_coe.mpr (le_max_left r₁ (1 / 2)))
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hr_gt_rho))
  set K₁ : ℕ := max K₀ 1
  have hlarge : ∀ k ≥ K₁, ‖T ^ k‖ ≤ (r : ℝ) ^ k := by
    intro k hk
    have hk₀ : K₀ ≤ k := le_trans (le_max_left K₀ 1) hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := hK₀ k hk₀
    rw [← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (NNReal.coe_pos.mp hr_pos))] at h1
    have hpow := pow_lt_pow_left₀ h1 (Real.rpow_nonneg (norm_nonneg _) _) (by omega : k ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel hk_ne, Real.rpow_one] at hpow
    exact le_of_lt hpow
  let s : Finset ℕ := Finset.range K₁
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  set C : ℝ := max 1 (s.sup' hs_ne fun k ↦ ‖T ^ k‖ / (r : ℝ) ^ k)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), (r : ℝ), ⟨hr_pos, hr_lt_one⟩, fun k ↦ ?_⟩
  by_cases hk : k < K₁
  · exact (div_le_iff₀ (pow_pos hr_pos k)).mp <|
      le_trans (Finset.le_sup' (fun j ↦ ‖T ^ j‖ / (r : ℝ) ^ j) (Finset.mem_range.mpr hk))
        (le_max_right 1 _)
  · push Not at hk
    calc ‖T ^ k‖ ≤ (r : ℝ) ^ k := hlarge k hk
      _ = 1 * (r : ℝ) ^ k := (one_mul _).symm
      _ ≤ C * (r : ℝ) ^ k := mul_le_mul_of_nonneg_right (le_max_left 1 _) (pow_nonneg hr_pos.le k)

/-- Linear convergence to `0` of the real matrix iteration `x_{k+1} = F x_k` under the spectral
radius condition `\rho(F) < 1` (generalizing the nonsingular case). -/
theorem linear_convergence_of_spectralRadius_lt_one {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ}
    (hrho : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : ℕ, x (k + 1) = Matrix.toEuclideanLin F (x k)) :
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k‖ ≤ C * r ^ k * ‖x 0‖) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  let FC : Matrix (Fin d) (Fin d) ℂ := F.map (algebraMap ℝ ℂ)
  let TC : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin FC)
  have hrho_TC : spectralRadius ℂ TC < 1 := by
    rw [spectralRadius_toContinuousLinearMap_toEuclideanLin FC]; exact hrho
  obtain ⟨C, hC, r, hr, hbound⟩ := exists_bound_norm_clm_pow_of_spectralRadius_lt_one hrho_TC
  have hTC_pow : ∀ (k : ℕ) (vC : EuclideanSpace ℂ (Fin d)),
      (TC ^ k) vC = Matrix.toEuclideanLin (FC ^ k) vC := by
    intro k
    induction k with
    | zero => intro vC; ext i; simp [TC, Matrix.toEuclideanLin]
    | succ k ih =>
      intro vC; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      ext i; simp only [TC, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hx_bound : ∀ k : ℕ, ‖x k‖ ≤ C * r ^ k * ‖x 0‖ := by
    intro k; rw [toEuclideanLin_pow_apply F hx k]
    have hnorm_step : ‖Matrix.toEuclideanLin (F ^ k) (x 0)‖ ≤ ‖TC ^ k‖ * ‖x 0‖ := by
      let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i ↦ ((x 0).ofLp i : ℂ))
      have hvC_norm : ‖vC‖ = ‖x 0‖ := by
        have hsq : ‖vC‖ ^ 2 = ‖x 0‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, vC, Real.norm_eq_abs, sq_abs, Complex.norm_real]
        nlinarith [norm_nonneg vC, norm_nonneg (x 0)]
      have hmap_norm : ‖Matrix.toEuclideanLin (F ^ k) (x 0)‖ = ‖(TC ^ k) vC‖ := by
        rw [hTC_pow k vC, ← matrix_map_pow F k]
        have hsq : ‖Matrix.toEuclideanLin (F ^ k) (x 0)‖ ^ 2 =
            ‖Matrix.toEuclideanLin ((F ^ k).map (algebraMap ℝ ℂ)) vC‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Matrix.map_apply, vC]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hc : (∑ j, (algebraMap ℝ ℂ) ((F ^ k) i j) * ((x 0).ofLp j : ℂ)) =
              ((∑ j, (F ^ k) i j * (x 0).ofLp j : ℝ) : ℂ) := by push_cast; rfl
          rw [hc, Complex.norm_real]
        nlinarith [norm_nonneg (Matrix.toEuclideanLin (F ^ k) (x 0)),
          norm_nonneg (Matrix.toEuclideanLin ((F ^ k).map (algebraMap ℝ ℂ)) vC)]
      rw [hmap_norm, ← hvC_norm]; exact (TC ^ k).le_opNorm vC
    exact le_trans hnorm_step (mul_le_mul_of_nonneg_right (hbound k) (norm_nonneg (x 0)))
  refine ⟨⟨C, hC, r, hr, hx_bound⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k * ‖x 0‖) Filter.atTop (nhds 0) := by
    have hr_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
    simpa only [mul_zero, mul_right_comm] using hr_tend.const_mul (C * ‖x 0‖)
  exact squeeze_zero (fun k ↦ norm_nonneg (x k)) hx_bound hlim

/-- Linear convergence to `0` for `x_{k+1} = F x_k` on `EuclideanSpace ℝ ι` for any finite index
type `ι` (such as `Fin 6 × Fin d`) when `\rho(F) < 1`. -/
theorem linear_convergence_of_spectralRadius_lt_one_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ}
    (hrho : spectralRadius ℂ (F.map (algebraMap ℝ ℂ)) < 1)
    {x : ℕ → EuclideanSpace ℝ ι}
    (hx : ∀ k : ℕ, x (k + 1) = Matrix.toEuclideanLin F (x k)) :
    (∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k‖ ≤ C * r ^ k * ‖x 0‖) ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let F' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ e F
  have hspec : spectrum ℂ (F'.map (algebraMap ℝ ℂ)) = spectrum ℂ (F.map (algebraMap ℝ ℂ)) := by
    have hmap : F'.map (algebraMap ℝ ℂ) =
        Matrix.reindexAlgEquiv ℂ ℂ e (F.map (algebraMap ℝ ℂ)) := by
      ext i j; rfl
    rw [hmap]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e) (F.map (algebraMap ℝ ℂ))
  have hrho' : spectralRadius ℂ (F'.map (algebraMap ℝ ℂ)) < 1 := by
    by_cases hι : Nonempty ι
    · have : Nonempty (Fin (Fintype.card ι)) := ⟨e hι.some⟩
      rw [spectralRadius_eq_of_unital, hspec, ← spectralRadius_eq_of_unital]
      exact hrho
    · have hemp : IsEmpty (Fin (Fintype.card ι)) := not_nonempty_iff.mp fun h ↦ hι ⟨e.symm h.some⟩
      have h0 : F'.map (algebraMap ℝ ℂ) = 0 := Subsingleton.elim _ _
      rw [h0, spectrum.spectralRadius_zero]
      exact zero_lt_one
  let x' : ℕ → EuclideanSpace ℝ (Fin (Fintype.card ι)) :=
    fun k ↦ WithLp.toLp 2 (fun j ↦ (x k).ofLp (e.symm j))
  have hnorm_eq : ∀ k : ℕ, ‖x' k‖ = ‖x k‖ := by
    intro k
    have hsq : ‖x' k‖ ^ 2 = ‖x k‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x', Real.norm_eq_abs, sq_abs]
      exact Equiv.sum_comp e.symm (fun i ↦ (x k).ofLp i ^ 2)
    nlinarith [norm_nonneg (x' k), norm_nonneg (x k)]
  have hx' : ∀ k : ℕ, x' (k + 1) = Matrix.toEuclideanLin F' (x' k) := by
    intro k
    ext j
    have hstep := congr_arg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp (e.symm j)) (hx k)
    simp only [x', F', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at hstep ⊢
    rw [← Equiv.sum_comp e.symm (fun x_1 ↦ F (e.symm j) x_1 * (x k).ofLp x_1)] at hstep
    exact hstep
  obtain ⟨⟨C, hC, r, hr, hbound⟩, _⟩ :=
    linear_convergence_of_spectralRadius_lt_one hrho' hx'
  have hx_bound : ∀ k : ℕ, ‖x k‖ ≤ C * r ^ k * ‖x 0‖ := fun k ↦ by
    rw [← hnorm_eq k, ← hnorm_eq 0]
    exact hbound k
  refine ⟨⟨C, hC, r, hr, hx_bound⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k * ‖x 0‖) Filter.atTop (nhds 0) := by
    have hr_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
    simpa only [mul_zero, mul_right_comm] using hr_tend.const_mul (C * ‖x 0‖)
  exact squeeze_zero (fun k ↦ norm_nonneg (x k)) hx_bound hlim

/-! ### Optimistic Mirror Descent (OMD) complexity for bilinear games -/

/-- One step of Optimistic Mirror Descent (OMD) for the zero-sum bilinear game
`V(\theta, \phi) = \theta^T A \phi`. -/
def omdStep {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eta : ℝ)
    (zPrev zCurr : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (zCurr.1 - (2 * eta) • Matrix.toEuclideanLin A zCurr.2 + eta • Matrix.toEuclideanLin A zPrev.2,
   zCurr.2 + (2 * eta) • Matrix.toEuclideanLin Aᵀ zCurr.1 - eta • Matrix.toEuclideanLin Aᵀ zPrev.1)

/-- Defining formula for `omdStep`. -/
theorem omdStep_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eta : ℝ)
    (zPrev zCurr : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    omdStep A eta zPrev zCurr =
      (zCurr.1 - (2 * eta) • Matrix.toEuclideanLin A zCurr.2 +
          eta • Matrix.toEuclideanLin A zPrev.2,
       zCurr.2 + (2 * eta) • Matrix.toEuclideanLin Aᵀ zCurr.1 -
          eta • Matrix.toEuclideanLin Aᵀ zPrev.1) := by unfold omdStep; rfl

/-- First player component of `omdStep`. -/
@[simp] theorem omdStep_fst {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eta : ℝ)
    (zPrev zCurr : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (omdStep A eta zPrev zCurr).1 =
      zCurr.1 - (2 * eta) • Matrix.toEuclideanLin A zCurr.2 +
        eta • Matrix.toEuclideanLin A zPrev.2 := by rw [omdStep_def]

/-- Second player component of `omdStep`. -/
@[simp] theorem omdStep_snd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (eta : ℝ)
    (zPrev zCurr : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (omdStep A eta zPrev zCurr).2 =
      zCurr.2 + (2 * eta) • Matrix.toEuclideanLin Aᵀ zCurr.1 -
        eta • Matrix.toEuclideanLin Aᵀ zPrev.1 := by rw [omdStep_def]

/-- The Gram matrix `A * Aᵀ` is Hermitian (real symmetric) for any real matrix `A`. -/
theorem isHermitian_mul_transpose_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (A * Aᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Largest eigenvalue `\lambda_{\max}(A A^T)` of `A A^T` for `0 < d`. -/
def maxEigAAT {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (isHermitian_mul_transpose_self A).eigenvalues

/-- Defining formula for `maxEigAAT`. -/
theorem maxEigAAT_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    maxEigAAT A hd = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (isHermitian_mul_transpose_self A).eigenvalues := by unfold maxEigAAT; rfl

/-- Smallest eigenvalue `\lambda_{\min}(A A^T)` of `A A^T` for `0 < d`. -/
def minEigAAT {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (isHermitian_mul_transpose_self A).eigenvalues

/-- Defining formula for `minEigAAT`. -/
theorem minEigAAT_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    minEigAAT A hd = Finset.inf' Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      (isHermitian_mul_transpose_self A).eigenvalues := by unfold minEigAAT; rfl

/-- Every eigenvalue of `A * Aᵀ` is bounded above by `maxEigAAT A hd`. -/
theorem eigenvalues_le_maxEigAAT {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) (i : Fin d) :
    (isHermitian_mul_transpose_self A).eigenvalues i ≤ maxEigAAT A hd := by
  rw [maxEigAAT_def]; exact Finset.le_sup' _ (Finset.mem_univ i)

/-- Every eigenvalue of `A * Aᵀ` is bounded below by `minEigAAT A hd`. -/
theorem minEigAAT_le_eigenvalues {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) (i : Fin d) :
    minEigAAT A hd ≤ (isHermitian_mul_transpose_self A).eigenvalues i := by
  rw [minEigAAT_def]; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Ordering `minEigAAT A hd ≤ maxEigAAT A hd` between extremal eigenvalues of `A * Aᵀ`. -/
theorem minEigAAT_le_maxEigAAT {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hd : 0 < d) :
    minEigAAT A hd ≤ maxEigAAT A hd :=
  le_trans (minEigAAT_le_eigenvalues A hd ⟨0, hd⟩) (eigenvalues_le_maxEigAAT A hd ⟨0, hd⟩)

private lemma toEuclideanLin_mul_transpose_eigenvector {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) :
    Matrix.toEuclideanLin (A * Aᵀ) ((isHermitian_mul_transpose_self A).eigenvectorBasis i) =
      ((isHermitian_mul_transpose_self A).eigenvalues i) •
        ((isHermitian_mul_transpose_self A).eigenvectorBasis i) := by
  ext j; simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congr_fun ((isHermitian_mul_transpose_self A).mulVec_eigenvectorBasis i) j

private lemma mul_transpose_eigenvalue_eq_norm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) :
    (isHermitian_mul_transpose_self A).eigenvalues i =
      ‖Matrix.toEuclideanLin Aᵀ ((isHermitian_mul_transpose_self A).eigenvectorBasis i)‖ ^ 2 := by
  set hAAT := isHermitian_mul_transpose_self A; set u := hAAT.eigenvectorBasis i
  have hnorm_u : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hAAT.eigenvectorBasis.orthonormal.1 i, one_pow]
  calc hAAT.eigenvalues i = hAAT.eigenvalues i * ⟪u, u⟫ := by rw [hnorm_u, mul_one]
    _ = ⟪u, (hAAT.eigenvalues i) • u⟫ := by rw [inner_smul_right]
    _ = ⟪u, Matrix.toEuclideanLin (A * Aᵀ) u⟫ := by rw [toEuclideanLin_mul_transpose_eigenvector]
    _ = ⟪u, Matrix.toEuclideanLin A (Matrix.toEuclideanLin Aᵀ u)⟫ := by
          rw [toEuclideanLin_mul_apply]
    _ = ⟪Matrix.toEuclideanLin Aᵀ u, Matrix.toEuclideanLin Aᵀ u⟫ :=
          (inner_toEuclideanLin_transpose A u _).symm
    _ = ‖Matrix.toEuclideanLin Aᵀ u‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- When `A` is nonsingular (`IsUnit A`) and `0 < d`, every eigenvalue of `A * Aᵀ` is strictly
positive, so `0 < minEigAAT A hd`. -/
theorem minEigAAT_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A) (hd : 0 < d) :
    0 < minEigAAT A hd := by
  refine (Finset.lt_inf'_iff (H := ⟨⟨0, hd⟩, Finset.mem_univ _⟩)).mpr fun i _ ↦ ?_
  set hAAT := isHermitian_mul_transpose_self A
  have hnonneg : 0 ≤ hAAT.eigenvalues i := by
    rw [mul_transpose_eigenvalue_eq_norm_sq A i]; positivity
  have hAT : IsUnit Aᵀ := by simpa using hA
  have hdet_ne : (A * Aᵀ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A * Aᵀ)).mp (hA.mul hAT))
  have hne : hAAT.eigenvalues i ≠ 0 := fun hzero ↦ hdet_ne <| by
    rw [hAAT.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero])
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

private lemma exists_singularBasis_of_isUnit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) :
    ∃ (u vb : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ),
      (∀ i, σ i ^ 2 = (isHermitian_mul_transpose_self A).eigenvalues i) ∧
      (∀ i, 0 < σ i) ∧
      (∀ i (y : EuclideanSpace ℝ (Fin d)),
        u.repr (Matrix.toEuclideanLin A y) i = σ i * vb.repr y i) ∧
      (∀ i (x : EuclideanSpace ℝ (Fin d)),
        vb.repr (Matrix.toEuclideanLin Aᵀ x) i = σ i * u.repr x i) := by
  have hne_d : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set hAAT := isHermitian_mul_transpose_self A
  set u := hAAT.eigenvectorBasis
  have hμ_pos : ∀ i : Fin d, 0 < hAAT.eigenvalues i := fun i ↦
    lt_of_lt_of_le (minEigAAT_pos A hA hd) (minEigAAT_le_eigenvalues A hd i)
  let σ : Fin d → ℝ := fun i ↦ Real.sqrt (hAAT.eigenvalues i)
  have hσ_sq : ∀ i, σ i ^ 2 = hAAT.eigenvalues i := fun i ↦ Real.sq_sqrt (le_of_lt (hμ_pos i))
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hμ_pos i)
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ (σ i)⁻¹ • Matrix.toEuclideanLin Aᵀ (u i)
  have hv_inner : ∀ i j : Fin d, ⟪v i, v j⟫ = if i = j then 1 else 0 := by
    intro i j
    have horth_ij : ⟪u i, u j⟫ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), real_inner_self_eq_norm_sq,
          u.orthonormal.1 i, one_pow]
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), u.orthonormal.2 hij]
    calc ⟪v i, v j⟫
        = (σ i)⁻¹ * ((σ j)⁻¹ *
            ⟪Matrix.toEuclideanLin Aᵀ (u i), Matrix.toEuclideanLin Aᵀ (u j)⟫) := by
          simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [mul_left_comm (σ i)⁻¹]
      _ = (σ i)⁻¹ * ((σ j)⁻¹ * ⟪u i, Matrix.toEuclideanLin (A * Aᵀ) (u j)⟫) := by
          rw [inner_toEuclideanLin_transpose A (u i) (Matrix.toEuclideanLin Aᵀ (u j)),
            toEuclideanLin_mul_apply]
      _ = (σ i)⁻¹ * ((σ j)⁻¹ * (hAAT.eigenvalues j * ⟪u i, u j⟫)) := by
          rw [toEuclideanLin_mul_transpose_eigenvector A j, inner_smul_right]
      _ = if i = j then 1 else 0 := by
          rw [horth_ij]; split_ifs with hij
          · subst hij; rw [← hσ_sq i]; field_simp [ne_of_gt (hσ_pos i)]
          · ring
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr hv_inner
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← coe_basisOfOrthonormalOfCardEqFinrank hv_orth (by simp)]
    exact ge_of_eq (basisOfOrthonormalOfCardEqFinrank hv_orth (by simp)).span_eq
  let vb : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mk hv_orth hspan
  have hvb_apply : ∀ i : Fin d, vb i = v i := fun i ↦ by dsimp [vb]; rw [OrthonormalBasis.coe_mk]
  refine ⟨u, vb, σ, hσ_sq, hσ_pos, ?_, ?_⟩
  · intro i y
    have hAT_u : Matrix.toEuclideanLin Aᵀ (u i) = σ i • vb i := by
      rw [hvb_apply i]; simp only [v, smul_smul, mul_inv_cancel₀ (ne_of_gt (hσ_pos i)), one_smul]
    rw [u.repr_apply_apply, vb.repr_apply_apply, ← inner_toEuclideanLin_transpose, hAT_u,
      inner_smul_left, RCLike.conj_to_real]
  · intro i x
    have hA_vb : Matrix.toEuclideanLin A (vb i) = σ i • u i := by
      rw [hvb_apply i]; dsimp [v, u]
      rw [map_smul, ← toEuclideanLin_mul_apply, toEuclideanLin_mul_transpose_eigenvector A i,
        smul_smul, ← hσ_sq i]
      congr 1; field_simp [ne_of_gt (hσ_pos i)]
    have hadj_T : ⟪vb i, Matrix.toEuclideanLin Aᵀ x⟫ = ⟪Matrix.toEuclideanLin A (vb i), x⟫ := by
      simpa [Matrix.transpose_transpose] using (inner_toEuclideanLin_transpose Aᵀ (vb i) x).symm
    rw [vb.repr_apply_apply, u.repr_apply_apply, hadj_T, hA_vb, inner_smul_left,
      RCLike.conj_to_real]

private lemma complex_omd_mode_norm_sq_le {s r : ℝ} (hs_hi : s ^ 2 ≤ 1 / 8)
    (hr_lo : r ≤ s ^ 2) (hr_pos : 0 < r) {w : ℕ → ℂ}
    (hw : ∀ t ≥ 1, w (t + 1) = (1 + 2 * Complex.I * s) * w t - Complex.I * s * w (t - 1))
    (t : ℕ) :
    ‖w t‖ ^ 2 ≤ 16 * (‖w 1‖ ^ 2 + ‖w 0‖ ^ 2) * (1 - r) ^ t := by
  have hdisc_pos : 0 < 1 - 4 * s ^ 2 := by linarith
  set dDisc : ℝ := Real.sqrt (1 - 4 * s ^ 2)
  have hdDisc_sq : dDisc ^ 2 = 1 - 4 * s ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hdDisc_pos : 0 < dDisc := Real.sqrt_pos.mpr hdisc_pos
  have hdDisc_ge_inv_sqrt2 : 1 / Real.sqrt 2 ≤ dDisc := by
    have h1 : (1 / Real.sqrt 2) ^ 2 ≤ dDisc ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), hdDisc_sq]; linarith
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num),
      div_nonneg zero_le_one (Real.sqrt_nonneg 2)]
  let lam₁ : ℂ := ⟨(1 + dDisc) / 2, s⟩
  let lam₂ : ℂ := ⟨(1 - dDisc) / 2, s⟩
  have hsum : lam₁ + lam₂ = 1 + 2 * Complex.I * s := by
    apply Complex.ext <;> simp [lam₁, lam₂] <;> ring
  have hprod : lam₁ * lam₂ = Complex.I * s := by
    apply Complex.ext
    · simp only [lam₁, lam₂, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; nlinarith
    · simp only [lam₁, lam₂, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdiff : lam₁ - lam₂ = (dDisc : ℂ) := by apply Complex.ext <;> simp [lam₁, lam₂]; ring
  have hchar₁ : lam₁ ^ 2 = (1 + 2 * Complex.I * s) * lam₁ - Complex.I * s := by
    rw [← hsum, ← hprod]; ring
  have hchar₂ : lam₂ ^ 2 = (1 + 2 * Complex.I * s) * lam₂ - Complex.I * s := by
    rw [← hsum, ← hprod]; ring
  have hlam₁_sq : ‖lam₁‖ ^ 2 ≤ 1 - s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [lam₁]; nlinarith
  have hlam₂_sq : ‖lam₂‖ ^ 2 ≤ 1 - s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [lam₂]; nlinarith
  have hlam₁_le_one : ‖lam₁‖ ≤ 1 := by
    have : ‖lam₁‖ ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg s]
    nlinarith [norm_nonneg lam₁]
  have hlam₂_le_one : ‖lam₂‖ ≤ 1 := by
    have : ‖lam₂‖ ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg s]
    nlinarith [norm_nonneg lam₂]
  have hdDisc_ne : (dDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdDisc_pos)
  let c₁ : ℂ := (w 1 - lam₂ * w 0) / (dDisc : ℂ)
  let c₂ : ℂ := (lam₁ * w 0 - w 1) / (dDisc : ℂ)
  have hclosed : ∀ n : ℕ, w n = c₁ * lam₁ ^ n + c₂ * lam₂ ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp only [pow_zero, mul_one, c₁, c₂]
        rw [← add_div, show w 1 - lam₂ * w 0 + (lam₁ * w 0 - w 1) = (lam₁ - lam₂) * w 0 by ring,
          hdiff, mul_div_cancel_left₀ _ hdDisc_ne]
      · simp only [Nat.zero_add, pow_one, c₁, c₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
          show (w 1 - lam₂ * w 0) * lam₁ + (lam₁ * w 0 - w 1) * lam₂ =
            (lam₁ - lam₂) * w 1 by ring, hdiff, mul_div_cancel_left₀ _ hdDisc_ne]
      · rw [show m + 2 = (m + 1) + 1 by omega, hw (m + 1) (by omega), Nat.add_sub_cancel,
          ih (m + 1) (by omega), ih m (by omega),
          show lam₁ ^ ((m + 1) + 1) =
            ((1 + 2 * Complex.I * s) * lam₁ - Complex.I * s) * lam₁ ^ m by
            rw [pow_succ', pow_succ', ← mul_assoc, ← sq, hchar₁],
          show lam₂ ^ ((m + 1) + 1) =
            ((1 + 2 * Complex.I * s) * lam₂ - Complex.I * s) * lam₂ ^ m by
            rw [pow_succ', pow_succ', ← mul_assoc, ← sq, hchar₂]]
        ring
  have hinv_dDisc : 1 ≤ Real.sqrt 2 * dDisc := by
    have := mul_le_mul_of_nonneg_left hdDisc_ge_inv_sqrt2 (Real.sqrt_nonneg 2)
    rwa [mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))] at this
  have hc₁_norm : ‖c₁‖ ≤ Real.sqrt 2 * (‖w 1‖ + ‖w 0‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdDisc_pos.le, div_le_iff₀ hdDisc_pos]
    have hnum : ‖w 1 - lam₂ * w 0‖ ≤ ‖w 1‖ + ‖w 0‖ := by
      calc ‖w 1 - lam₂ * w 0‖ ≤ ‖w 1‖ + ‖lam₂ * w 0‖ := norm_sub_le _ _
        _ = ‖w 1‖ + ‖lam₂‖ * ‖w 0‖ := by rw [norm_mul]
        _ ≤ ‖w 1‖ + 1 * ‖w 0‖ := by gcongr
        _ = ‖w 1‖ + ‖w 0‖ := by ring
    nlinarith [norm_nonneg (w 1), norm_nonneg (w 0)]
  have hc₂_norm : ‖c₂‖ ≤ Real.sqrt 2 * (‖w 1‖ + ‖w 0‖) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdDisc_pos.le, div_le_iff₀ hdDisc_pos]
    have hnum : ‖lam₁ * w 0 - w 1‖ ≤ ‖w 1‖ + ‖w 0‖ := by
      calc ‖lam₁ * w 0 - w 1‖ ≤ ‖lam₁ * w 0‖ + ‖w 1‖ := norm_sub_le _ _
        _ = ‖lam₁‖ * ‖w 0‖ + ‖w 1‖ := by rw [norm_mul]
        _ ≤ 1 * ‖w 0‖ + ‖w 1‖ := by gcongr
        _ = ‖w 1‖ + ‖w 0‖ := by ring
    nlinarith [norm_nonneg (w 1), norm_nonneg (w 0)]
  have h1r_nonneg : 0 ≤ 1 - r := by linarith
  have hlam₁_le_sqrt : ‖lam₁‖ ≤ Real.sqrt (1 - r) := by
    have : ‖lam₁‖ ^ 2 ≤ (Real.sqrt (1 - r)) ^ 2 := by rw [Real.sq_sqrt h1r_nonneg]; linarith
    nlinarith [norm_nonneg lam₁, Real.sqrt_nonneg (1 - r)]
  have hlam₂_le_sqrt : ‖lam₂‖ ≤ Real.sqrt (1 - r) := by
    have : ‖lam₂‖ ^ 2 ≤ (Real.sqrt (1 - r)) ^ 2 := by rw [Real.sq_sqrt h1r_nonneg]; linarith
    nlinarith [norm_nonneg lam₂, Real.sqrt_nonneg (1 - r)]
  have hwt_norm : ‖w t‖ ≤ 2 * Real.sqrt 2 * (‖w 1‖ + ‖w 0‖) * (Real.sqrt (1 - r)) ^ t := by
    rw [hclosed t]
    calc ‖c₁ * lam₁ ^ t + c₂ * lam₂ ^ t‖
        ≤ ‖c₁‖ * ‖lam₁‖ ^ t + ‖c₂‖ * ‖lam₂‖ ^ t := by
          simpa only [norm_mul, norm_pow] using norm_add_le (c₁ * lam₁ ^ t) (c₂ * lam₂ ^ t)
      _ ≤ (Real.sqrt 2 * (‖w 1‖ + ‖w 0‖)) * (Real.sqrt (1 - r)) ^ t +
            (Real.sqrt 2 * (‖w 1‖ + ‖w 0‖)) * (Real.sqrt (1 - r)) ^ t := by gcongr
      _ = 2 * Real.sqrt 2 * (‖w 1‖ + ‖w 0‖) * (Real.sqrt (1 - r)) ^ t := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hwt_norm 2
  have hexpand : (2 * Real.sqrt 2 * (‖w 1‖ + ‖w 0‖) * (Real.sqrt (1 - r)) ^ t) ^ 2 =
      8 * (‖w 1‖ + ‖w 0‖) ^ 2 * (1 - r) ^ t := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm t 2, pow_mul,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt h1r_nonneg]; ring
  rw [hexpand] at hsq
  have hsum_sq : (‖w 1‖ + ‖w 0‖) ^ 2 ≤ 2 * (‖w 1‖ ^ 2 + ‖w 0‖ ^ 2) := by
    nlinarith [sq_nonneg (‖w 1‖ - ‖w 0‖)]
  exact le_trans hsq (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1r_nonneg t))

/-- For the zero-sum bilinear game `V(\theta, \phi) = \theta^T A \phi` with nonsingular
`A \in \mathbb{R}^{d \times d}` (`0 < d`), Optimistic Mirror Descent with
`\eta = 1 / (2 \sqrt{2 \lambda_{\max}})` achieves
`\sqrt{\|\theta_T\|^2 + \|\phi_T\|^2} \le \varepsilon` within
`T \ge \lceil 16 (\lambda_{\max} / \lambda_{\min}) \log(4\sqrt{2}\delta / \varepsilon) \rceil`
iterations. -/
theorem omd_bilinear_convergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) {lamMin lamMax delta eps eta : ℝ}
    (hlamMin_pos : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (heig_bounds : ∀ i : Fin d,
      lamMin ≤ (isHermitian_mul_transpose_self A).eigenvalues i ∧
        (isHermitian_mul_transpose_self A).eigenvalues i ≤ lamMax)
    (heta : eta = 1 / (2 * Real.sqrt (2 * lamMax)))
    (hdelta : 0 < delta) (heps : 0 < eps)
    {z : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ≥ 1, z (t + 1) = omdStep A eta (z (t - 1)) (z t))
    (hz0 : Real.sqrt (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2) ≤ delta)
    (hz1 : Real.sqrt (‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2) ≤ delta)
    {T : ℕ}
    (hT_ge : Nat.ceil (16 * (lamMax / lamMin) * Real.log (4 * Real.sqrt 2 * delta / eps)) ≤ T) :
    Real.sqrt (‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2) ≤ eps := by
  have hlamMax_pos : 0 < lamMax := lt_of_lt_of_le hlamMin_pos hlam_le
  have heta_sq : eta ^ 2 = 1 / (8 * lamMax) := by
    rw [heta, div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨u, vb, σ, hσ_sq, _, hu_action, hvb_action⟩ := exists_singularBasis_of_isUnit A hA hd
  set r : ℝ := 1 / (8 * (lamMax / lamMin))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le_one : r ≤ 1 := by
    dsimp [r]; have hkap : 1 ≤ lamMax / lamMin := (one_le_div hlamMin_pos).mpr hlam_le
    rw [div_le_one (by positivity)]; linarith
  have hmode : ∀ i : Fin d, ‖(⟨u.repr (z T).1 i, vb.repr (z T).2 i⟩ : ℂ)‖ ^ 2 ≤
      16 * (‖(⟨u.repr (z 1).1 i, vb.repr (z 1).2 i⟩ : ℂ)‖ ^ 2 +
        ‖(⟨u.repr (z 0).1 i, vb.repr (z 0).2 i⟩ : ℂ)‖ ^ 2) * (1 - r) ^ T := by
    intro i
    let s : ℝ := eta * σ i
    have hs_sq_eq : s ^ 2 = (isHermitian_mul_transpose_self A).eigenvalues i / (8 * lamMax) := by
      dsimp [s]; rw [mul_pow, heta_sq, hσ_sq i]; ring
    have hs_hi : s ^ 2 ≤ 1 / 8 := by
      rw [hs_sq_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(heig_bounds i).2]
    have hr_le_s : r ≤ s ^ 2 := by
      dsimp [r]; rw [hs_sq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : lamMin ≤ (isHermitian_mul_transpose_self A).eigenvalues i := (heig_bounds i).1
      nlinarith [mul_div_cancel₀ lamMax (ne_of_gt hlamMin_pos)]
    let w : ℕ → ℂ := fun t ↦ ⟨u.repr (z t).1 i, vb.repr (z t).2 i⟩
    have hw : ∀ t ≥ 1, w (t + 1) = (1 + 2 * Complex.I * s) * w t - Complex.I * s * w (t - 1) := by
      intro t ht
      have hre : (w (t + 1)).re = (w t).re - 2 * s * (w t).im + s * (w (t - 1)).im := by
        dsimp [w, s]; rw [hz t ht, omdStep_fst, map_add, map_sub, map_smul, map_smul]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hu_action]; ring
      have him : (w (t + 1)).im = (w t).im + 2 * s * (w t).re - s * (w (t - 1)).re := by
        dsimp [w, s]; rw [hz t ht, omdStep_snd, map_sub, map_add, map_smul, map_smul]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvb_action]; ring
      apply Complex.ext <;> simp [hre, him]
    exact complex_omd_mode_norm_sq_le hs_hi hr_le_s hr_pos hw T
  have hsum_norm : ∀ t : ℕ,
      (∑ i : Fin d, ‖(⟨u.repr (z t).1 i, vb.repr (z t).2 i⟩ : ℂ)‖ ^ 2) =
        ‖(z t).1‖ ^ 2 + ‖(z t).2‖ ^ 2 := by
    intro t
    have h1 : (∑ i : Fin d, (u.repr (z t).1 i) ^ 2) = ‖(z t).1‖ ^ 2 := by
      have hn : ‖u.repr (z t).1‖ ^ 2 = ‖(z t).1‖ ^ 2 := by rw [u.repr.norm_map]
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hn
    have h2 : (∑ i : Fin d, (vb.repr (z t).2 i) ^ 2) = ‖(z t).2‖ ^ 2 := by
      have hn : ‖vb.repr (z t).2‖ ^ 2 = ‖(z t).2‖ ^ 2 := by rw [vb.repr.norm_map]
      simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hn
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, Finset.sum_add_distrib,
      h1, h2]
  have hz0_sq : ‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2 ≤ delta ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz0 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hz1_sq : ‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2 ≤ delta ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz1 2; rwa [Real.sq_sqrt (by positivity)] at this
  have hgeom_bound : ‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2 ≤ 32 * delta ^ 2 * (1 - r) ^ T := by
    rw [← hsum_norm T]
    calc (∑ i : Fin d, ‖(⟨u.repr (z T).1 i, vb.repr (z T).2 i⟩ : ℂ)‖ ^ 2)
        ≤ ∑ i : Fin d, 16 * (‖(⟨u.repr (z 1).1 i, vb.repr (z 1).2 i⟩ : ℂ)‖ ^ 2 +
            ‖(⟨u.repr (z 0).1 i, vb.repr (z 0).2 i⟩ : ℂ)‖ ^ 2) * (1 - r) ^ T :=
          Finset.sum_le_sum fun i _ ↦ hmode i
      _ = 16 * ((‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2) + (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2)) *
            (1 - r) ^ T := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_norm]
      _ ≤ 16 * (delta ^ 2 + delta ^ 2) * (1 - r) ^ T := by gcongr
      _ = 32 * delta ^ 2 * (1 - r) ^ T := by ring
  have hexp_bound : (1 - r) ^ T ≤ Real.exp (-((T : ℝ) * r)) := by
    calc (1 - r) ^ T ≤ (Real.exp (-r)) ^ T :=
          pow_le_pow_left₀ (sub_nonneg.mpr hr_le_one) (Real.one_sub_le_exp_neg r) T
      _ = Real.exp (-((T : ℝ) * r)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hTr_ge : 2 * Real.log (4 * Real.sqrt 2 * delta / eps) ≤ (T : ℝ) * r := by
    have hT_real := Nat.ceil_le.mp hT_ge
    have hkap_pos : 0 < lamMax / lamMin := div_pos hlamMax_pos hlamMin_pos
    dsimp [r]; rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]; linarith
  have hexp_le_eps : Real.exp (-((T : ℝ) * r)) ≤ eps ^ 2 / (32 * delta ^ 2) := by
    have harg : 0 < 4 * Real.sqrt 2 * delta / eps := by positivity
    calc Real.exp (-((T : ℝ) * r))
        ≤ Real.exp (-(2 * Real.log (4 * Real.sqrt 2 * delta / eps))) :=
          Real.exp_le_exp.mpr (neg_le_neg hTr_ge)
      _ = (Real.exp (Real.log (4 * Real.sqrt 2 * delta / eps)))⁻¹ ^ 2 := by
          rw [Real.exp_neg, two_mul, Real.exp_add, ← sq, inv_pow]
      _ = (4 * Real.sqrt 2 * delta / eps)⁻¹ ^ 2 := by rw [Real.exp_log harg]
      _ = eps ^ 2 / (32 * delta ^ 2) := by
          rw [inv_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hfinal_sq : ‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2 ≤ eps ^ 2 := by
    calc ‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2
        ≤ 32 * delta ^ 2 * (1 - r) ^ T := hgeom_bound
      _ ≤ 32 * delta ^ 2 * Real.exp (-((T : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ ≤ 32 * delta ^ 2 * (eps ^ 2 / (32 * delta ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_le_eps (by positivity)
      _ = eps ^ 2 := by field_simp [ne_of_gt hdelta]
  exact Real.sqrt_le_iff.mpr ⟨heps.le, hfinal_sq⟩

/-- Exact-eigenvalue instantiation of `omd_bilinear_convergence` using `minEigAAT A hd` and
`maxEigAAT A hd`. -/
theorem omd_bilinear_convergence_exact {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) {delta eps eta : ℝ}
    (heta : eta = 1 / (2 * Real.sqrt (2 * maxEigAAT A hd)))
    (hdelta : 0 < delta) (heps : 0 < eps)
    {z : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ≥ 1, z (t + 1) = omdStep A eta (z (t - 1)) (z t))
    (hz0 : Real.sqrt (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2) ≤ delta)
    (hz1 : Real.sqrt (‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2) ≤ delta)
    {T : ℕ}
    (hT_ge : Nat.ceil (16 * (maxEigAAT A hd / minEigAAT A hd) *
      Real.log (4 * Real.sqrt 2 * delta / eps)) ≤ T) :
    Real.sqrt (‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2) ≤ eps :=
  omd_bilinear_convergence A hA hd (minEigAAT_pos A hA hd) (minEigAAT_le_maxEigAAT A hd)
    (fun i ↦ ⟨minEigAAT_le_eigenvalues A hd i, eigenvalues_le_maxEigAAT A hd i⟩)
    heta hdelta heps hz hz0 hz1 hT_ge

/-- Corollary of `omd_bilinear_convergence` in the product (`\ell_\infty`) norm `‖z T‖`. -/
theorem omd_bilinear_convergence_prodNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) {lamMin lamMax delta eps eta : ℝ}
    (hlamMin_pos : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (heig_bounds : ∀ i : Fin d,
      lamMin ≤ (isHermitian_mul_transpose_self A).eigenvalues i ∧
        (isHermitian_mul_transpose_self A).eigenvalues i ≤ lamMax)
    (heta : eta = 1 / (2 * Real.sqrt (2 * lamMax))) (hdelta : 0 < delta) (heps : 0 < eps)
    {z : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ≥ 1, z (t + 1) = omdStep A eta (z (t - 1)) (z t))
    (hz0 : Real.sqrt (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2) ≤ delta)
    (hz1 : Real.sqrt (‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2) ≤ delta) {T : ℕ}
    (hT_ge : Nat.ceil (16 * (lamMax / lamMin) * Real.log (4 * Real.sqrt 2 * delta / eps)) ≤ T) :
    ‖z T‖ ≤ eps := by
  have heucl := omd_bilinear_convergence A hA hd hlamMin_pos hlam_le heig_bounds heta hdelta heps
    hz hz0 hz1 hT_ge
  have hprod_le : ‖z T‖ ≤ Real.sqrt (‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2) := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩
  exact le_trans hprod_le heucl

/-! ### Case 1 reduction of bilinear ACG to OMD -/

/-- When `\neg(t % k = 0 \wedge \mathrm{useComposite})`, `\alpha = 2\eta`, `\beta = \eta`,
`g_1(w) = A w^2`, and `g_2(w) = A^T w^1`, one step of `acgBilinearStep` coincides identically with
`omdStep A \eta w_{\mathrm{prev}} w_{\mathrm{curr}}`. -/
theorem acgBilinearStep_case1_eq_omdStep {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (alpha beta beta₁ beta₂ eta : ℝ) (useComposite : Prop)
    (wPrev wCurr wBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcase : ¬(t % k = 0 ∧ useComposite)) (halpha : alpha = 2 * eta) (hbeta : beta = eta)
    (hg₁ : ∀ w, g₁ w = Matrix.toEuclideanLin A w.2)
    (hg₂ : ∀ w, g₂ w = Matrix.toEuclideanLin Aᵀ w.1) :
    acgBilinearStep g₁ g₂ k alpha beta beta₁ beta₂ useComposite wPrev wCurr wBar t =
      omdStep A eta wPrev wCurr := by
  rw [acgBilinearStep_def]
  split_ifs
  rw [omdStep_def, halpha, hbeta, hg₁, hg₁, hg₂, hg₂]

/-- Specialization of `acgBilinearStep_case1_eq_omdStep` to the player gradients of
`bilinearZeroSumLoss A`. -/
theorem acgBilinearStep_case1_bilinearZeroSumLoss_eq_omdStep {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (alpha beta beta₁ beta₂ eta : ℝ)
    (useComposite : Prop)
    (wPrev wCurr wBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcase : ¬(t % k = 0 ∧ useComposite)) (halpha : alpha = 2 * eta) (hbeta : beta = eta) :
    acgBilinearStep
      (fun w ↦ gradient (fun u ↦ bilinearZeroSumLoss A 0 ![u, w.2]) w.1)
      (fun w ↦ gradient (fun v ↦ -bilinearZeroSumLoss A 1 ![w.1, v]) w.2)
      k alpha beta beta₁ beta₂ useComposite wPrev wCurr wBar t =
      omdStep A eta wPrev wCurr := by
  refine acgBilinearStep_case1_eq_omdStep A _ _ k alpha beta beta₁ beta₂ eta useComposite
    wPrev wCurr wBar t hcase halpha hbeta ?_ ?_
  · intro w; have hfn : (fun u ↦ bilinearZeroSumLoss A 0 ![u, w.2]) = fun u ↦
      bilinearPayoff A u w.2 := by ext u; simp [bilinearZeroSumLoss_def]
    rw [hfn, gradient_bilinearPayoff_left]
  · intro w; have hfn : (fun v ↦ -bilinearZeroSumLoss A 1 ![w.1, v]) = fun v ↦
      bilinearPayoff A w.1 v := by ext v; simp [bilinearZeroSumLoss_def]
    rw [hfn, gradient_bilinearPayoff_right]

/-- Specialization of `acgBilinearStep_case1_eq_omdStep` using the simultaneous gradient of
`bilinearMultiPlayerGame A`. -/
theorem acgBilinearStep_case1_simultaneousGrad_eq_omdStep {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) (alpha beta beta₁ beta₂ eta : ℝ)
    (useComposite : Prop)
    (wPrev wCurr wBar : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (hcase : ¬(t % k = 0 ∧ useComposite)) (halpha : alpha = 2 * eta) (hbeta : beta = eta) :
    acgBilinearStep
      (fun w ↦ simultaneousGrad (bilinearMultiPlayerGame A) ![w.1, w.2] 0)
      (fun w ↦ -simultaneousGrad (bilinearMultiPlayerGame A) ![w.1, w.2] 1)
      k alpha beta beta₁ beta₂ useComposite wPrev wCurr wBar t =
      omdStep A eta wPrev wCurr := by
  refine acgBilinearStep_case1_eq_omdStep A _ _ k alpha beta beta₁ beta₂ eta useComposite
    wPrev wCurr wBar t hcase halpha hbeta ?_ ?_
  · intro w
    have h0 := congrFun (simultaneousGrad_bilinearMultiPlayerGame A ![w.1, w.2]) 0
    simp only [↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    exact h0
  · intro w
    have h1 := congrArg Neg.neg
      (congrFun (simultaneousGrad_bilinearMultiPlayerGame A ![w.1, w.2]) 1)
    simp only [one_ne_zero, ↓reduceIte, Matrix.cons_val_zero] at h1
    exact h1.trans (neg_neg _)

/-- Case 1 convergence bound for a full trajectory of `acgBilinearStep` on the zero-sum bilinear
game `bilinearZeroSumLoss A` when `¬(t % k = 0 ∧ useComposite t)` and
`(\alpha, \beta) = (2\eta, \eta)`. -/
theorem acg_bilinear_case1_convergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A) (hd : 0 < d) {lamMin lamMax delta eps eta : ℝ}
    (hlamMin_pos : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (heig_bounds : ∀ i : Fin d,
      lamMin ≤ (isHermitian_mul_transpose_self A).eigenvalues i ∧
        (isHermitian_mul_transpose_self A).eigenvalues i ≤ lamMax)
    (heta : eta = 1 / (2 * Real.sqrt (2 * lamMax))) (hdelta : 0 < delta) (heps : 0 < eps)
    (k : ℕ) (beta₁ beta₂ : ℝ) (useComposite : ℕ → Prop)
    {z wBar : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ≥ 1, z (t + 1) = acgBilinearStep
      (fun w ↦ gradient (fun u ↦ bilinearZeroSumLoss A 0 ![u, w.2]) w.1)
      (fun w ↦ gradient (fun v ↦ -bilinearZeroSumLoss A 1 ![w.1, v]) w.2)
      k (2 * eta) eta beta₁ beta₂ (useComposite t) (z (t - 1)) (z t) (wBar t) t)
    (hcase : ∀ t ≥ 1, ¬(t % k = 0 ∧ useComposite t))
    (hz0 : Real.sqrt (‖(z 0).1‖ ^ 2 + ‖(z 0).2‖ ^ 2) ≤ delta)
    (hz1 : Real.sqrt (‖(z 1).1‖ ^ 2 + ‖(z 1).2‖ ^ 2) ≤ delta) {T : ℕ}
    (hT_ge : Nat.ceil (16 * (lamMax / lamMin) * Real.log (4 * Real.sqrt 2 * delta / eps)) ≤ T) :
    Real.sqrt (‖(z T).1‖ ^ 2 + ‖(z T).2‖ ^ 2) ≤ eps := by
  have hz_omd : ∀ t ≥ 1, z (t + 1) = omdStep A eta (z (t - 1)) (z t) := fun t ht ↦ by
    rw [hz t ht]
    exact acgBilinearStep_case1_bilinearZeroSumLoss_eq_omdStep A k (2 * eta) eta beta₁ beta₂ eta
      (useComposite t) (z (t - 1)) (z t) (wBar t) t (hcase t ht) rfl rfl
  exact omd_bilinear_convergence A hA hd hlamMin_pos hlam_le heig_bounds heta hdelta heps
    hz_omd hz0 hz1 hT_ge

/-- Case 1 convergence bound for `acgBilinearStep` on the affine bilinear game
`affineBilinearPayoff A B C` around an equilibrium `(thetaStar, phiStar)` satisfying
`A \phi^* + B = 0` and `A^T \theta^* + C = 0`. -/
theorem acg_affine_bilinear_case1_convergence {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B C thetaStar phiStar : EuclideanSpace ℝ (Fin d))
    (h1 : Matrix.toEuclideanLin A phiStar + B = 0)
    (h2 : Matrix.toEuclideanLin Aᵀ thetaStar + C = 0)
    (hA : IsUnit A) (hd : 0 < d) {lamMin lamMax delta eps eta : ℝ}
    (hlamMin_pos : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (heig_bounds : ∀ i : Fin d,
      lamMin ≤ (isHermitian_mul_transpose_self A).eigenvalues i ∧
        (isHermitian_mul_transpose_self A).eigenvalues i ≤ lamMax)
    (heta : eta = 1 / (2 * Real.sqrt (2 * lamMax))) (hdelta : 0 < delta) (heps : 0 < eps)
    (k : ℕ) (beta₁ beta₂ : ℝ) (useComposite : ℕ → Prop)
    {z wBar : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hz : ∀ t ≥ 1, z (t + 1) = acgBilinearStep
      (fun w ↦ gradient (fun u ↦ affineBilinearPayoff A B C u w.2) w.1)
      (fun w ↦ gradient (fun v ↦ affineBilinearPayoff A B C w.1 v) w.2)
      k (2 * eta) eta beta₁ beta₂ (useComposite t) (z (t - 1)) (z t) (wBar t) t)
    (hcase : ∀ t ≥ 1, ¬(t % k = 0 ∧ useComposite t))
    (hz0 : Real.sqrt (‖(z 0).1 - thetaStar‖ ^ 2 + ‖(z 0).2 - phiStar‖ ^ 2) ≤ delta)
    (hz1 : Real.sqrt (‖(z 1).1 - thetaStar‖ ^ 2 + ‖(z 1).2 - phiStar‖ ^ 2) ≤ delta) {T : ℕ}
    (hT_ge : Nat.ceil (16 * (lamMax / lamMin) * Real.log (4 * Real.sqrt 2 * delta / eps)) ≤ T) :
    Real.sqrt (‖(z T).1 - thetaStar‖ ^ 2 + ‖(z T).2 - phiStar‖ ^ 2) ≤ eps ∧
      affineBilinearPayoff A B C (z T).1 (z T).2 -
        affineBilinearPayoff A B C thetaStar phiStar =
        bilinearPayoff A ((z T).1 - thetaStar) ((z T).2 - phiStar) := by
  have hB : B = -Matrix.toEuclideanLin A phiStar := eq_neg_of_add_eq_zero_right h1
  have hC : C = -Matrix.toEuclideanLin Aᵀ thetaStar := eq_neg_of_add_eq_zero_right h2
  have hg₁ : ∀ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      gradient (fun u ↦ affineBilinearPayoff A B C u w.2) w.1 =
        Matrix.toEuclideanLin A (w.2 - phiStar) := by
    intro w
    let v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin A (w.2 - phiStar)
    have hfn : (fun u ↦ affineBilinearPayoff A B C u w.2) =
        fun u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v u + ⟪C, w.2⟫ := by
      ext u
      rw [affineBilinearPayoff_def, bilinearPayoff_def, InnerProductSpace.toDual_apply_apply]
      rw [hB, inner_neg_right]
      dsimp only [v]
      rw [map_sub, inner_sub_left]
      have hc1 : ⟪Matrix.toEuclideanLin A w.2, u⟫ = ⟪u, Matrix.toEuclideanLin A w.2⟫ :=
        real_inner_comm _ _
      have hc2 : ⟪Matrix.toEuclideanLin A phiStar, u⟫ = ⟪u, Matrix.toEuclideanLin A phiStar⟫ :=
        real_inner_comm _ _
      rw [hc1, hc2]
      ring
    have hd_fn : HasFDerivAt
        (fun u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v u + ⟪C, w.2⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) w.1 :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt
        (x := w.1)).add_const ⟪C, w.2⟫
    rw [hfn, hd_fn.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hg₂ : ∀ w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      gradient (fun v ↦ affineBilinearPayoff A B C w.1 v) w.2 =
        Matrix.toEuclideanLin Aᵀ (w.1 - thetaStar) := by
    intro w
    let v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin Aᵀ (w.1 - thetaStar)
    have hfn : (fun s ↦ affineBilinearPayoff A B C w.1 s) =
        fun s ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v s + ⟪w.1, B⟫ := by
      ext s
      rw [affineBilinearPayoff_def, bilinearPayoff_def, InnerProductSpace.toDual_apply_apply]
      rw [← inner_toEuclideanLin_transpose, hC, inner_neg_left]
      dsimp only [v]
      rw [map_sub, inner_sub_left]
      ring
    have hd_fn : HasFDerivAt
        (fun s ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v s + ⟪w.1, B⟫)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v) w.2 :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).hasFDerivAt
        (x := w.2)).add_const ⟪w.1, B⟫
    rw [hfn, hd_fn.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  let zc : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ((z t).1 - thetaStar, (z t).2 - phiStar)
  have hzc : ∀ t ≥ 1, zc (t + 1) = omdStep A eta (zc (t - 1)) (zc t) := by
    intro t ht
    have hstep := hz t ht
    rw [acgBilinearStep_def] at hstep
    split_ifs at hstep
    · exact absurd ‹_› (hcase t ht)
    · rw [hg₁, hg₁, hg₂, hg₂] at hstep
      ext i
      · have h1st := congrArg (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            p.1.ofLp i) hstep
        simp only [zc, omdStep_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_sub] at h1st ⊢
        linarith
      · have h2nd := congrArg (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            p.2.ofLp i) hstep
        simp only [zc, omdStep_def, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_add, Pi.add_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_sub] at h2nd ⊢
        linarith
  refine ⟨omd_bilinear_convergence A hA hd hlamMin_pos hlam_le heig_bounds heta hdelta heps
    hzc hz0 hz1 hT_ge, ?_⟩
  exact affineBilinearPayoff_sub_equilibrium A B C (z T).1 (z T).2 thetaStar phiStar h1 h2

end

end Papers.arxiv_2111_05508
