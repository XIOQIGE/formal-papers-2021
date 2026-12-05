module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2112_12120.FrozenEigenvalues

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Refutation of General-Dimension Theorem 3 and Corollaries 2–3 (`n = 2`)

Constructs the smooth rational `2 × 2` prescribed-time attractive LTV system
`thm3CounterexampleMatrix` and proves, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), that **Theorem 3** (`root.tex:256-263`), **Corollary 2**
(`root.tex:283-294`), and **Corollary 3** (`root.tex:296-307`)
of Amir Shakouri (`arXiv:2112.12120v1`) fail in general dimension `n ≥ 2`, while verifying
standing-hypothesis non-vacuity on `Fin 2`.

## Main declarations

* `Papers.arxiv_2112_12120.thm3CounterexampleMatrix`, `thm3CounterexampleMatrix_def`,
  `thm3CounterexampleMatrix_apply`, `continuousOn_thm3CounterexampleMatrix`,
  `contDiffOn_thm3CounterexampleMatrix`, `hasEntryAbsLimitsAt_thm3CounterexampleMatrix`,
  `isPTAAt_thm3CounterexampleMatrix`, `isPrescribedTimeAttractive_thm3CounterexampleMatrix`.
* `Papers.arxiv_2112_12120.det_thm3CounterexampleMatrix`, `det_thm3CounterexampleMatrix_neg`,
  `not_isHurwitzStable_thm3CounterexampleMatrix`, `spectralAbscissa_thm3CounterexampleMatrix_pos`,
  `exists_counterexample_thm3_fin_two`, `exists_theorem3_hypotheses_inhabited`,
  `disproof_theorem3`, `disproof_theorem3_continuousOn`, `disproof_theorem3_uniform`.
* `Papers.arxiv_2112_12120.exists_counterexample_corollary2`, `disproof_corollary2`,
  `disproof_corollary2_uniform`, `exists_bound_controlInput_thm3CounterexampleMatrix`,
  `exists_counterexample_corollary3`, `disproof_corollary3`, `disproof_corollary3_uniform`,
  `exists_corollary2_and_3_hypotheses_inhabited`.
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Function Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

/-! ### Counterexample Matrix, Smoothness, Entry Limits, and Fundamental Solution -/

section CounterexampleMatrix

/-- Smooth rational `2 × 2` LTV counterexample matrix
`![![2 / (τ - t), -3 / (τ - t) ^ 3], ![4 * (τ - t), -7 / (τ - t)]]` refuting Theorem 3,
Corollary 2, and Corollary 3 of `arXiv:2112.12120v1` in dimension `n = 2`. -/
noncomputable def thm3CounterexampleMatrix (t τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2 / (τ - t)
    | 0, 1 => -3 / (τ - t) ^ 3
    | 1, 0 => 4 * (τ - t)
    | 1, 1 => -7 / (τ - t)

/-- Definitional `!![...]` form of `thm3CounterexampleMatrix`. -/
theorem thm3CounterexampleMatrix_def (t τ : ℝ) :
    thm3CounterexampleMatrix t τ =
      !![2 / (τ - t), -3 / (τ - t) ^ 3; 4 * (τ - t), -7 / (τ - t)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise evaluation of `thm3CounterexampleMatrix`. -/
@[simp, grind =]
theorem thm3CounterexampleMatrix_apply (t τ : ℝ) (i j : Fin 2) :
    thm3CounterexampleMatrix t τ i j =
      match i, j with
      | 0, 0 => 2 / (τ - t)
      | 0, 1 => -3 / (τ - t) ^ 3
      | 1, 0 => 4 * (τ - t)
      | 1, 1 => -7 / (τ - t) := by rfl

/-- Smoothness (`C^∞`) of `t ↦ thm3CounterexampleMatrix t τ` on `[0, τ)`. -/
theorem contDiffOn_thm3CounterexampleMatrix (τ : ℝ) :
    ContDiffOn ℝ ⊤ (fun t ↦ thm3CounterexampleMatrix t τ) (Ico 0 τ) := by
  have hsub : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ τ - t) (Ico 0 τ) := contDiffOn_const.sub contDiffOn_id
  have hne : ∀ t ∈ Ico 0 τ, τ - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  have hdecomp : (fun t ↦ thm3CounterexampleMatrix t τ) =
      fun t ↦ (2 / (τ - t)) • !![(1 : ℝ), 0; 0, 0] +
        (-3 / (τ - t) ^ 3) • !![(0 : ℝ), 1; 0, 0] +
        (4 * (τ - t)) • !![(0 : ℝ), 0; 1, 0] +
        (-7 / (τ - t)) • !![(0 : ℝ), 0; 0, 1] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdecomp]
  exact ((((contDiffOn_const.div hsub hne).smul contDiffOn_const).add
    ((contDiffOn_const.div (hsub.pow 3) fun t ht ↦ pow_ne_zero 3 (hne t ht)).smul
      contDiffOn_const)).add
    ((contDiffOn_const.mul hsub).smul contDiffOn_const)).add
    ((contDiffOn_const.div hsub hne).smul contDiffOn_const)

/-- Continuity of `t ↦ thm3CounterexampleMatrix t τ` on `[0, τ)`. -/
theorem continuousOn_thm3CounterexampleMatrix (τ : ℝ) :
    ContinuousOn (fun t ↦ thm3CounterexampleMatrix t τ) (Ico 0 τ) :=
  (contDiffOn_thm3CounterexampleMatrix τ).continuousOn

private lemma tendsto_sub_nhdsLT (τ : ℝ) : Tendsto (fun t : ℝ ↦ τ - t) (𝓝[<] τ) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((tendsto_const_nhds (x := τ)).sub (tendsto_id (x := 𝓝 τ))).mono_left
          nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (ht : _ < τ) ↦ sub_pos.mpr ht⟩

private lemma tendsto_const_mul_inv_pow_sub_atTop {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0)
    (τ : ℝ) : Tendsto (fun t : ℝ ↦ c * ((τ - t) ^ k)⁻¹) (𝓝[<] τ) atTop := by
  have h0 : Tendsto (fun t : ℝ ↦ (τ - t) ^ k) (𝓝[<] τ) (𝓝 (0 : ℝ)) := by
    have h1 := ((tendsto_sub_nhdsLT τ).mono_right nhdsWithin_le_nhds).pow k
    rwa [zero_pow hk] at h1
  have hpow : Tendsto (fun t : ℝ ↦ (τ - t) ^ k) (𝓝[<] τ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,
      eventually_nhdsWithin_of_forall fun _ (ht : _ < τ) ↦ pow_pos (sub_pos.mpr ht) k⟩
  exact Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hpow)

/-- Every entry magnitude `|(thm3CounterexampleMatrix t τ) i j|` converges in `[0, ∞]` as
`t → τ⁻`. -/
theorem hasEntryAbsLimitsAt_thm3CounterexampleMatrix (τ : ℝ) :
    HasEntryAbsLimitsAt thm3CounterexampleMatrix τ := by
  rw [hasEntryAbsLimitsAt_iff]; intro i j; fin_cases i <;> fin_cases j
  · refine Or.inr ((tendsto_const_mul_inv_pow_sub_atTop (k := 1) (by norm_num : (0 : ℝ) < 2)
      (by decide) τ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp [abs_of_pos (sub_pos.mpr ht), div_eq_mul_inv]
  · refine Or.inr ((tendsto_const_mul_inv_pow_sub_atTop (k := 3) (by norm_num : (0 : ℝ) < 3)
      (by decide) τ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp [abs_neg, abs_of_pos (pow_pos (sub_pos.mpr ht) 3), div_eq_mul_inv]
  · refine Or.inl ⟨0, ?_⟩
    have hlim := (((tendsto_const_nhds (x := τ)).sub (tendsto_id (x := 𝓝 τ))).const_mul 4).abs
    rw [sub_self, mul_zero, abs_zero] at hlim; simpa using hlim.mono_left nhdsWithin_le_nhds
  · refine Or.inr ((tendsto_const_mul_inv_pow_sub_atTop (k := 1) (by norm_num : (0 : ℝ) < 7)
      (by decide) τ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp [abs_neg, abs_of_pos (sub_pos.mpr ht), div_eq_mul_inv]

private noncomputable def thm3FundMat (t τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![τ - t, (3 / 4) * (τ - t) ^ 2; (τ - t) ^ 3, (τ - t) ^ 4]

private noncomputable def thm3InvFundMat (t τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 / (τ - t), -3 / (τ - t) ^ 3; -4 / (τ - t) ^ 2, 4 / (τ - t) ^ 4]

private lemma thm3FundMat_mul_inv {t τ : ℝ} (ht : t ≠ τ) :
    thm3FundMat t τ * thm3InvFundMat t τ = 1 := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [thm3FundMat, thm3InvFundMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private lemma thm3InvFundMat_mul {t τ : ℝ} (ht : t ≠ τ) :
    thm3InvFundMat t τ * thm3FundMat t τ = 1 := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [thm3FundMat, thm3InvFundMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

private lemma thm3CounterexampleMatrix_mul_fundMat {t τ : ℝ} (ht : t ≠ τ) :
    thm3CounterexampleMatrix t τ * thm3FundMat t τ =
      !![-1, -(3 / 2) * (τ - t); -3 * (τ - t) ^ 2, -4 * (τ - t) ^ 3] := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [thm3CounterexampleMatrix, thm3FundMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private lemma thm3InvFundMat_mul_matrix {t τ : ℝ} (ht : t ≠ τ) :
    thm3InvFundMat t τ * thm3CounterexampleMatrix t τ =
      !![-4 / (τ - t) ^ 2, 9 / (τ - t) ^ 4; 8 / (τ - t) ^ 3, -16 / (τ - t) ^ 5] := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [thm3CounterexampleMatrix, thm3InvFundMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

private lemma hasDerivAt_thm3FundMat {t τ : ℝ} (ht : t ≠ τ) :
    HasDerivAt (fun r ↦ thm3FundMat r τ) (thm3CounterexampleMatrix t τ * thm3FundMat t τ) t := by
  rw [thm3CounterexampleMatrix_mul_fundMat ht]
  have hd_u : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) t := by simpa using (hasDerivAt_id' t).const_sub τ
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_; fin_cases i <;> fin_cases j
  · exact hd_u.congr_deriv (by simp)
  · exact ((hd_u.pow 2).const_mul (3 / 4 : ℝ)).congr_deriv (by simp; ring)
  · exact (hd_u.pow 3).congr_deriv (by simp)
  · exact (hd_u.pow 4).congr_deriv (by simp)

private lemma hasDerivAt_thm3InvFundMat {t τ : ℝ} (ht : t ≠ τ) :
    HasDerivAt (fun r ↦ thm3InvFundMat r τ)
      (-(thm3InvFundMat t τ * thm3CounterexampleMatrix t τ)) t := by
  rw [thm3InvFundMat_mul_matrix ht]
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.symm
  have hd_u : HasDerivAt (fun r : ℝ ↦ τ - r) (-1) t := by simpa using (hasDerivAt_id' t).const_sub τ
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_; fin_cases i <;> fin_cases j
  · refine ((hd_u.inv hu).const_mul 4).congr_deriv ?_; simp; field_simp
  · refine (((hd_u.pow 3).inv (pow_ne_zero 3 hu)).const_mul (-3)).congr_deriv ?_
    simp; field_simp; ring
  · refine (((hd_u.pow 2).inv (pow_ne_zero 2 hu)).const_mul (-4)).congr_deriv ?_
    simp; field_simp; ring
  · refine (((hd_u.pow 4).inv (pow_ne_zero 4 hu)).const_mul 4).congr_deriv ?_
    simp; field_simp; ring

private lemma isLTVSolutionOn_thm3FundMat_mulVec (τ : ℝ) (c : Fin 2 → ℝ) :
    IsLTVSolutionOn thm3CounterexampleMatrix τ (fun t ↦ thm3FundMat t τ *ᵥ c) := by
  rw [isLTVSolutionOn_iff]; intro t ht
  let mvCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun M ↦ M *ᵥ c, map_add' := fun M N ↦ Matrix.add_mulVec M N c,
      map_smul' := fun a M ↦ Matrix.smul_mulVec a M c,
      cont := continuous_id.matrix_mulVec continuous_const }
  refine (mvCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_thm3FundMat ht.2.ne)).hasDerivWithinAt.congr_deriv ?_
  change (thm3CounterexampleMatrix t τ * thm3FundMat t τ) *ᵥ c =
    thm3CounterexampleMatrix t τ *ᵥ (thm3FundMat t τ *ᵥ c)
  rw [Matrix.mulVec_mulVec]

private lemma eq_thm3FundMat_mulVec_of_isLTVSolutionOn {τ : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsLTVSolutionOn thm3CounterexampleMatrix τ x) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    x t = thm3FundMat t τ *ᵥ (thm3InvFundMat 0 τ *ᵥ x 0) := by
  rw [isLTVSolutionOn_iff] at hx
  let c : ℝ → Fin 2 → ℝ := fun r ↦ thm3InvFundMat r τ *ᵥ x r
  have hc_deriv : ∀ r ∈ Ico 0 τ, HasDerivWithinAt c 0 (Ico 0 τ) r := fun r hr ↦ by
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin 2, thm3InvFundMat s τ i j * x s j)
        (∑ j : Fin 2, ((-(thm3InvFundMat r τ * thm3CounterexampleMatrix r τ)) i j * x r j +
          thm3InvFundMat r τ i j * (thm3CounterexampleMatrix r τ *ᵥ x r) j)) (Ico 0 τ) r :=
      HasDerivWithinAt.fun_sum fun j _ ↦
        (((hasDerivAt_pi.mp ((hasDerivAt_pi.mp
          (hasDerivAt_thm3InvFundMat hr.2.ne)) i)) j).hasDerivWithinAt).mul
          ((hasDerivWithinAt_pi.mp (hx r hr)) j)
    have hfun : (fun s ↦ ∑ j : Fin 2, thm3InvFundMat s τ i j * x s j) = fun s ↦ c s i := by
      ext s; simp [c, Matrix.mulVec, dotProduct]
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hc_const : c t = c 0 := by
    refine (convex_Ico (0 : ℝ) τ).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hc_deriv r hr).differentiableWithinAt) (fun r hr ↦ ?_) ht ⟨le_rfl,
        ht.1.trans_lt ht.2⟩
    have hfd := (hc_deriv r hr).hasFDerivWithinAt
    rw [hfd.fderivWithin ((uniqueDiffOn_Ico (0 : ℝ) τ) r hr)]; simp
  calc x t = (thm3FundMat t τ * thm3InvFundMat t τ) *ᵥ x t := by
        rw [thm3FundMat_mul_inv ht.2.ne, Matrix.one_mulVec]
    _ = thm3FundMat t τ *ᵥ c t := by dsimp [c]; rw [Matrix.mulVec_mulVec]
    _ = thm3FundMat t τ *ᵥ (thm3InvFundMat 0 τ *ᵥ x 0) := by rw [hc_const]

/-- `thm3CounterexampleMatrix` is prescribed-time attractive at every `τ > 0`. -/
theorem isPTAAt_thm3CounterexampleMatrix {τ : ℝ} (hτ : 0 < τ) :
    IsPTAAt thm3CounterexampleMatrix τ := by
  rw [isPTAAt_iff]; refine ⟨hτ, fun x hx ↦ ?_⟩
  let c₀ : Fin 2 → ℝ := thm3InvFundMat 0 τ *ᵥ x 0
  have hΦ_zero : Tendsto (fun t : ℝ ↦ thm3FundMat t τ *ᵥ c₀) (𝓝[<] τ) (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have hsub : Tendsto (fun t : ℝ ↦ τ - t) (𝓝[<] τ) (𝓝 0) :=
      (tendsto_sub_nhdsLT τ).mono_right nhdsWithin_le_nhds
    fin_cases i
    · simpa [thm3FundMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        (hsub.mul_const (c₀ 0)).add (((hsub.pow 2).const_mul (3 / 4 : ℝ)).mul_const (c₀ 1))
    · simpa [thm3FundMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        ((hsub.pow 3).mul_const (c₀ 0)).add ((hsub.pow 4).mul_const (c₀ 1))
  have hnorm_zero : Tendsto (fun t : ℝ ↦ ‖WithLp.toLp 2 (thm3FundMat t τ *ᵥ c₀)‖) (𝓝[<] τ) (𝓝 0)
    := by
    rw [← show ‖WithLp.toLp 2 (0 : Fin 2 → ℝ)‖ = 0 by simp]
    exact (continuous_norm.comp (PiLp.continuous_toLp 2 _)).tendsto 0 |>.comp hΦ_zero
  refine hnorm_zero.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht using by
    rw [eq_thm3FundMat_mulVec_of_isLTVSolutionOn hx ht]

/-- `thm3CounterexampleMatrix` is globally uniformly prescribed-time attractive. -/
theorem isPrescribedTimeAttractive_thm3CounterexampleMatrix :
    IsPrescribedTimeAttractive thm3CounterexampleMatrix := by
  rw [isPrescribedTimeAttractive_iff]
  exact fun _ hτ ↦ isPTAAt_thm3CounterexampleMatrix hτ

end CounterexampleMatrix

/-! ### Spectral Instability and Refutation of Theorem 3 (`n = 2`) -/

section Theorem3Refutation

/-- At every `t < τ`, `det (thm3CounterexampleMatrix t τ) = -2 / (τ - t) ^ 2`. -/
theorem det_thm3CounterexampleMatrix {t τ : ℝ} (ht : t < τ) :
    (thm3CounterexampleMatrix t τ).det = -2 / (τ - t) ^ 2 := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  rw [Matrix.det_fin_two]
  simp only [thm3CounterexampleMatrix_apply]
  field_simp; ring

/-- At every `t < τ`, `det (thm3CounterexampleMatrix t τ) < 0`. -/
theorem det_thm3CounterexampleMatrix_neg {t τ : ℝ} (ht : t < τ) :
    (thm3CounterexampleMatrix t τ).det < 0 := by
  rw [det_thm3CounterexampleMatrix ht, neg_div]
  exact neg_neg_of_pos (div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr ht)))

private noncomputable def thm3PosEig (t τ : ℝ) : ℝ := (Real.sqrt 33 - 5) / (2 * (τ - t))

private lemma sqrt_33_gt_five : (5 : ℝ) < Real.sqrt 33 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma thm3PosEig_pos {t τ : ℝ} (ht : t < τ) : 0 < thm3PosEig t τ :=
  div_pos (sub_pos.mpr sqrt_33_gt_five) (mul_pos (by norm_num) (sub_pos.mpr ht))

private lemma aeval_thm3PosEig_charpoly {t τ : ℝ} (ht : t < τ) :
    aeval (thm3PosEig t τ : ℂ) (thm3CounterexampleMatrix t τ).charpoly = 0 := by
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hreal : aeval (thm3PosEig t τ) (thm3CounterexampleMatrix t τ).charpoly = 0 := by
    rw [Matrix.charpoly_fin_two]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Matrix.trace_fin_two,
      thm3CounterexampleMatrix_apply, det_thm3CounterexampleMatrix ht, thm3PosEig]
    have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    field_simp; ring_nf; rw [hsq]; ring
  have hmap : aeval (thm3PosEig t τ : ℂ) (thm3CounterexampleMatrix t τ).charpoly =
      algebraMap ℝ ℂ (aeval (thm3PosEig t τ) (thm3CounterexampleMatrix t τ).charpoly) := by
    induction (thm3CounterexampleMatrix t τ).charpoly using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n a => simp [Complex.coe_algebraMap]
  rw [hmap, hreal, map_zero]

/-- At every `t < τ`, `(thm3CounterexampleMatrix t τ).spectralAbscissa > 0`. -/
theorem spectralAbscissa_thm3CounterexampleMatrix_pos {t τ : ℝ} (ht : t < τ) :
    0 < (thm3CounterexampleMatrix t τ).spectralAbscissa := by
  have hle := le_spectralAbscissa_of_aeval_charpoly_eq_zero (aeval_thm3PosEig_charpoly ht)
  rw [Complex.ofReal_re] at hle; exact (thm3PosEig_pos ht).trans_le hle

/-- At every `t < τ`, `thm3CounterexampleMatrix t τ` is not Hurwitz stable. -/
theorem not_isHurwitzStable_thm3CounterexampleMatrix {t τ : ℝ} (ht : t < τ) :
    ¬ (thm3CounterexampleMatrix t τ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, not_lt]
  exact (spectralAbscissa_thm3CounterexampleMatrix_pos ht).le

/-- Complete `n = 2` counterexample bundle to Theorem 3 (`root.tex:256-263`). -/
theorem exists_counterexample_thm3_fin_two :
    ∃ A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPrescribedTimeAttractive A ∧
      (∀ τ : ℝ, ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) ∧
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ)) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt A τ) ∧
      (∀ τ > 0, ∀ t ∈ Ico 0 τ,
        (A t τ).det < 0 ∧ 0 < (A t τ).spectralAbscissa ∧ ¬ (A t τ).IsHurwitzStable) :=
  ⟨thm3CounterexampleMatrix, isPrescribedTimeAttractive_thm3CounterexampleMatrix,
    continuousOn_thm3CounterexampleMatrix, fun τ _ ↦ contDiffOn_thm3CounterexampleMatrix τ,
    hasEntryAbsLimitsAt_thm3CounterexampleMatrix, fun _ _ _ ht ↦
      ⟨det_thm3CounterexampleMatrix_neg ht.2, spectralAbscissa_thm3CounterexampleMatrix_pos ht.2,
        not_isHurwitzStable_thm3CounterexampleMatrix ht.2⟩⟩

private noncomputable def negInvIdMat (t τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma negInvIdMat_eq_diagonal (t τ : ℝ) :
    negInvIdMat t τ = Matrix.diagonal fun _ : Fin 2 ↦ -1 / (τ - t) := by
  ext i j; by_cases hij : i = j <;> simp [negInvIdMat, hij]

private lemma contDiffOn_negInvIdMat (τ : ℝ) :
    ContDiffOn ℝ ⊤ (fun t ↦ negInvIdMat t τ) (Ico 0 τ) := by
  have hsub : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ τ - t) (Ico 0 τ) := contDiffOn_const.sub contDiffOn_id
  have hne : ∀ t ∈ Ico 0 τ, τ - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  exact (contDiffOn_const.div hsub hne).smul contDiffOn_const

private lemma isPrescribedTimeAttractive_negInvIdMat :
    IsPrescribedTimeAttractive negInvIdMat := by
  rw [isPrescribedTimeAttractive_iff]; intro τ hτ
  refine isPTAAt_of_tendsto_integral_lpLogNorm_atBot 2 hτ (contDiffOn_negInvIdMat τ).continuousOn ?_
  simp only [negInvIdMat_eq_diagonal, Matrix.lpLogNorm_diagonal, Finset.sup'_const]
  have hlim : Tendsto (fun t ↦ Real.log (τ - t) + (-Real.log τ)) (𝓝[<] τ) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsLT τ)).atBot_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht
  have hftc : ∫ s in (0 : ℝ)..t, (-1 / (τ - s)) = Real.log (τ - t) - Real.log τ := by
    have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ Real.log (τ - r)) (-1 / (τ - s)) s :=
      fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        exact (((hasDerivAt_id' s).const_sub τ).log
          (sub_ne_zero.mpr (hs.2.trans_lt ht.2).ne')).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s ↦ -1 / (τ - s)) MeasureTheory.volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ sub_ne_zero.mpr (hs.2.trans_lt ht.2).ne').integrableOn_Icc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero]
  rw [hftc]; ring

private lemma hasEntryAbsLimitsAt_negInvIdMat (τ : ℝ) : HasEntryAbsLimitsAt negInvIdMat τ := by
  rw [hasEntryAbsLimitsAt_iff]; intro i j; by_cases hij : i = j
  · subst hij; refine Or.inr ((tendsto_const_mul_inv_pow_sub_atTop (k := 1) zero_lt_one
      (by decide) τ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp [negInvIdMat, abs_neg, abs_of_pos (sub_pos.mpr ht), div_eq_mul_inv]
  · exact Or.inl ⟨0, by simp [negInvIdMat, hij]⟩

private lemma isHurwitzStable_negInvIdMat {t τ : ℝ} (ht : t < τ) :
    (negInvIdMat t τ).IsHurwitzStable := by
  rw [negInvIdMat_eq_diagonal, Matrix.isHurwitzStable_diagonal_iff]; intro _
  rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr ht))

/-- Standing-hypothesis non-vacuity witness on `Fin 2`: both `thm3CounterexampleMatrix` and
`-(1 / (τ - t)) I₂` satisfy all hypotheses of Theorem 3, while the conclusion holds for the
latter. -/
theorem exists_theorem3_hypotheses_inhabited :
    (IsPrescribedTimeAttractive thm3CounterexampleMatrix ∧
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ thm3CounterexampleMatrix t τ) (Ico 0 τ)) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt thm3CounterexampleMatrix τ)) ∧
    ∃ B : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPrescribedTimeAttractive B ∧
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ B t τ) (Ico 0 τ)) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt B τ) ∧
      (∀ τ > 0, ∃ ε ∈ Ioo 0 τ, ∀ t ∈ Ico (τ - ε) τ,
        (B t τ).spectralAbscissa < 0 ∧ (B t τ).IsHurwitzStable) := by
  refine ⟨⟨isPrescribedTimeAttractive_thm3CounterexampleMatrix,
      fun τ _ ↦ contDiffOn_thm3CounterexampleMatrix τ,
      hasEntryAbsLimitsAt_thm3CounterexampleMatrix⟩,
    negInvIdMat, isPrescribedTimeAttractive_negInvIdMat, fun τ _ ↦ contDiffOn_negInvIdMat τ,
    hasEntryAbsLimitsAt_negInvIdMat, fun τ hτ ↦ ⟨τ / 2, ⟨half_pos hτ, half_lt_self hτ⟩, ?_⟩⟩
  intro t ht
  have hH := isHurwitzStable_negInvIdMat ht.2
  exact ⟨(Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp hH, hH⟩

/-- Standard-Lean-axioms disproof of Theorem 3 (`root.tex:256-263`) for `C^∞`
systems on `Fin 2`. -/
theorem disproof_theorem3 :
    ¬ (∀ (A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ),
      0 < τ →
      ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ) →
      IsPTAAt A τ →
      HasEntryAbsLimitsAt A τ →
      ∃ ε > 0, ∀ t ∈ Ico (τ - ε) τ,
        (A t τ).spectralAbscissa < 0 ∧ (A t τ).IsHurwitzStable) := by
  intro h
  obtain ⟨ε, _, hstab⟩ := h thm3CounterexampleMatrix 1 zero_lt_one
    (contDiffOn_thm3CounterexampleMatrix 1) (isPTAAt_thm3CounterexampleMatrix zero_lt_one)
    (hasEntryAbsLimitsAt_thm3CounterexampleMatrix 1)
  have ht₀ : max 0 (1 - ε / 2) ∈ Ico (1 - ε) 1 :=
    ⟨(by linarith : 1 - ε ≤ 1 - ε / 2).trans (le_max_right 0 _), max_lt zero_lt_one (by linarith)⟩
  exact not_isHurwitzStable_thm3CounterexampleMatrix ht₀.2 (hstab _ ht₀).2

/-- Standard-Lean-axioms disproof of Theorem 3 with `ContinuousOn` regularity
on `Fin 2`. -/
theorem disproof_theorem3_continuousOn :
    ¬ (∀ (A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ),
      0 < τ →
      ContinuousOn (fun t ↦ A t τ) (Ico 0 τ) →
      IsPTAAt A τ →
      HasEntryAbsLimitsAt A τ →
      ∃ ε > 0, ∀ t ∈ Ico (τ - ε) τ,
        (A t τ).spectralAbscissa < 0 ∧ (A t τ).IsHurwitzStable) := fun h ↦
  disproof_theorem3 fun A τ hτ hC hPTA hlim ↦ h A τ hτ hC.continuousOn hPTA hlim

/-- Standard-Lean-axioms disproof of Theorem 3 (`root.tex:256-263`) under
global uniform prescribed-time attractivity (`IsPrescribedTimeAttractive`) and global-`τ`
regularity/entry-limit hypotheses on `Fin 2`. -/
theorem disproof_theorem3_uniform :
    ¬ (∀ A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPrescribedTimeAttractive A →
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ)) →
      (∀ τ : ℝ, HasEntryAbsLimitsAt A τ) →
      ∀ τ > 0, ∃ ε > 0, ∀ t ∈ Ico (τ - ε) τ,
        (A t τ).spectralAbscissa < 0 ∧ (A t τ).IsHurwitzStable) := by
  intro h
  obtain ⟨A, hPTA, _, hC, hlim, hbad⟩ := exists_counterexample_thm3_fin_two
  obtain ⟨ε, _, hstab⟩ := h A hPTA hC hlim 1 zero_lt_one
  have ht₀ : max 0 (1 - ε / 2) ∈ Ico (1 - ε) 1 :=
    ⟨(by linarith : 1 - ε ≤ 1 - ε / 2).trans (le_max_right 0 _), max_lt zero_lt_one (by linarith)⟩
  have hmem : max 0 (1 - ε / 2) ∈ Ico (0 : ℝ) 1 := ⟨le_max_left 0 _, ht₀.2⟩
  exact (hbad 1 zero_lt_one _ hmem).2.2 (hstab _ ht₀).2

end Theorem3Refutation

/-! ### Refutation of Corollary 2 (`n = 2`) -/

section Corollary2Refutation

private noncomputable def thm3RightEigvec (t_s τ : ℝ) : Fin 2 → ℝ :=
  ![6, (τ - t_s) ^ 2 * (9 - Real.sqrt 33)]

private lemma thm3RightEigvec_ne_zero (t_s τ : ℝ) : thm3RightEigvec t_s τ ≠ 0 := by
  intro h; have h0 := congrFun h 0; norm_num [thm3RightEigvec] at h0

private lemma thm3CounterexampleMatrix_mulVec_rightEigvec {t_s τ : ℝ} (ht_s : t_s < τ) :
    thm3CounterexampleMatrix t_s τ *ᵥ thm3RightEigvec t_s τ =
      thm3PosEig t_s τ • thm3RightEigvec t_s τ := by
  have hu : τ - t_s ≠ 0 := sub_ne_zero.mpr ht_s.ne'
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · dsimp [thm3CounterexampleMatrix, thm3RightEigvec, thm3PosEig]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp; ring
  · dsimp [thm3CounterexampleMatrix, thm3RightEigvec, thm3PosEig]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp; ring_nf; rw [hsq]; ring

private noncomputable def thm3LeftEigvec (t_s τ : ℝ) : Fin 2 → ℝ :=
  ![4 * (τ - t_s) ^ 2, (Real.sqrt 33 - 9) / 2]

private lemma thm3CounterexampleMatrix_transpose_mulVec_leftEigvec {t_s τ : ℝ} (ht_s : t_s < τ) :
    (thm3CounterexampleMatrix t_s τ)ᵀ *ᵥ thm3LeftEigvec t_s τ =
      thm3PosEig t_s τ • thm3LeftEigvec t_s τ := by
  have hu : τ - t_s ≠ 0 := sub_ne_zero.mpr ht_s.ne'
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · dsimp [thm3CounterexampleMatrix, thm3LeftEigvec, thm3PosEig]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp; ring
  · dsimp [thm3CounterexampleMatrix, thm3LeftEigvec, thm3PosEig]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp; ring_nf; rw [hsq]; ring

private lemma exists_rightEigvec_divergent_trajectory {τ σ t_s : ℝ} (hσ : 0 < σ)
    (ht_s : t_s ∈ Ico 0 τ) :
    let A := thm3CounterexampleMatrix; let μ := thm3PosEig t_s τ
    ∃ (v_σ : Fin 2 → ℝ) (x₀ : ℝ → Fin 2 → ℝ),
      IsLTVSolutionOn A τ x₀ ∧ x₀ t_s = v_σ ∧ ‖WithLp.toLp 2 v_σ‖ = σ ∧
      A t_s τ *ᵥ v_σ = μ • v_σ ∧
      (∀ t > t_s, switchedTrajectory A x₀ t_s τ t = Real.exp ((t - t_s) * μ) • v_σ) ∧
      σ < ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ τ)‖ ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖) atTop atTop := by
  intro A μ; let v := thm3RightEigvec t_s τ
  have hv_norm : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h ↦ thm3RightEigvec_ne_zero t_s τ (congrArg WithLp.ofLp h)
  let v_σ : Fin 2 → ℝ := (σ / ‖WithLp.toLp 2 v‖) • v
  have hvσ_norm : ‖WithLp.toLp 2 v_σ‖ = σ := by
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hσ hv_norm), div_mul_cancel₀ _ hv_norm.ne']
  have hvσ_eig : A t_s τ *ᵥ v_σ = μ • v_σ := by
    dsimp [v_σ, μ]; rw [Matrix.mulVec_smul, thm3CounterexampleMatrix_mulVec_rightEigvec ht_s.2,
      smul_smul, smul_smul, mul_comm]
  let x₀ : ℝ → Fin 2 → ℝ := fun t ↦ thm3FundMat t τ *ᵥ (thm3InvFundMat t_s τ *ᵥ v_σ)
  have hx₀_ts : x₀ t_s = v_σ := by
    dsimp [x₀]; rw [Matrix.mulVec_mulVec, thm3FundMat_mul_inv ht_s.2.ne, Matrix.one_mulVec]
  have hx_gt : ∀ t > t_s, switchedTrajectory A x₀ t_s τ t = Real.exp ((t - t_s) * μ) • v_σ :=
    fun t ht ↦ by
      rw [switchedTrajectory_of_gt A x₀ t_s τ t ht, hx₀_ts,
        exp_smul_mulVec_of_mulVec_eq_smul hvσ_eig]
  refine ⟨v_σ, x₀, isLTVSolutionOn_thm3FundMat_mulVec τ _, hx₀_ts, hvσ_norm, hvσ_eig, hx_gt,
    ?_, ?_⟩
  · rw [hx_gt τ ht_s.2, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hvσ_norm]
    nlinarith [Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr ht_s.2) (thm3PosEig_pos ht_s.2))]
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp ((t - t_s) * μ) * σ) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        ((tendsto_atTop_add_const_right atTop (-t_s) tendsto_id).atTop_mul_const
          (thm3PosEig_pos ht_s.2))).atTop_mul_const hσ
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop t_s] with t ht
    rw [hx_gt t ht, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), hvσ_norm]

private lemma tendsto_switchedTrajectory_norm_atTop_of_leftEigvec {t_s τ : ℝ} (ht_s : t_s < τ)
    (x₀ : ℝ → Fin 2 → ℝ) (hpos_inner : 0 < thm3LeftEigvec t_s τ ⬝ᵥ x₀ t_s) :
    Tendsto
      (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory thm3CounterexampleMatrix x₀ t_s τ t)‖)
      atTop atTop := by
  let w := thm3LeftEigvec t_s τ; let μ := thm3PosEig t_s τ
  have hw_ne : w ≠ 0 := fun h ↦ sub_ne_zero.mpr ht_s.ne' (by
    have h0 := congrFun h 0
    simp only [w, thm3LeftEigvec, Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero,
      OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true, pow_eq_zero_iff, false_or] at h0; exact h0)
  have hwnorm_pos : 0 < ‖WithLp.toLp 2 w‖ :=
    norm_pos_iff.mpr fun h ↦ hw_ne (congrArg WithLp.ofLp h)
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp ((t - t_s) * μ) * (w ⬝ᵥ x₀ t_s) /
      ‖WithLp.toLp 2 w‖) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp
      ((tendsto_atTop_add_const_right atTop (-t_s) tendsto_id).atTop_mul_const
        (thm3PosEig_pos ht_s))).atTop_mul_const hpos_inner).atTop_div_const hwnorm_pos
  refine tendsto_atTop_mono' atTop ?_ hexp_lim
  filter_upwards [eventually_gt_atTop t_s] with t ht
  rw [switchedTrajectory_of_gt thm3CounterexampleMatrix x₀ t_s τ t ht, div_le_iff₀ hwnorm_pos]
  have hcs : |w ⬝ᵥ (NormedSpace.exp ((t - t_s) • thm3CounterexampleMatrix t_s τ) *ᵥ x₀ t_s)| ≤
      ‖WithLp.toLp 2 w‖ *
        ‖WithLp.toLp 2 (NormedSpace.exp ((t -
          t_s) • thm3CounterexampleMatrix t_s τ) *ᵥ x₀ t_s)‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      abs_real_inner_le_norm (WithLp.toLp 2 w)
        (WithLp.toLp 2 (NormedSpace.exp ((t - t_s) • thm3CounterexampleMatrix t_s τ) *ᵥ x₀ t_s))
  have hdot : w ⬝ᵥ (NormedSpace.exp ((t - t_s) • thm3CounterexampleMatrix t_s τ) *ᵥ x₀ t_s) =
      Real.exp ((t - t_s) * μ) * (w ⬝ᵥ x₀ t_s) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
      ← Matrix.exp_transpose, Matrix.transpose_smul,
      exp_smul_mulVec_of_mulVec_eq_smul
        (thm3CounterexampleMatrix_transpose_mulVec_leftEigvec ht_s), dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  rw [hdot, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos_inner.le)] at hcs
  linarith

private noncomputable def thm3ColTwoSol (τ t : ℝ) : Fin 2 → ℝ := thm3FundMat t τ *ᵥ ![0, 1]

private lemma thm3ColTwoSol_apply (τ t : ℝ) :
    thm3ColTwoSol τ t = ![(3 / 4) * (τ - t) ^ 2, (τ - t) ^ 4] := by
  ext i; fin_cases i <;> simp [thm3ColTwoSol, thm3FundMat, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma strictAntiOn_norm_thm3ColTwoSol (τ : ℝ) :
    StrictAntiOn (fun t ↦ ‖WithLp.toLp 2 (thm3ColTwoSol τ t)‖) (Icc 0 τ) := by
  intro t₁ _ t₂ ht₂ hlt
  have hsq_eq : ∀ s : ℝ, ‖WithLp.toLp 2 (thm3ColTwoSol τ s)‖ ^ 2 =
      (9 / 16) * (τ - s) ^ 4 + (τ - s) ^ 8 := fun s ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, thm3ColTwoSol_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
  have h1 : 0 ≤ τ - t₂ := sub_nonneg.mpr ht₂.2
  have h2 : τ - t₂ < τ - t₁ := sub_lt_sub_left hlt τ
  have hsq : ‖WithLp.toLp 2 (thm3ColTwoSol τ t₂)‖ ^ 2 <
      ‖WithLp.toLp 2 (thm3ColTwoSol τ t₁)‖ ^ 2 := by
    rw [hsq_eq, hsq_eq]
    have hp4 : (τ - t₂) ^ 4 < (τ - t₁) ^ 4 := by gcongr
    have hp8 : (τ - t₂) ^ 8 < (τ - t₁) ^ 8 := by gcongr
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 (thm3ColTwoSol τ t₁)),
    norm_nonneg (WithLp.toLp 2 (thm3ColTwoSol τ t₂))]

/-- Complete `n = 2` counterexample bundle to Corollary 2 (`root.tex:283-294`):
for `A = thm3CounterexampleMatrix`, at every `τ > 0` and every `t_s ∈ [0, τ)`, `A(t_s, τ)` is
unstable and admits trajectories whose post-switch norms exceed `σ` at `t = τ` and diverge to `+∞`,
both for arbitrary switching times `t_s ∈ [0, τ)` and for strict first-hitting times `t_s ∈ (0, τ)`
solving the literal `stateSwitchedMatrix` ODE. -/
theorem exists_counterexample_corollary2 :
    let A := thm3CounterexampleMatrix
    IsPrescribedTimeAttractive A ∧
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ)) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt A τ) ∧
      (∀ τ > 0, ∀ σ > 0, ∀ t_s ∈ Ico 0 τ,
        ¬ (A t_s τ).IsHurwitzStable ∧
        ∃ x₀ : ℝ → Fin 2 → ℝ, IsLTVSolutionOn A τ x₀ ∧
          ‖WithLp.toLp 2 (x₀ t_s)‖ = σ ∧
          (let x := switchedTrajectory A x₀ t_s τ
           σ < ‖WithLp.toLp 2 (x τ)‖ ∧
           Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop atTop)) ∧
      (∀ τ > 0, ∀ σ_bar > 0,
        ∃ σ ∈ Ioc 0 σ_bar, ∃ t_s ∈ Ioo 0 τ, ∃ x₀ : ℝ → Fin 2 → ℝ,
          IsLTVSolutionOn A τ x₀ ∧
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) ∧
          ‖WithLp.toLp 2 (x₀ t_s)‖ = σ ∧
          (let x := switchedTrajectory A x₀ t_s τ
           ContinuousOn x (Ici 0) ∧
           (∀ t ∈ Ico 0 t_s,
             HasDerivWithinAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t)
               (Ico 0 t_s) t) ∧
           (∀ t > t_s, HasDerivAt x (A t_s τ *ᵥ x t) t) ∧
           Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop atTop)) := by
  intro A
  refine ⟨isPrescribedTimeAttractive_thm3CounterexampleMatrix,
    fun τ _ ↦ contDiffOn_thm3CounterexampleMatrix τ,
    hasEntryAbsLimitsAt_thm3CounterexampleMatrix, ?_, ?_⟩
  · intro τ _ σ hσ t_s ht_s
    obtain ⟨_, x₀, hx₀, hx₀_ts, hvσ_norm, _, _, hgt_τ, hx_top⟩ :=
      exists_rightEigvec_divergent_trajectory hσ ht_s
    exact ⟨not_isHurwitzStable_thm3CounterexampleMatrix ht_s.2,
      x₀, hx₀, by rw [hx₀_ts, hvσ_norm], hgt_τ, hx_top⟩
  · intro τ hτ σ_bar hσ_bar
    let f : ℝ → ℝ := fun t ↦ ‖WithLp.toLp 2 (thm3ColTwoSol τ t)‖
    have hsol_cont : Continuous (thm3ColTwoSol τ) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · simp only [thm3ColTwoSol_apply]; fun_prop
      · simp only [thm3ColTwoSol_apply]; fun_prop
    have hf_0_pos : 0 < f 0 := norm_pos_iff.mpr fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 1
      simp only [thm3ColTwoSol_apply, Matrix.cons_val_one, sub_zero] at h0
      exact pow_ne_zero 4 hτ.ne' h0
    have hf_τ : f τ = 0 := by
      have h0 : thm3ColTwoSol τ τ = 0 := by ext i; fin_cases i <;> simp [thm3ColTwoSol_apply]
      simp [f, h0]
    let σ : ℝ := min (σ_bar / 2) (f 0 / 2)
    have hσ_pos : 0 < σ := lt_min (half_pos hσ_bar) (half_pos hf_0_pos)
    have hσ_mem_Ioo : σ ∈ Ioo (f τ) (f 0) :=
      ⟨by rw [hf_τ]; exact hσ_pos, (min_le_right _ _).trans_lt (half_lt_self hf_0_pos)⟩
    obtain ⟨t_s, ht_s, hfts⟩ := intermediate_value_Ioo' hτ.le
      (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hsol_cont)).continuousOn hσ_mem_Ioo
    change f t_s = σ at hfts
    have hanti := strictAntiOn_norm_thm3ColTwoSol τ
    refine ⟨σ, ⟨hσ_pos, (min_le_left _ _).trans (half_le_self hσ_bar.le)⟩, t_s, ht_s,
      thm3ColTwoSol τ, isLTVSolutionOn_thm3FundMat_mulVec τ ![0, 1],
      fun t ht ↦ hfts ▸ hanti ⟨ht.1, ht.2.le.trans ht_s.2.le⟩ ⟨ht_s.1.le, ht_s.2.le⟩ ht.2,
      hfts, ?_⟩
    intro x
    have hlt_deriv : ∀ t ∈ Ico 0 t_s,
        HasDerivWithinAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t) (Ico 0 t_s) t :=
      fun t ht ↦ by
        have hx_eq : x t = thm3ColTwoSol τ t := switchedTrajectory_of_le A _ t_s τ t ht.2.le
        rw [stateSwitchedMatrix_of_gt A (by
          rw [hx_eq]
          exact hfts ▸ hanti ⟨ht.1, ht.2.le.trans ht_s.2.le⟩ ⟨ht_s.1.le, ht_s.2.le⟩ ht.2)]
        exact hasDerivWithinAt_switchedTrajectory_of_lt ht_s.2
          (isLTVSolutionOn_thm3FundMat_mulVec τ ![0, 1]) ht
    have hinner : 0 < thm3LeftEigvec t_s τ ⬝ᵥ thm3ColTwoSol τ t_s := by
      have hval : thm3LeftEigvec t_s τ ⬝ᵥ thm3ColTwoSol τ t_s =
          ((Real.sqrt 33 - 3) / 2) * (τ - t_s) ^ 4 := by
        simp [thm3LeftEigvec, thm3ColTwoSol_apply, dotProduct, Fin.sum_univ_two]; ring
      rw [hval]; have hsqrt3 : (3 : ℝ) < Real.sqrt 33 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact mul_pos (div_pos (sub_pos.mpr hsqrt3) (by norm_num)) (pow_pos (sub_pos.mpr ht_s.2) 4)
    exact ⟨continuousOn_switchedTrajectory ht_s.1.le hsol_cont.continuousOn, hlt_deriv,
      fun t ht ↦ hasDerivAt_switchedTrajectory_of_gt ht,
      tendsto_switchedTrajectory_norm_atTop_of_leftEigvec ht_s.2 (thm3ColTwoSol τ) hinner⟩

/-- Standard-Lean-axioms first-hitting-time disproof of Corollary 2 (`root.tex:283-294`) on `Fin
2`. -/
theorem disproof_corollary2 :
    ¬ (∀ (A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ),
      0 < τ →
      ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ) →
      IsPTAAt A τ →
      HasEntryAbsLimitsAt A τ →
      ∃ σ_bar > 0, ∀ σ ∈ Ioc 0 σ_bar, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn A τ x₀ →
        ∀ t_s ∈ Ico 0 τ,
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
          ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ →
          Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖) atTop (𝓝 0)) := by
  intro h
  obtain ⟨σ_bar, hσ_bar, hstab⟩ := h thm3CounterexampleMatrix 1 zero_lt_one
    (contDiffOn_thm3CounterexampleMatrix 1) (isPTAAt_thm3CounterexampleMatrix zero_lt_one)
    (hasEntryAbsLimitsAt_thm3CounterexampleMatrix 1)
  obtain ⟨_, _, _, _, h2⟩ := exists_counterexample_corollary2
  obtain ⟨σ, hσ, t_s, ht_s, x₀, hx₀, hgt, heq, _, _, _, hx_top⟩ := h2 1 zero_lt_one σ_bar hσ_bar
  exact not_tendsto_atTop_of_tendsto_nhds
    (hstab σ hσ x₀ hx₀ t_s ⟨ht_s.1.le, ht_s.2⟩ hgt heq.le) hx_top

/-- Standard-Lean-axioms first-hitting-time disproof of Corollary 2 (`root.tex:283-294`) under
global uniform prescribed-time attractivity
(`IsPrescribedTimeAttractive`) and global-`τ` regularity/entry-limit hypotheses on `Fin 2`. -/
theorem disproof_corollary2_uniform :
    ¬ (∀ A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPrescribedTimeAttractive A →
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ A t τ) (Ico 0 τ)) →
      (∀ τ : ℝ, HasEntryAbsLimitsAt A τ) →
      ∀ τ > 0, ∃ σ_bar > 0, ∀ σ ∈ Ioc 0 σ_bar, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn A τ x₀ →
        ∀ t_s ∈ Ico 0 τ,
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
          ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ →
          Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖) atTop (𝓝 0)) := by
  intro h
  obtain ⟨hPTA, hC, hlim, _, h2⟩ := exists_counterexample_corollary2
  obtain ⟨σ_bar, hσ_bar, hstab⟩ := h thm3CounterexampleMatrix hPTA hC hlim 1 zero_lt_one
  obtain ⟨σ, hσ, t_s, ht_s, x₀, hx₀, hgt, heq, _, _, _, hx_top⟩ := h2 1 zero_lt_one σ_bar hσ_bar
  exact not_tendsto_atTop_of_tendsto_nhds
    (hstab σ hσ x₀ hx₀ t_s ⟨ht_s.1.le, ht_s.2⟩ hgt heq.le) hx_top

end Corollary2Refutation

/-! ### Refutation of Corollary 3 (`n = 2`) -/

section Corollary3Refutation

/-- For every `τ > 0` and every pre-switch solution `x₀` of `thm3CounterexampleMatrix`, the
control input `u(t) = thm3CounterexampleMatrix t τ *ᵥ x₀(t)` is uniformly bounded on `[0, τ)`. -/
theorem exists_bound_controlInput_thm3CounterexampleMatrix {τ : ℝ} (hτ : 0 < τ)
    {x₀ : ℝ → Fin 2 → ℝ} (hx₀ : IsLTVSolutionOn thm3CounterexampleMatrix τ x₀) :
    ∃ B ≥ 0, ∀ t ∈ Ico 0 τ,
      ‖WithLp.toLp 2 (thm3CounterexampleMatrix t τ *ᵥ x₀ t)‖ ≤ B := by
  let c₀ : Fin 2 → ℝ := thm3InvFundMat 0 τ *ᵥ x₀ 0
  let p : ℝ → Fin 2 → ℝ := fun t ↦
    ![-c₀ 0 - (3 / 2) * (τ - t) * c₀ 1, -3 * (τ - t) ^ 2 * c₀ 0 - 4 * (τ - t) ^ 3 * c₀ 1]
  have hp_eq : ∀ t ∈ Ico 0 τ, thm3CounterexampleMatrix t τ *ᵥ x₀ t = p t := fun t ht ↦ by
    rw [eq_thm3FundMat_mulVec_of_isLTVSolutionOn hx₀ ht, Matrix.mulVec_mulVec,
      thm3CounterexampleMatrix_mul_fundMat ht.2.ne]
    ext i; fin_cases i <;> simp [p, c₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hp_cont : Continuous p := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · simp only [p]; fun_prop
    · simp only [p]; fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := τ)).bddAbove_image
    (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hp_cont)).continuousOn
  refine ⟨M₀, (norm_nonneg _).trans (hM₀ ⟨0, ⟨le_rfl, hτ.le⟩, rfl⟩), fun t ht ↦ ?_⟩
  rw [hp_eq t ht]; exact hM₀ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

private lemma norm_le_twelve_cube_mul_norm_mulVec {t τ : ℝ} (ht : τ + 1 ≤ t) (y : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 y‖ ≤ 12 * (t - τ) ^ 3 *
      ‖WithLp.toLp 2 (thm3CounterexampleMatrix t τ *ᵥ y)‖ := by
  let u : ℝ := τ - t; have hu_ne : u ≠ 0 := by dsimp [u]; linarith
  have habs_u : |u| = t - τ := by dsimp [u]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have habs_u_ge : 1 ≤ |u| := by linarith
  let z := thm3CounterexampleMatrix t τ *ᵥ y
  have hz0 : z 0 = (2 / u) * y 0 + (-3 / u ^ 3) * y 1 := by
    simp [z, thm3CounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
  have hz1 : z 1 = (4 * u) * y 0 + (-7 / u) * y 1 := by
    simp [z, thm3CounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
  have hy0 : y 0 = (7 / 2) * u * z 0 - (3 / (2 * u)) * z 1 := by
    rw [hz0, hz1]; field_simp; ring
  have hy1 : y 1 = 2 * u ^ 3 * z 0 - u * z 1 := by
    rw [hz0, hz1]; field_simp; ring
  have hz0_le : |z 0| ≤ ‖WithLp.toLp 2 z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 z) (0 : Fin 2)
  have hz1_le : |z 1| ≤ ‖WithLp.toLp 2 z‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 z) (1 : Fin 2)
  have hu_pow2 : |u| ≤ |u| ^ 3 := by
    have hsq : 1 ≤ |u| ^ 2 := one_le_pow₀ habs_u_ge
    nlinarith [abs_nonneg u]
  have hy0_abs : |y 0| ≤ 6 * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by
    rw [hy0]; have hinv : |3 / (2 * u)| ≤ 2 * |u| ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 3 / (2 * |u|) ≤ 2 * |u| := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hterm1 : (7 / 2) * |u| * |z 0| ≤ (7 / 2) * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by gcongr
    have hterm2 : |3 / (2 * u)| * |z 1| ≤ (2 * |u| ^ 3) * ‖WithLp.toLp 2 z‖ := by gcongr
    have hcalc : |(7 / 2) * u * z 0 - (3 / (2 * u)) * z 1| ≤
        (11 / 2) * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by
      calc |(7 / 2) * u * z 0 - (3 / (2 * u)) * z 1|
          ≤ |(7 / 2) * u * z 0| + |(3 / (2 * u)) * z 1| := abs_sub _ _
        _ = (7 / 2) * |u| * |z 0| + |3 / (2 * u)| * |z 1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2)]
        _ ≤ (7 / 2) * |u| ^ 3 * ‖WithLp.toLp 2 z‖ + (2 * |u| ^ 3) * ‖WithLp.toLp 2 z‖ :=
            add_le_add hterm1 hterm2
        _ = (11 / 2) * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by ring
    exact hcalc.trans (by
      have hnn : 0 ≤ |u| ^ 3 * ‖WithLp.toLp 2 z‖ :=
        mul_nonneg (pow_nonneg (abs_nonneg u) 3) (norm_nonneg _)
      linarith)
  have hy1_abs : |y 1| ≤ 3 * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by
    rw [hy1]
    have hterm1 : 2 * |u| ^ 3 * |z 0| ≤ 2 * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by gcongr
    have hterm2 : |u| * |z 1| ≤ |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by gcongr
    calc |2 * u ^ 3 * z 0 - u * z 1| ≤ |2 * u ^ 3 * z 0| + |u * z 1| := abs_sub _ _
      _ = 2 * |u| ^ 3 * |z 0| + |u| * |z 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |u| ^ 3 * ‖WithLp.toLp 2 z‖ + |u| ^ 3 * ‖WithLp.toLp 2 z‖ :=
          add_le_add hterm1 hterm2
      _ = 3 * |u| ^ 3 * ‖WithLp.toLp 2 z‖ := by ring
  have hnorm_sum : ‖WithLp.toLp 2 y‖ ≤ |y 0| + |y 1| := by
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (|y 0| + |y 1|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hprod : 0 ≤ 2 * (|y 0| * |y 1|) := by positivity
      rw [add_sq, sq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 y), abs_nonneg (y 0), abs_nonneg (y 1)]
  rw [← habs_u]
  have hnn : 0 ≤ |u| ^ 3 * ‖WithLp.toLp 2 z‖ :=
    mul_nonneg (pow_nonneg (abs_nonneg u) 3) (norm_nonneg _)
  linarith

/-- Complete `n = 2` counterexample bundle to Corollary 3 (`root.tex:296-307`)
for the controllable LTI plant `(F, G) = (0, I₂)` and feedback gain
`K = thm3CounterexampleMatrix`. -/
theorem exists_counterexample_corollary3 :
    let F : Matrix (Fin 2) (Fin 2) ℝ := 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K := thm3CounterexampleMatrix
    Matrix.IsControllable F G ∧
      IsPrescribedTimeAttractive (fun t τ ↦ F + G * K t τ) ∧
      (∀ τ > 0, IsSingularAt K τ) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt K τ) ∧
      (∀ τ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∃ B ≥ 0, ∀ t ∈ Ico 0 τ, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ B) ∧
      (∀ τ > 0, ∀ σ > 0, ∀ t_s ∈ Ico 0 τ,
        ¬ (F + G * K t_s τ).IsHurwitzStable ∧
        ∃ x₀ : ℝ → Fin 2 → ℝ,
          IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ ∧
          ‖WithLp.toLp 2 (x₀ t_s)‖ = σ ∧
          (let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
           σ < ‖WithLp.toLp 2 (x τ)‖ ∧
           Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop atTop ∧
           Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedGain K t_s t τ *ᵥ x t)‖) atTop atTop ∧
           Tendsto (fun t ↦ ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖)
             atTop atTop)) := by
  intro F G K
  have hcl : (fun t τ ↦ F + G * K t τ) = K := by ext t τ i j; simp [F, G]
  have hctrl : Matrix.IsControllable F G := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
    intro v hv; simpa [F, G, pow_zero] using hv ⟨0, by decide⟩
  have hsing : ∀ τ > 0, IsSingularAt K τ := fun τ _ ↦ by
    rw [isSingularAt_iff]; refine ⟨0, 0, ?_⟩
    refine (tendsto_const_mul_inv_pow_sub_atTop (k := 1) (by norm_num : (0 : ℝ) < 2)
      (by decide) τ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    simp [K, abs_of_pos (sub_pos.mpr ht), div_eq_mul_inv]
  refine ⟨hctrl, by rw [hcl]; exact isPrescribedTimeAttractive_thm3CounterexampleMatrix, hsing,
    hasEntryAbsLimitsAt_thm3CounterexampleMatrix,
    fun τ hτ x₀ hx₀ ↦ exists_bound_controlInput_thm3CounterexampleMatrix hτ (by rwa [hcl] at hx₀),
    ?_⟩
  intro τ _ σ hσ t_s ht_s
  obtain ⟨v_σ, x₀, hx₀, hx₀_ts, hvσ_norm, hvσ_eig, hx_gt, hgt_τ, hx_top⟩ :=
    exists_rightEigvec_divergent_trajectory hσ ht_s
  refine ⟨by
    rw [show F + G * K t_s τ = K t_s τ by simp [F, G]]
    exact not_isHurwitzStable_thm3CounterexampleMatrix ht_s.2,
    x₀, by rwa [hcl], by rw [hx₀_ts, hvσ_norm], ?_⟩
  intro x; have hx_eq : x = switchedTrajectory K x₀ t_s τ := by dsimp [x]; rw [hcl]
  rw [hx_eq]; let μ := thm3PosEig t_s τ; have hμ : 0 < μ := thm3PosEig_pos ht_s.2
  have hx_norm_gt : ∀ t > t_s,
      ‖WithLp.toLp 2 (switchedTrajectory K x₀ t_s τ t)‖ = Real.exp ((t - t_s) * μ) * σ :=
    fun t ht ↦ by
      rw [hx_gt t ht, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), hvσ_norm]
  refine ⟨hgt_τ, hx_top, ?_, ?_⟩
  · have hlim1 : Tendsto (fun t : ℝ ↦ Real.exp ((t - t_s) * μ) * (μ * σ)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        ((tendsto_atTop_add_const_right atTop (-t_s) tendsto_id).atTop_mul_const
          hμ)).atTop_mul_const (mul_pos hμ hσ)
    refine hlim1.congr' ?_
    filter_upwards [eventually_gt_atTop t_s] with t ht
    rw [switchedGain_of_le K ht.le, hx_gt t ht, Matrix.mulVec_smul, hvσ_eig, smul_smul,
      WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) hμ), hvσ_norm, mul_assoc]
  · let C : ℝ := σ * Real.exp ((τ - t_s) * μ) / 12
    have hC_pos : 0 < C := div_pos (mul_pos hσ (Real.exp_pos _)) (by norm_num)
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_exp_mul_div_rpow_atTop (3 : ℝ) μ hμ).comp
        (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)).const_mul_atTop hC_pos)
    filter_upwards [eventually_gt_atTop t_s, eventually_ge_atTop (τ + 1),
      hx_top.eventually_gt_atTop σ] with t ht_ts ht_τ1 ht_gtσ
    rw [stateSwitchedGain_of_gt K ht_gtσ]
    have ht_τ_pos : 0 < t - τ := by linarith
    have hden_pos : 0 < 12 * (t - τ) ^ 3 := by positivity
    have h12 := norm_le_twelve_cube_mul_norm_mulVec ht_τ1 (switchedTrajectory K x₀ t_s τ t)
    rw [hx_norm_gt t ht_ts] at h12
    have hdiv : Real.exp ((t - t_s) * μ) * σ / (12 * (t - τ) ^ 3) ≤
        ‖WithLp.toLp 2 (K t τ *ᵥ switchedTrajectory K x₀ t_s τ t)‖ :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    refine le_trans ?_ hdiv
    have hexp_split : Real.exp ((t - t_s) * μ) =
        Real.exp ((τ - t_s) * μ) * Real.exp (μ * (t - τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow : (t - τ) ^ (3 : ℝ) = (t - τ) ^ (3 : ℕ) := Real.rpow_natCast (t - τ) 3
    change C * (Real.exp (μ * (t - τ)) / (t - τ) ^ (3 : ℝ)) ≤ _
    rw [hexp_split, hrpow]
    dsimp [C]
    field_simp
    rfl

/-- Standard-Lean-axioms first-hitting-time disproof of Corollary 3 (`root.tex:296-307`) on `Fin
2`. -/
theorem disproof_corollary3 :
    ¬ (∀ (F G : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ),
      0 < τ →
      Matrix.IsControllable F G →
      ContDiffOn ℝ ⊤ (fun t ↦ K t τ) (Ico 0 τ) →
      IsPTAAt (fun t τ' ↦ F + G * K t τ') τ →
      HasEntryAbsLimitsAt K τ →
      (∀ x₀ : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∃ B ≥ 0, ∀ t ∈ Ico 0 τ, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ B) →
      ∃ σ_bar > 0, ∀ σ ∈ Ioc 0 σ_bar, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∀ t_s ∈ Ico 0 τ,
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
          ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ →
          let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
          (F + G * K t_s τ).IsHurwitzStable ∨
            Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0)) := by
  intro h
  let F : Matrix (Fin 2) (Fin 2) ℝ := 0; let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hcl : (fun t τ' ↦ F + G * thm3CounterexampleMatrix t τ') = thm3CounterexampleMatrix := by
    ext t τ' i j; simp [F, G]
  obtain ⟨hctrl, hPTA, _, hlim, hbdd, _⟩ := exists_counterexample_corollary3
  obtain ⟨σ_bar, hσ_bar, hstab⟩ := h F G thm3CounterexampleMatrix 1 zero_lt_one hctrl
    (contDiffOn_thm3CounterexampleMatrix 1)
    (isPrescribedTimeAttractive_iff.mp hPTA 1 zero_lt_one) (hlim 1)
    (fun x₀ hx₀ ↦ hbdd 1 zero_lt_one x₀ hx₀)
  obtain ⟨_, _, _, _, h2⟩ := exists_counterexample_corollary2
  obtain ⟨σ, hσ, t_s, ht_s, x₀, hx₀, hgt, heq, _, _, _, hx_top⟩ := h2 1 zero_lt_one σ_bar hσ_bar
  rcases hstab σ hσ x₀ (by rwa [hcl]) t_s ⟨ht_s.1.le, ht_s.2⟩ hgt heq.le with hH | hzero
  · rw [show F + G * thm3CounterexampleMatrix t_s 1 = thm3CounterexampleMatrix t_s 1 by
      simp [F, G]] at hH
    exact not_isHurwitzStable_thm3CounterexampleMatrix ht_s.2 hH
  · rw [hcl] at hzero
    exact not_tendsto_atTop_of_tendsto_nhds hzero hx_top

/-- Standard-Lean-axioms first-hitting-time disproof of Corollary 3 (`root.tex:296-307`) under
global uniform prescribed-time attractivity
(`IsPrescribedTimeAttractive`) and global-`τ` regularity/entry-limit/input-bound hypotheses on
`Fin 2`. -/
theorem disproof_corollary3_uniform :
    ¬ (∀ (F G : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable F G →
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ K t τ) (Ico 0 τ)) →
      IsPrescribedTimeAttractive (fun t τ ↦ F + G * K t τ) →
      (∀ τ : ℝ, HasEntryAbsLimitsAt K τ) →
      (∀ τ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∃ B ≥ 0, ∀ t ∈ Ico 0 τ, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ B) →
      ∀ τ > 0, ∃ σ_bar > 0, ∀ σ ∈ Ioc 0 σ_bar, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∀ t_s ∈ Ico 0 τ,
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
          ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ →
          let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
          (F + G * K t_s τ).IsHurwitzStable ∨
            Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0)) := by
  intro h
  let F : Matrix (Fin 2) (Fin 2) ℝ := 0; let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hcl : (fun t τ' ↦ F + G * thm3CounterexampleMatrix t τ') = thm3CounterexampleMatrix := by
    ext t τ' i j; simp [F, G]
  obtain ⟨hctrl, hPTA, _, hlim, hbdd, _⟩ := exists_counterexample_corollary3
  obtain ⟨σ_bar, hσ_bar, hstab⟩ := h F G thm3CounterexampleMatrix hctrl
    (fun τ _ ↦ contDiffOn_thm3CounterexampleMatrix τ) hPTA hlim hbdd 1 zero_lt_one
  obtain ⟨_, _, _, _, h2⟩ := exists_counterexample_corollary2
  obtain ⟨σ, hσ, t_s, ht_s, x₀, hx₀, hgt, heq, _, _, _, hx_top⟩ := h2 1 zero_lt_one σ_bar hσ_bar
  rcases hstab σ hσ x₀ (by rwa [hcl]) t_s ⟨ht_s.1.le, ht_s.2⟩ hgt heq.le with hH | hzero
  · rw [show F + G * thm3CounterexampleMatrix t_s 1 = thm3CounterexampleMatrix t_s 1 by
      simp [F, G]] at hH
    exact not_isHurwitzStable_thm3CounterexampleMatrix ht_s.2 hH
  · rw [hcl] at hzero
    exact not_tendsto_atTop_of_tendsto_nhds hzero hx_top

private lemma eq_div_smul_of_isLTVSolutionOn_negInvIdMat {τ : ℝ} {x₀ : ℝ → Fin 2 → ℝ}
    (hx₀ : IsLTVSolutionOn negInvIdMat τ x₀) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    x₀ t = ((τ - t) / τ) • x₀ 0 := by
  rw [isLTVSolutionOn_iff] at hx₀
  let c : ℝ → Fin 2 → ℝ := fun r ↦ (τ - r)⁻¹ • x₀ r
  have hc_deriv : ∀ r ∈ Ico 0 τ, HasDerivWithinAt c 0 (Ico 0 τ) r := fun r hr ↦ by
    have hu : τ - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    have hinv : HasDerivWithinAt (fun s : ℝ ↦ (τ - s)⁻¹) ((τ - r) ^ 2)⁻¹ (Ico 0 τ) r := by
      have hd := (((hasDerivAt_id' r).const_sub τ).inv hu).hasDerivWithinAt (s := Ico 0 τ)
      refine hd.congr_deriv ?_; field_simp
    refine (hinv.smul (hx₀ r hr)).congr_deriv ?_
    ext i; simp only [negInvIdMat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    field_simp; ring
  have hc_const : c t = c 0 := by
    refine (convex_Ico (0 : ℝ) τ).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hc_deriv r hr).differentiableWithinAt) (fun r hr ↦ ?_) ht
      ⟨le_rfl, ht.1.trans_lt ht.2⟩
    rw [(hc_deriv r hr).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ico (0 : ℝ) τ) r hr)]
    simp
  have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  calc x₀ t = (τ - t) • c t := by
        dsimp [c]; rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
    _ = (τ - t) • c 0 := by rw [hc_const]
    _ = ((τ - t) / τ) • x₀ 0 := by dsimp [c]; rw [sub_zero, smul_smul, div_eq_mul_inv]

/-- Standing-hypothesis non-vacuity witness for Corollaries 2 and 3 on `Fin 2`:
for `(F, G, K) = (0, I₂, -(1 / (τ - t)) I₂)`, every standing hypothesis of Corollaries 2 and 3
holds (`Matrix.IsControllable F G`, `ContDiffOn ℝ ⊤`, `IsPrescribedTimeAttractive`,
`HasEntryAbsLimitsAt`, and uniform pre-switch boundedness of `K t τ *ᵥ x₀ t`), and for every
`τ > 0`, `σ > 0`, pre-switch solution `x₀`, and first-hitting time `t_s ∈ [0, τ)`, the exact
conclusions of Corollaries 2 and 3 hold (`(F + G * K t_s τ).IsHurwitzStable`, `‖x τ‖₂ ≤ σ`,
`‖x t‖₂ → 0`, and global boundedness of `stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t` on
`[0, ∞)`). -/
theorem exists_corollary2_and_3_hypotheses_inhabited :
    let F : Matrix (Fin 2) (Fin 2) ℝ := 0
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t τ ↦ (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    Matrix.IsControllable F G ∧
      (∀ τ > 0, ContDiffOn ℝ ⊤ (fun t ↦ K t τ) (Ico 0 τ)) ∧
      IsPrescribedTimeAttractive (fun t τ ↦ F + G * K t τ) ∧
      (∀ τ : ℝ, HasEntryAbsLimitsAt K τ) ∧
      (∀ τ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∃ B ≥ 0, ∀ t ∈ Ico 0 τ, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ B) ∧
      (∀ τ > 0, ∀ σ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∀ t_s ∈ Ico 0 τ,
          (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
          ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ →
          let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
          (F + G * K t_s τ).IsHurwitzStable ∧
            ‖WithLp.toLp 2 (x τ)‖ ≤ σ ∧
            Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) ∧
            ∃ B ≥ 0, ∀ t ∈ Ici 0,
              ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖ ≤ B) := by
  intro F G K
  have hK_eq : K = negInvIdMat := rfl
  have hcl : (fun t τ ↦ F + G * K t τ) = negInvIdMat := by
    ext t τ i j; simp [F, G, K, negInvIdMat]
  have hctrl : Matrix.IsControllable F G := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
    intro v hv; simpa [F, G, pow_zero] using hv ⟨0, by decide⟩
  have hconst_input : ∀ {τ : ℝ} {x₀ : ℝ → Fin 2 → ℝ},
      IsLTVSolutionOn negInvIdMat τ x₀ → ∀ t ∈ Ico 0 τ,
      negInvIdMat t τ *ᵥ x₀ t = (-1 / τ) • x₀ 0 := fun {τ x₀} hx₀ t ht ↦ by
    have hu : τ - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    rw [eq_div_smul_of_isLTVSolutionOn_negInvIdMat hx₀ ht]
    ext i; simp only [negInvIdMat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  refine ⟨hctrl, fun τ _ ↦ contDiffOn_negInvIdMat τ,
    by rw [hcl]; exact isPrescribedTimeAttractive_negInvIdMat, hasEntryAbsLimitsAt_negInvIdMat,
    fun τ _ x₀ hx₀ ↦ ⟨‖WithLp.toLp 2 ((-1 / τ) • x₀ 0)‖, norm_nonneg _, fun t ht ↦ by
      rw [hK_eq, hconst_input (by rwa [hcl] at hx₀) t ht]⟩, ?_⟩
  intro τ _ σ hσ x₀ hx₀ t_s ht_s hgt hle_ts x
  have hx₀' : IsLTVSolutionOn negInvIdMat τ x₀ := by rwa [hcl] at hx₀
  have hH_mat : (negInvIdMat t_s τ).IsHurwitzStable := isHurwitzStable_negInvIdMat ht_s.2
  have hH : (F + G * K t_s τ).IsHurwitzStable := by
    rwa [show F + G * K t_s τ = negInvIdMat t_s τ by simp [F, G, K, negInvIdMat]]
  have hx_eq : x = switchedTrajectory negInvIdMat x₀ t_s τ := by dsimp [x]; rw [hcl]
  have hx_post_le : ∀ t ≥ t_s, ‖WithLp.toLp 2 (x t)‖ ≤ σ := fun t ht ↦ by
    rw [hx_eq]
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [switchedTrajectory_of_le negInvIdMat x₀ t_s τ t_s le_rfl]; exact hle_ts
    · have heig : negInvIdMat t_s τ *ᵥ x₀ t_s = (-1 / (τ - t_s)) • x₀ t_s := by
        simp [negInvIdMat, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [switchedTrajectory_of_gt negInvIdMat x₀ t_s τ t hlt,
        exp_smul_mulVec_of_mulVec_eq_smul heig, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp ((t - t_s) * (-1 / (τ - t_s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr ht_s.2.le)))
      calc Real.exp ((t - t_s) * (-1 / (τ - t_s))) * ‖WithLp.toLp 2 (x₀ t_s)‖
          ≤ 1 * ‖WithLp.toLp 2 (x₀ t_s)‖ :=
            mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
        _ ≤ σ := by linarith
  have hx_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) := by
    rw [hx_eq]
    exact (switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable x₀ hH_mat).1
  let B₀ : ℝ := ‖WithLp.toLp 2 ((-1 / τ) • x₀ 0)‖
  let B : ℝ := max B₀ ((1 / (τ - t_s)) * σ)
  refine ⟨hH, hx_post_le τ ht_s.2.le, hx_zero, B, (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro t (ht : 0 ≤ t)
  by_cases hlt : t < t_s
  · have hxt : x t = x₀ t := by rw [hx_eq]; exact switchedTrajectory_of_le _ _ _ _ _ hlt.le
    rw [stateSwitchedGain_of_gt K (hxt ▸ hgt t ⟨ht, hlt⟩), hxt, hK_eq,
      hconst_input hx₀' t ⟨ht, hlt.trans ht_s.2⟩]
    exact le_max_left _ _
  · push Not at hlt
    rw [stateSwitchedGain_of_le K (hx_post_le t hlt), hK_eq]
    have hmv : negInvIdMat t_s τ *ᵥ x t = (-1 / (τ - t_s)) • x t := by
      simp [negInvIdMat, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hmv, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (one_div_pos.mpr (sub_pos.mpr ht_s.2))]
    exact (mul_le_mul_of_nonneg_left (hx_post_le t hlt)
      (one_div_nonneg.mpr (sub_nonneg.mpr ht_s.2.le))).trans (le_max_right _ _)

end Corollary3Refutation

end Papers.arxiv_2112_12120
