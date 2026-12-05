module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06907.MomentMethodM2
public import Papers.arxiv_2101_06907.MomentMethodM4
public import Papers.arxiv_2101_06907.TightnessAnalysis

import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Source Discrepancy Counterexamples for `arXiv:2101.06907v1`

Compiling counterexamples on genuine canonical carriers satisfying the standing assumptions of
`arXiv:2101.06907v1` (`Outage_Constrained_BF.tex`) for each discrepancy documented in
`README.md#formalization-notes`:

1. **`erratum_thm1_eq15_zero_margin_counterexample`** (`\label{thm:1}`, `\label{SOC constrain}`,
   Eq. `(15)`, line 250): on a non-constant real-valued affine chaos model
   `f(x, ξ) = -Re(x_0) + Re(x_0) ξ_0` (`n = 1`, `m = 1`), evaluating at `x = 0` satisfies
   `c(ρ) ‖U^{1/2} v(0)‖_2 = 0 ≤ Re a_0(0) = 0`, yet `Pr(Re f(0, ξ) ≥ 0) = 1 > ρ` for `ρ = 1 / 2`
   because Markov's inequality in `\label{appendix:1}` (line 1222) requires strict positivity
   `a_0(x) > 0` (which holds automatically in Problems `(16)` and `(18)` via
   `IsM4Feasible.a0Coeff_pos` and `IsM2Feasible.a0Coeff_pos`).
2. **`erratum_table1_and_table2_diagonal_variance_counterexample`** (`\label{tab:summary}` line 330
   and `\label{tab:summary1}` line 528): on the admissible two-relay complex-channel network
   `sampleRelayNetwork` (`γ = 1`) and rank-one beamforming matrix `W = w w^H` (`w = ![1, 0]`), the
   9-term diagonal formulas `U4TableMatrix` and `U2TableMatrix` strictly underestimate the true
   second moments `𝔼[|⟪W, M_4(x, y)⟫_F|^2]` and `𝔼[|⟪W, M_2(x, y)⟫_F|^2]` because `Var(|x_i|^2) = 1`
   and `Var(|y_i|^2) = 1` contribute 7 additional orthonormal modes in Table I and 2 additional
   orthonormal modes in Table II.
3. **`erratum_thm2_eq22_offdiag_moment_counterexample`** (`\label{thm:2}` proof lines 742–745 and
   Eq. `(22)` `\label{eq:mom-quad}`, line 749): for `m = 2`, non-diagonal symmetric
   `A = Matrix.of fun i j ↦ if i = j then 0 else 1`, and `a = EuclideanSpace.single 0 1`, the true
   second moment `𝔼[(ξ^T A ξ + a^T ξ)^2]` equals `5`, whereas the displayed expression
   `‖a‖_2^2 + ‖A‖_F^2 + (tr A)^2 + ∑_{i=1}^m a_{ii}^2` equals `3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

/-- **Counterexample 1** (`arXiv:2101.06907v1`, Theorem 1(b), Eq. `(15)` `\label{SOC constrain}`,
line 250): there exists a non-constant affine quartic chaos model
`f(x, ξ) = -Re(x_0) + Re(x_0) ξ_0` (`n = 1, m = 1`) that is real-valued for every `x ∈ ℂ^1` and
`ξ ∈ ℝ^1` (`Im f(x, ξ) = 0`) and satisfies the unguarded inequality
`c(1/2) ‖U^{1/2} v(0)‖_2 ≤ Re a_0(0)` at `x = 0` while `Pr(Re f(0, ξ) ≥ 0) = 1 > 1/2`. -/
theorem erratum_thm1_eq15_zero_margin_counterexample :
    ∃ (model : QuarticChaosModel 1 1),
      (model.fComplex ![1] ![2] ≠ model.fComplex ![1] ![0]) ∧
      (∀ (x : Fin 1 → ℂ) (ξ : Fin 1 → ℝ), (model.fComplex x ξ).im = 0) ∧
      (model.a0 0).im = 0 ∧
      cRho (1 / 2) * ‖WithLp.toLp 2 ((CFC.sqrt model.UMean) *ᵥ (model.vVec 0).ofLp)‖ ≤
        (model.a0 0).re ∧
      ¬ ((stdGaussian (EuclideanSpace ℝ (Fin 1))).real
          {ξ : EuclideanSpace ℝ (Fin 1) | 0 ≤ (model.fComplex 0 ξ.ofLp).re} ≤ 1 / 2) := by
  let proj0Lin : (Fin 1 → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun x ↦ ((x 0).re : ℂ)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp [Complex.real_smul] }
  let proj0 : (Fin 1 → ℂ) →ᵃ[ℝ] ℂ := proj0Lin.toAffineMap
  let model : QuarticChaosModel 1 1 :=
    { a0 := proj0
      aS := fun
        | Sum.inr (Sum.inl 0) => proj0
        | _ => AffineMap.const ℝ (Fin 1 → ℂ) 0 }
  have hfbar_im (x : Fin 1 → ℂ) (ξ : Fin 1 → ℝ) : (model.fBarComplex x ξ).im = 0 := by
    rw [QuarticChaosModel.fBarComplex_def, Complex.im_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rcases s with ⟨⟩ | i | j | k | l
    · simp [model]
    · fin_cases i; simp [model, proj0, proj0Lin]
    · simp [model]
    · simp [model]
    · simp [model]
  have hf_im (x : Fin 1 → ℂ) (ξ : Fin 1 → ℝ) : (model.fComplex x ξ).im = 0 := by
    rw [QuarticChaosModel.fComplex_def, Complex.add_im, hfbar_im x ξ]
    simp [model, proj0, proj0Lin]
  have hfbar0 (ξ : Fin 1 → ℝ) : model.fBarComplex 0 ξ = 0 := by
    rw [QuarticChaosModel.fBarComplex_def]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rcases s with ⟨⟩ | i | j | k | l
    · simp [model]
    · fin_cases i; simp [model, proj0, proj0Lin]
    · simp [model]
    · simp [model]
    · simp [model]
  have hf0 (ξ : Fin 1 → ℝ) : model.fComplex 0 ξ = 0 := by
    rw [QuarticChaosModel.fComplex_def, hfbar0 ξ]; simp [model, proj0, proj0Lin]
  refine ⟨model, ?_, hf_im, by simp [model, proj0, proj0Lin], ?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp [model, proj0, proj0Lin, QuarticChaosModel.fComplex_def, QuarticChaosModel.fBarComplex_def,
      Fintype.sum_sum_type] at hre
  · have hv0 : (model.vVec 0).ofLp = 0 := by
      ext s
      rcases s with ⟨⟩ | i | j | k | l
      · simp [model, QuarticChaosModel.vVec_apply]
      · fin_cases i; simp [model, proj0, proj0Lin, QuarticChaosModel.vVec_apply]
      · simp [model, QuarticChaosModel.vVec_apply]
      · simp [model, QuarticChaosModel.vVec_apply]
      · simp [model, QuarticChaosModel.vVec_apply]
    simp [hv0, model, proj0, proj0Lin]
  · have hset : {ξ : EuclideanSpace ℝ (Fin 1) | 0 ≤ (model.fComplex 0 ξ.ofLp).re} = Set.univ := by
      ext ξ
      simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      rw [hf0 ξ.ofLp]
      exact le_rfl
    rw [hset, probReal_univ]
    norm_num

private lemma norm_sq_eq_re_sq_of_isHermitian {L : ℕ} {W M : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) (hM : M.IsHermitian) :
    ‖⟪W, M⟫_ℂ‖ ^ 2 = ((⟪W, M⟫_ℂ).re) ^ 2 := by
  have him : (⟪W, M⟫_ℂ).im = 0 := by
    have hconj : star ⟪W, M⟫_ℂ = ⟪W, M⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hW.eq,
        ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq, hW.eq,
        Matrix.trace_mul_comm]
    have hc := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at hc
    linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
  ring

/-- **Counterexample 2** (`arXiv:2101.06907v1`, Table I `\label{tab:summary}` line 330 and Table II
`\label{tab:summary1}` line 528): on the admissible two-relay complex-channel network
`sampleRelayNetwork`, `γ = 1`, and rank-one beamforming matrix `W = w w^H` with `w = ![1, 0]`,
both `U4TableMatrix` and `U2TableMatrix` strictly underestimate the true perturbation variances
`𝔼[‖⟪W, M_4(x, y)⟫_F‖^2]` and `𝔼[‖⟪W, M_2(x, y)⟫_F‖^2]`. -/
theorem erratum_table1_and_table2_diagonal_variance_counterexample :
    let w : Fin 2 → ℂ := ![1, 0]
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec w (star w)
    let vecW : Fin 2 × Fin 2 → ℂ := fun ij ↦ W ij.1 ij.2
    sampleRelayNetwork.Admissible ∧ W.PosSemidef ∧ W ≠ 0 ∧
      (star vecW ⬝ᵥ (U4TableMatrix sampleRelayNetwork 1 *ᵥ vecW)).re <
        ∫ p, ‖⟪W, M4Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure 2 ∧
      (star vecW ⬝ᵥ (U2TableMatrix sampleRelayNetwork 1 *ᵥ vecW)).re <
        ∫ p, ‖⟪W, M2Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure 2 := by
  dsimp only
  let w : Fin 2 → ℂ := ![1, 0]
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec w (star w)
  let vecW : Fin 2 × Fin 2 → ℂ := fun ij ↦ W ij.1 ij.2
  have hW_psd : W.PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have hW_ne : W ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp [W, w] at h00
  have hquad_u (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
      star vecW ⬝ᵥ (U *ᵥ vecW) = U (0, 0) (0, 0) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
      vecW, W, w, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_zero, mul_zero, zero_mul, one_mul, mul_one, add_zero]
  refine ⟨sampleRelayNetwork_admissible, hW_psd, hW_ne, ?_, ?_⟩
  · have hm4_int : ∫ p, ‖⟪W, M4Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ‖ ^ 2
        ∂channelPerturbMeasure 2 = (U4Matrix sampleRelayNetwork 1 (0, 0) (0, 0)).re := by
      rw [integral_norm_sq_m4_eq sampleRelayNetwork 1 hW_psd.isHermitian,
        cfcSqrt_norm_sq_eq_re_quad (U4Matrix_posSemidef sampleRelayNetwork 1) vecW, hquad_u]
    rw [hquad_u, hm4_int]
    have hpos := U4Matrix_sub_U4TableMatrix_diag_re_pos sampleRelayNetwork_admissible
      (zero_lt_one : (0 : ℝ) < 1) (0 : Fin 2)
    rw [Complex.sub_re] at hpos
    linarith
  · have hm2_int : ∫ p, ‖⟪W, M2Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ‖ ^ 2
        ∂channelPerturbMeasure 2 = (U2Matrix sampleRelayNetwork 1 (0, 0) (0, 0)).re := by
      have h1 := integral_norm_sq_m2_eq sampleRelayNetwork 1 hW_psd.isHermitian
      have h2 (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
          ‖⟪W, M2Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ‖ ^ 2 =
            ((⟪W, M2Matrix sampleRelayNetwork 1 p.1 p.2⟫_ℂ).re) ^ 2 :=
        norm_sq_eq_re_sq_of_isHermitian hW_psd.isHermitian
          (M2Matrix_isHermitian sampleRelayNetwork 1 p.1 p.2)
      simp_rw [h2]
      rw [h1, cfcSqrt_norm_sq_eq_re_quad (U2Matrix_posSemidef sampleRelayNetwork 1) vecW,
        hquad_u]
    rw [hquad_u, hm2_int]
    have hg0 : sampleRelayNetwork.gBar 0 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hpos := U2Matrix_sub_U2TableMatrix_diag_re_pos sampleRelayNetwork_admissible
      (zero_lt_one : (0 : ℝ) < 1) hg0
    rw [Matrix.sub_apply, Complex.sub_re] at hpos
    linarith

/-- **Counterexample 3** (`arXiv:2101.06907v1`, Proof of Theorem 2 `\label{thm:2}`, lines 742–745
and Eq. `(22)` `\label{eq:mom-quad}`, line 749): for `m = 2`, non-diagonal symmetric
`A = Matrix.of fun i j ↦ if i = j then 0 else 1`, and `a = EuclideanSpace.single 0 1`, the true
Gaussian second moment `𝔼[(ξ^T A ξ + a^T ξ)^2]` equals `5`, whereas the displayed expression
`‖a‖_2^2 + ‖A‖_F^2 + (tr A)^2 + ∑_{i=1}^m a_{ii}^2` equals `3`. -/
theorem erratum_thm2_eq22_offdiag_moment_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    A.IsHermitian ∧ A ≠ 0 ∧ a ≠ 0 ∧
      ∫ ξ : EuclideanSpace ℝ (Fin 2), (gaussQuadLin A a ξ) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 5 ∧
      ‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + (∑ i : Fin 2, A i i ^ 2) = 3 ∧
      (∫ ξ : EuclideanSpace ℝ (Fin 2), (gaussQuadLin A a ξ) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ≠
        ‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + (∑ i : Fin 2, A i i ^ 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [A] at h01
  have ha_ne : a ≠ 0 := fun h ↦ by
    have h0 : a 0 = 0 := by rw [h]; rfl
    simp [a] at h0
  have ha_norm : ‖a‖ ^ 2 = 1 := by simp [a]
  have hAA_tr : (A * A).trace = 2 := by
    rw [hA.trace_mul_self_eq_sum_sq]
    simp [Fin.sum_univ_two, A]
    norm_num
  have hA_tr : A.trace = 0 := by simp [Matrix.trace, A]
  have hdiag_sq : ∑ i : Fin 2, A i i ^ 2 = 0 := by simp [A]
  have hint : ∫ ξ : EuclideanSpace ℝ (Fin 2), (gaussQuadLin A a ξ) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 5 := by
    rw [integral_gaussQuadLin_sq hA a, ha_norm, hAA_tr, hA_tr]; norm_num
  have hdisp : ‖a‖ ^ 2 + (A * A).trace + A.trace ^ 2 + (∑ i : Fin 2, A i i ^ 2) = 3 := by
    rw [ha_norm, hAA_tr, hA_tr, hdiag_sq]; norm_num
  exact ⟨hA, hA_ne, ha_ne, hint, hdisp, by rw [hint, hdisp]; norm_num⟩

end Papers.arxiv_2101_06907

end
