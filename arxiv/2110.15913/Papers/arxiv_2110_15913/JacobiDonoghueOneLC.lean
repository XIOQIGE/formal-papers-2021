module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.DonoghueOneLC
public import Papers.arxiv_2110_15913.JacobiFriedrichsSpectrum
public import Papers.arxiv_2110_15913.JacobiWeylOneLC

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Donoghue $m$-Functions, Reflection, and Source-Errata Disproofs: One-Limit-Point Jacobi Case

This module completes Subsection 5.2 (`main.tex` lines 1247–1353) and provides the public
source-discrepancy disproofs for `arXiv:2110.15913v1` under standard Lean axioms:

1. **Jacobi Donoghue $m$-functions `(1265)`–`(1268)` and source-errata resolution**: Dirichlet
   formula `(1265)`, repaired general-extension formula `(1266)`–`(1268)` restoring the projection
   normalization `[Im(m_{0,α,β}(i))]⁻¹`, Nevanlinna–Herglotz property, exact discrepancy criterion
   `((∀ z, z.im ≠ 0 → donoghueM = unnormalized) ↔ (jacobiWeylM α β I).im = 1)`, and concrete Jacobi
   counterexample `(jacobiWeylM 10 0 I).im < 1` disproving the unnormalized rank-one formula.
2. **Origin reflection (`main.tex` line 1252)**: unitary reflection `f(x) ↦ f(-x)` intertwining
   `(jacobiMinOp α β, jacobiMaxOp α β)` with `(jacobiMinOp β α, jacobiMaxOp β α)` for the converse
   left-limit-point / right-limit-circle regime `α ∈ (-1, 1)`, `β ∈ (-∞, -1] ∪ [1, ∞)`.
3. **Public disproofs of asymptotic statement discrepancies in `(6.5)`**: disproof of the printed
   `x ↓ -1` leading signs (`jacobiZeroSol2_left_sign_disproof`) and of the `O(1)` remainder at
   `α = 1, β = 0` (`jacobiZeroSol2_alpha_one_remainder_disproof`).

## Formalization notes

In `(5.19)` (`main.tex` lines 1266–1268), repeating the typographical omission from Theorem
4.2 (`\lb{t3.2}`, lines 997–999), the rank-one perturbation term omits the normalization factor
`[Im(m_{0,α,β}(i))]⁻¹ = ‖ψ_{0,α,β}(i, ·)‖_{L²}⁻²`. In `(5.4)` (`\lb{6.5}`, `main.tex` lines
1040–1041), the
`x ↓ -1` leading term has opposite sign and `α = 1` / `β = 1` carries an `O(|ln(1 ∓ x)|)`
second-order term. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Jacobi Donoghue $m$-Functions `(1265)`–`(1268)` and Disproof of Unnormalized `(1266)` -/

/-- Nonnegativity of `T_{0,α,β} = T_{F,α,β}` across all one-limit-point regimes
`α ∈ (-∞, -1] ∪ [1, ∞)`, `β ∈ (-1, 1)`. -/
theorem isNonnegative_jacobiOneLCExt_zero {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    (slOneLCExt (jacobiHyp2_1 α β) (jacobiOneLCFrame1 α hβ)
      (jacobiOneLCFrame2 α hβ) 0).IsNonnegative := by
  let h := jacobiHyp2_1 α β
  have hα_not : α ∉ Set.Ioo (-1) 1 := by
    rcases hα with hle | hge
    · exact fun hm ↦ by linarith [hm.1]
    · exact fun hm ↦ by linarith [hm.2]
  have hmin_lb : (jacobiMinOp α β).HasLowerBound 0 :=
    (LinearPMap.isNonnegative_def _).mp (isNonnegative_jacobiMinOp α β)
  rw [LinearPMap.isNonnegative_def,
    ← jacobiMinOp_friedrichsExtension_eq_slOneLCExt_zero hα_not hβ hmin_lb le_rfl]
  exact (jacobiMinOp α β).hasLowerBound_friedrichsExtension
    (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin_lb

/-- **Donoghue $m$-functions `(1265)` and repaired `(1266)`–`(1268)` for all self-adjoint
extensions `T_{γ,α,β}` (`γ ∈ [0, π)`)** in the one-limit-point Jacobi regime
`α ∈ (-∞, -1] ∪ [1, ∞)`, `β ∈ (-1, 1)`:
- At `γ = 0` (`(1265)`): `M_{T_{0,α,β}, 𝒩_i}^{Do}(z) = (-i + (m_0(z) - m_0(-i)) / Im(m_0(i))) I`.
- For `γ ∈ (0, π)` (repaired `(1266)`–`(1268)`): `M_{T_{γ,α,β}, 𝒩_i}^{Do}(z)` equals the Dirichlet
  term plus the projection-normalized rank-one perturbation with factor `[Im(m_{0,α,β}(i))]⁻¹`,
  acting on `𝒩_i` as a scalar multiple of `I_{𝒩_i}`.
- Every `γ ∈ [0, π)` yields an operator-valued Nevanlinna–Herglotz map. -/
theorem donoghueM_jacobiOneLC_extensions {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiOneLCFrame1 α hβ
    let v₂ : (slMaxOp h).domain := jacobiOneLCFrame2 α hβ
    let hd := dense_slMinOp_domain h
    let hLP := (isLimitPointAtRight_jacobi_iff α β).mpr
      (by rcases hα with hle | hge
          · exact fun hm ↦ by linarith [hm.1]
          · exact fun hm ↦ by linarith [hm.2])
    let hv : IsRealSLLeftBoundaryFrame h v₁ v₂ := isRealSLLeftBoundaryFrame_jacobiOneLCFrame α hβ
    let _ : CompleteSpace (slMinOp h).deficiencyPlus := completeSpace_deficiencyPlus hd
    (∀ γ : ℝ,
      AnalyticOnNhd ℂ (donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) hd)
        {z : ℂ | z.im ≠ 0} ∧
      ∀ {z : ℂ}, 0 < z.im → ∀ ξ : (slMinOp h).deficiencyPlus,
        0 ≤ (⟪ξ, opIm (donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) hd z) ξ⟫_ℂ).re) ∧
    (∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slOneLCExt h v₁ v₂ 0) (slMinOp h) hd z =
        (-I + (jacobiWeylM α β z - jacobiWeylM α β (-I)) /
          ((jacobiWeylM α β I).im : ℂ)) •
          ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus) ∧
    (∀ {γ : ℝ}, γ ∈ Set.Ioo 0 Real.pi → ∀ {z : ℂ}, z.im ≠ 0 →
      (Real.cot γ : ℂ) + jacobiWeylM α β z ≠ 0 ∧
      donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) hd z =
        donoghueMDeficiency (slOneLCExt h v₁ v₂ 0) (slMinOp h) hd z +
          (((I - z) * (jacobiWeylM α β z - jacobiWeylM α β (-I))) /
            (((jacobiWeylM α β I).im : ℂ) * ((Real.cot γ : ℂ) + jacobiWeylM α β z))) •
            slDeficiencyRankOne h (slOneLCWeylSol h v₁ v₂ (conj z) : jacobiHilbert α β)
              (slOneLCDeficiencyGen hLP hv) ∧
      donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) hd z =
        (-I + ((jacobiWeylM α β z - jacobiWeylM α β (-I)) *
            ((Real.cot γ : ℂ) + jacobiWeylM α β I)) /
          (((jacobiWeylM α β I).im : ℂ) * ((Real.cot γ : ℂ) + jacobiWeylM α β z))) •
          ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus) := by
  intro h v₁ v₂ hd hLP hv _
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hm_I : slOneLCWeylM h v₁ v₂ I = jacobiWeylM α β I :=
    (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp))).1
  have hm_nI : slOneLCWeylM h v₁ v₂ (-I) = jacobiWeylM α β (-I) :=
    (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp))).1
  have hherg (γ : ℝ) {z : ℂ} (hz : 0 < z.im) (ξ : (slMinOp h).deficiencyPlus) :
      0 ≤ (⟪ξ, opIm (donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) hd z) ξ⟫_ℂ).re := by
    have hge := im_donoghueM_div_im_ge (isSelfAdjoint_slOneLCExt hLP hv.1 γ)
      (slMinOp h).deficiencyPlus hz.ne' ξ
    have hpos : 0 ≤ 2 * (‖z‖ ^ 2 + 1 + Real.sqrt ((‖z‖ ^ 2 - 1) ^ 2 + 4 * z.re ^ 2))⁻¹ *
        ‖ξ‖ ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (hpos.trans hge) (inv_pos.mpr hz)
  refine ⟨fun γ ↦ ⟨analyticOnNhd_donoghueM (isSelfAdjoint_slOneLCExt hLP hv.1 γ) _,
      fun {z} hz ξ ↦ hherg γ hz ξ⟩,
    fun {z} hz ↦ ?_, fun {γ} hγ {z} hz ↦ ?_⟩
  · have hm_z : slOneLCWeylM h v₁ v₂ z = jacobiWeylM α β z :=
      (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero hz)).1
    rw [donoghueMDeficiency_slOneLCExt_zero hLP hv hz, hm_z, hm_I, hm_nI]
  · have hm_z : slOneLCWeylM h v₁ v₂ z = jacobiWeylM α β z :=
      (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero hz)).1
    refine ⟨hm_z ▸ cot_add_slOneLCWeylM_ne_zero hLP hv hγ hz, ?_, ?_⟩
    · rw [donoghueMDeficiency_slOneLCExt_repaired hLP hv hγ hz, hm_z, hm_I, hm_nI]
    · rw [donoghueMDeficiency_slOneLCExt_eq_smul_id hLP hv hγ hz, hm_z, hm_I, hm_nI]

/-- **Sharp Discrepancy Equivalence for `(1266)`–`(1267)`**: for every `α ∈ (-∞, -1] ∪ [1, ∞)`,
`β ∈ (-1, 1)`, and `γ ∈ (0, π)`, the unnormalized rank-one formula printed in `(1266)`–`(1267)`
holds for all `z ∈ ℂ \ ℝ` if and only if `(jacobiWeylM α β I).im = 1`. -/
theorem donoghueM_jacobiOneLC_eq_unnormalized_forall_iff {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α)
    (hβ : β ∈ Set.Ioo (-1) 1) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi) :
    let h := jacobiHyp2_1 α β
    let v₁ : (slMaxOp h).domain := jacobiOneLCFrame1 α hβ
    let v₂ : (slMaxOp h).domain := jacobiOneLCFrame2 α hβ
    let hLP := (isLimitPointAtRight_jacobi_iff α β).mpr
      (by rcases hα with hle | hge
          · exact fun hm ↦ by linarith [hm.1]
          · exact fun hm ↦ by linarith [hm.2])
    let hv : IsRealSLLeftBoundaryFrame h v₁ v₂ := isRealSLLeftBoundaryFrame_jacobiOneLCFrame α hβ
    (∀ {z : ℂ}, z.im ≠ 0 →
      donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) z =
        slOneLCUnnormalizedDonoghueRHS hLP hv γ z) ↔
      (jacobiWeylM α β I).im = 1 := by
  intro h v₁ v₂ hLP hv
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hm_I : slOneLCWeylM h v₁ v₂ I = jacobiWeylM α β I :=
    (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp))).1
  constructor
  · intro hall
    have hz : (-1 + I : ℂ).im ≠ 0 := by simp
    obtain ⟨hneI, hneNegI⟩ := slOneLCWeylM_neg_one_add_I_ne_I_of_isNonnegative hLP hv
      (isNonnegative_jacobiOneLCExt_zero hα hβ)
    rcases (donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff hLP hv hγ hz).mp (hall hz) with
      h1 | h2 | h3
    · rwa [← hm_I]
    · exact absurd h2 hneNegI
    · exact absurd h3 hneI
  · intro him1 z hz
    exact (donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff hLP hv hγ hz).mpr
      (Or.inl (hm_I.symm ▸ him1))

private lemma norm_digamma_le_twenty_six {s : ℂ} (hre : 1 / 2 ≤ s.re) (hnorm : ‖s‖ ≤ 13) :
    ‖Complex.digamma s‖ ≤ 26 := by
  have hs_pos : 1 / 2 ≤ ‖s‖ := hre.trans (Complex.re_le_norm s)
  have harg : |s.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsec
  have hsec' : ‖Complex.digamma s - Complex.log s‖ ≤ 10 := by
    refine hsec.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog_re : |Real.log ‖s‖| ≤ 12 := by
    rw [abs_le]
    refine ⟨?_, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
    have hinv_pos : 0 < ‖s‖⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : ‖s‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have h1 := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h1
    linarith
  have hlog_norm : ‖Complex.log s‖ ≤ 16 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log s)
    rw [Complex.log_re, Complex.log_im] at h1
    linarith [Real.pi_le_four]
  have htri : ‖Complex.digamma s‖ ≤ ‖Complex.digamma s - Complex.log s‖ + ‖Complex.log s‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (Complex.digamma s - Complex.log s) (Complex.log s)
  linarith

/-- Concrete Jacobi estimate `(jacobiWeylM 10 0 I).im < 1` (hence `(jacobiWeylM 10 0 I).im ≠ 1`),
witnessing failure of the unnormalized rank-one formula in `(1266)`–`(1267)` on the genuine
canonical Jacobi frame `(jacobiOneLCFrame1 10 _, jacobiOneLCFrame2 10 _)`. -/
theorem jacobiWeylM_ten_zero_I_im_lt_one :
    (jacobiWeylM 10 0 I).im < 1 := by
  let σ : ℂ := jacobiSigma 10 0 I
  have hsq : σ ^ 2 = 121 + 4 * I := (jacobiSigma_sq 10 0 I).trans (by norm_num)
  have hre_sq : σ.re ^ 2 - σ.im ^ 2 = 121 := by
    have h := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im] at h
    norm_num at h
    linarith [show σ.re ^ 2 = σ.re * σ.re from sq _, show σ.im ^ 2 = σ.im * σ.im from sq _]
  have him_prod : 2 * σ.re * σ.im = 4 := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im] at h
    norm_num at h
    linarith
  have hre_ge : 11 ≤ |σ.re| := by
    have h1 : 121 ≤ |σ.re| ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg σ.im]
    nlinarith [abs_nonneg σ.re]
  have him_sq_le : σ.im ^ 2 < 1 := by
    have h1 : 4 * σ.re ^ 2 * σ.im ^ 2 = 16 := by linear_combination (2 * σ.re * σ.im + 4) *
      him_prod
    have h2 : 121 ≤ σ.re ^ 2 := by nlinarith [sq_nonneg σ.im]
    nlinarith [sq_nonneg σ.im]
  have him_lt : |σ.im| < 1 := by
    have h1 : |σ.im| ^ 2 < 1 := by rwa [sq_abs]
    nlinarith [abs_nonneg σ.im]
  have hre_lt : |σ.re| < 12 := by
    have h1 : |σ.re| ^ 2 < 144 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg σ.re]
  let τ : ℂ := if 0 ≤ σ.re then σ else -σ
  have hτ_re : 11 ≤ τ.re ∧ τ.re < 12 := by
    dsimp only [τ]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hre_ge hre_lt; exact ⟨hre_ge, hre_lt⟩
    · push Not at h0
      rw [abs_of_neg h0] at hre_ge hre_lt
      simp only [Complex.neg_re]; exact ⟨by linarith, by linarith⟩
  have hτ_im : |τ.im| < 1 := by
    dsimp only [τ]; split_ifs <;> simpa [abs_neg] using him_lt
  have hτ_sq : τ ^ 2 = 121 + 4 * I := by
    dsimp only [τ]; split_ifs <;> simp [hsq]
  let u : ℂ := (11 + τ) / 2
  let v : ℂ := (11 - τ) / 2
  have huv_sum : Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 σ) +
      Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 (-σ)) =
      Complex.digamma u + Complex.digamma v := by
    have habs : |(10 : ℝ)| = 10 := by norm_num
    rw [habs, jacobiParamA_apply, jacobiParamA_apply]
    dsimp only [u, v, τ]
    split_ifs
    · congr 2 <;> (push_cast; ring)
    · rw [add_comm]; congr 2 <;> (push_cast; ring)
  have huv_mul : u * v = -I := by
    dsimp only [u, v]
    calc (11 + τ) / 2 * ((11 - τ) / 2) = (121 - τ ^ 2) / 4 := by ring
      _ = -I := by rw [hτ_sq]; ring
  have hu_re : 11 ≤ u.re := by
    dsimp only [u]; simp only [Complex.div_ofNat_re, Complex.add_re]; norm_num
    linarith [hτ_re.1]
  have hu_norm_le : ‖u‖ ≤ 13 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im u
    have h2 : u.re < 12 := by
      dsimp only [u]; simp only [Complex.div_ofNat_re, Complex.add_re]; norm_num
      linarith [hτ_re.2]
    have h3 : |u.im| < 1 := by
      dsimp only [u]; simp only [Complex.div_ofNat_im, Complex.add_im, abs_div]
      norm_num; linarith
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  have hu_norm_ge : 11 ≤ ‖u‖ := hu_re.trans (Complex.re_le_norm u)
  have hv_norm_le : ‖v‖ ≤ 1 / 11 := by
    have h1 : ‖u‖ * ‖v‖ = 1 := by rw [← norm_mul, huv_mul, norm_neg, Complex.norm_I]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 11)]
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := fun h0 ↦ Complex.I_ne_zero (neg_eq_zero.mp (by
    have hm := huv_mul; rw [h0, mul_zero] at hm; exact hm.symm))
  have hv_not_neg : ∀ m : ℕ, v ≠ -(m : ℂ) := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact hv_ne (by simpa using hm)
    · have h1 : (1 : ℝ) ≤ ‖v‖ := by
        rw [hm, norm_neg, Complex.norm_natCast]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      linarith
  have hv_inv : v⁻¹ = I * u := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc v * (I * u) = I * (u * v) := by ring
      _ = I * (-I) := by rw [huv_mul]
      _ = 1 := by rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
  have hdig_v : Complex.digamma v = Complex.digamma (v + 1) - I * u := by
    have h1 := Complex.digamma_apply_add_one v hv_not_neg
    rw [hv_inv] at h1; linear_combination -h1
  have hw_re : 1 / 2 ≤ (v + 1).re := by
    have h1 : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have h2 := le_abs_self (-v.re)
    rw [abs_neg] at h2
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hw_norm : ‖v + 1‖ ≤ 13 :=
    (norm_add_le v 1).trans (by rw [norm_one]; linarith)
  have hdu := norm_digamma_le_twenty_six (by linarith) hu_norm_le
  have hdw := norm_digamma_le_twenty_six hw_re hw_norm
  have hγ_norm : ‖2 * (Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 := by
    have h1 := Real.one_half_lt_eulerMascheroniConstant
    have h2 := Real.eulerMascheroniConstant_lt_two_thirds
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hIu_norm : ‖I * u‖ ≤ 13 := by rw [norm_mul, Complex.norm_I, one_mul]; exact hu_norm_le
  have htot_norm : ‖2 * (Real.eulerMascheroniConstant : ℂ) +
      Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 σ) +
      Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 (-σ))‖ ≤ 67 := by
    rw [add_assoc, huv_sum, hdig_v,
      show 2 * (Real.eulerMascheroniConstant : ℂ) +
          (Complex.digamma u + (Complex.digamma (v + 1) - I * u)) =
        (2 * (Real.eulerMascheroniConstant : ℂ) + Complex.digamma u) +
          (Complex.digamma (v + 1) - I * u) by ring]
    have hA := (norm_add_le (2 * (Real.eulerMascheroniConstant : ℂ)) (Complex.digamma u)).trans
      (add_le_add hγ_norm hdu)
    have hB := (norm_sub_le (Complex.digamma (v + 1)) (I * u)).trans (add_le_add hdw hIu_norm)
    exact (norm_add_le _ _).trans (by linarith)
  have h2_val : -(2 : ℂ) ^ (-(((10 : ℝ) : ℂ) + 1)) = -(1 / 2048 : ℂ) := by
    have h1 : (2 : ℂ) ^ (-(((10 : ℝ) : ℂ) + 1)) = ((2 : ℂ) ^ (11 : ℕ))⁻¹ := by
      rw [show -(((10 : ℝ) : ℂ) + 1) = -((11 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast]
    rw [h1]; norm_num
  have hM_norm : ‖jacobiWeylM 10 0 I‖ < 1 := by
    rw [jacobiWeylM_def]
    simp only [lt_irrefl, ↓reduceIte]
    change ‖-(2 : ℂ) ^ (-(((10 : ℝ) : ℂ) + 1)) *
      (2 * (Real.eulerMascheroniConstant : ℂ) +
        Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 σ) +
        Complex.digamma (jacobiParamA (|(10 : ℝ)| : ℝ) 0 (-σ)))‖ < 1
    rw [h2_val, norm_mul, norm_neg, show ‖(1 / 2048 : ℂ)‖ = (1 / 2048 : ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left htot_norm (by positivity)).trans_lt (by norm_num)
  exact (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt hM_norm)

/-- **Disproof of the Unnormalized Formula `(1266)`–`(1267)` on the Canonical Jacobi Operator**:
at `α = 10 ∈ [1, ∞)`, `β = 0 ∈ (-1, 1)`, and `z = -1 + i ∈ ℂ \ ℝ`, for every `γ ∈ (0, π)`, the
Donoghue $m$-operator of `T_{γ,10,0}` strictly differs from the unnormalized rank-one expression in
`main.tex` lines 1266–1268. -/
theorem jacobiOneLC_donoghueM_ne_unnormalized {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi) :
    let h := jacobiHyp2_1 10 0
    let hβ : (0 : ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
    let v₁ : (slMaxOp h).domain := jacobiOneLCFrame1 10 hβ
    let v₂ : (slMaxOp h).domain := jacobiOneLCFrame2 10 hβ
    let hLP := (isLimitPointAtRight_jacobi_iff 10 0).mpr (by simp)
    let hv : IsRealSLLeftBoundaryFrame h v₁ v₂ := isRealSLLeftBoundaryFrame_jacobiOneLCFrame 10 hβ
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) (-1 + I) ≠
      slOneLCUnnormalizedDonoghueRHS hLP hv γ (-1 + I) := by
  intro h hβ v₁ v₂ hLP hv heq
  have hα : (10 : ℝ) ≤ -1 ∨ 1 ≤ (10 : ℝ) := Or.inr (by norm_num)
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hm_I : slOneLCWeylM h v₁ v₂ I = jacobiWeylM 10 0 I :=
    (slOneLCWeylM_and_Sol_jacobi hα hβ (hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp))).1
  obtain ⟨hneI, hneNegI⟩ := slOneLCWeylM_neg_one_add_I_ne_I_of_isNonnegative hLP hv
    (isNonnegative_jacobiOneLCExt_zero hα hβ)
  have hz : (-1 + I : ℂ).im ≠ 0 := by simp
  rcases (donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff hLP hv hγ hz).mp heq with
    h1 | h2 | h3
  · rw [hm_I] at h1
    exact jacobiWeylM_ten_zero_I_im_lt_one.ne h1
  · exact hneNegI h2
  · exact hneI h3

/-! ### 2. Origin Reflection for the Left-Limit-Point / Right-Limit-Circle Regime -/

private lemma slMeasure_jacobi_reflect_eq (α β : ℝ) :
    slMeasure (-((1 : ℝ) : EReal)) (-((-1 : ℝ) : EReal)) (fun x ↦ jacobiR α β (-x)) =
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR β α) := by
  rw [show -((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) by rw [← EReal.coe_neg],
    show -((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) by rw [← EReal.coe_neg, neg_neg],
    show (fun x ↦ jacobiR α β (-x)) = jacobiR β α from funext (jacobiR_neg α β)]

private lemma measurePreserving_jacobi_reflect (α β : ℝ) :
    MeasurePreserving Neg.neg
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR β α))
      (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) :=
  slMeasure_jacobi_reflect_eq α β ▸
    measurePreserving_neg_slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)

/-- **Unitary origin reflection `(Rf)(x) = f(-x)`** (`main.tex` line 1252) identifying
`jacobiHilbert α β` isometrically with `jacobiHilbert β α`. -/
def jacobiReflectLIE (α β : ℝ) : jacobiHilbert α β ≃ₗᵢ[ℂ] jacobiHilbert β α :=
  have hid : (Neg.neg ∘ Neg.neg : ℝ → ℝ) = id := funext neg_neg
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (measurePreserving_jacobi_reflect α β))
    (Lp.compMeasurePreservingₗ ℂ Neg.neg (measurePreserving_jacobi_reflect β α))
    (LinearMap.ext fun g ↦ by
      have h1 := Lp.compMeasurePreserving_comp_apply (E := ℂ) (p := 2) g
        (measurePreserving_jacobi_reflect β α) (measurePreserving_jacobi_reflect α β)
      change Lp.compMeasurePreserving Neg.neg _ (Lp.compMeasurePreserving Neg.neg _ g) = g
      exact h1.symm.trans (by simp only [hid, Lp.compMeasurePreserving_id, AddMonoidHom.id_apply]))
    (LinearMap.ext fun g ↦ by
      have h1 := Lp.compMeasurePreserving_comp_apply (E := ℂ) (p := 2) g
        (measurePreserving_jacobi_reflect α β) (measurePreserving_jacobi_reflect β α)
      change Lp.compMeasurePreserving Neg.neg _ (Lp.compMeasurePreserving Neg.neg _ g) = g
      exact h1.symm.trans (by simp only [hid, Lp.compMeasurePreserving_id, AddMonoidHom.id_apply]))

/-- Almost-everywhere action `(jacobiReflectLIE α β f)(x) = f(-x)` and involutive inverse
`(jacobiReflectLIE α β).symm = jacobiReflectLIE β α`. -/
theorem coeFn_jacobiReflectLIE_and_symm (α β : ℝ) (f : jacobiHilbert α β) :
    ((jacobiReflectLIE α β f : jacobiHilbert β α) : ℝ → ℂ) =ᵐ[
      slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR β α)] (fun x ↦ f (-x)) ∧
    (jacobiReflectLIE α β).symm = jacobiReflectLIE β α := by
  refine ⟨?_, LinearIsometryEquiv.ext fun _ ↦ rfl⟩
  have happ : jacobiReflectLIE α β f =
      Lp.compMeasurePreserving Neg.neg (measurePreserving_jacobi_reflect α β) f := rfl
  rw [happ]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_jacobi_reflect α β)

/-- **Unitary intertwining of `jacobiMaxOp` and `jacobiMinOp` under `x ↦ -x`** (`main.tex` line
1252): `jacobiReflectLIE α β` conjugates `jacobiMaxOp α β` onto `jacobiMaxOp β α` and
`jacobiMinOp α β` onto `jacobiMinOp β α`, transporting all self-adjoint extensions and Donoghue
$m$-operators from the right-limit-point regime `α ∉ (-1, 1), β ∈ (-1, 1)` to the converse
left-limit-point regime `α ∈ (-1, 1), β ∉ (-1, 1)`. -/
theorem jacobiReflectLIE_intertwines_maxOp_and_minOp (α β : ℝ) :
    (∀ g : jacobiHilbert α β,
      g ∈ (jacobiMaxOp α β).domain ↔ jacobiReflectLIE α β g ∈ (jacobiMaxOp β α).domain) ∧
    (∀ g : (jacobiMaxOp α β).domain,
      ∀ hg : jacobiReflectLIE α β g.1 ∈ (jacobiMaxOp β α).domain,
        jacobiMaxOp β α ⟨jacobiReflectLIE α β g.1, hg⟩ =
          jacobiReflectLIE α β (jacobiMaxOp α β g)) ∧
    (∀ g : jacobiHilbert α β,
      g ∈ (jacobiMinOp α β).domain ↔ jacobiReflectLIE α β g ∈ (jacobiMinOp β α).domain) := by
  have hfwd : ∀ (a b : ℝ) (g : (jacobiMaxOp a b).domain),
      ∃ hg : jacobiReflectLIE a b g.1 ∈ (jacobiMaxOp b a).domain,
        jacobiMaxOp b a ⟨jacobiReflectLIE a b g.1, hg⟩ =
          jacobiReflectLIE a b (jacobiMaxOp a b g) := by
    intro a b g
    have ha := jacobiHyp2_1 a b
    have hb := jacobiHyp2_1 b a
    have hsol := isSLQuasiSol_reflect ha (isSLQuasiSol_slMaxRep ha g)
    rw [show -((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) by rw [← EReal.coe_neg],
      show -((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) by rw [← EReal.coe_neg, neg_neg],
      show (fun x ↦ jacobiP a b (-x)) = jacobiP b a from funext (jacobiP_neg a b),
      show (fun x ↦ jacobiQ a b (-x)) = jacobiQ b a from rfl,
      show (fun x ↦ jacobiR a b (-x)) = jacobiR b a from funext (jacobiR_neg a b)] at hsol
    have hmp : MeasurePreserving Neg.neg
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR b a))
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR a b)) :=
      slMeasure_jacobi_reflect_eq a b ▸
        measurePreserving_neg_slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR a b)
    have hae_g : (fun x ↦ slMaxRep0 ha g (-x)) =ᵐ[
        slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR b a)]
        ((jacobiReflectLIE a b g.1 : jacobiHilbert b a) : ℝ → ℂ) := by
      have h1 := (slMaxRep0_ae_eq ha g).comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae
      exact h1.trans (coeFn_jacobiReflectLIE_and_symm a b g.1).1.symm
    have hae_Tg : (fun x ↦ ((jacobiMaxOp a b g : jacobiHilbert a b) : ℝ → ℂ) (-x)) =ᵐ[
        slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR b a)]
        ((jacobiReflectLIE a b (jacobiMaxOp a b g) : jacobiHilbert b a) : ℝ → ℂ) :=
      (coeFn_jacobiReflectLIE_and_symm a b (jacobiMaxOp a b g)).1.symm
    have hsol' := hsol.congr_rhs hb hae_Tg
    have hg_dom : jacobiReflectLIE a b g.1 ∈ (jacobiMaxOp b a).domain :=
      (mem_slMaxOp_domain_iff hb _).mpr ⟨_, _, _, hsol', hae_g⟩
    exact ⟨hg_dom, slMaxOp_apply_eq_of_isSLQuasiSol hb
      (g := ⟨jacobiReflectLIE a b g.1, hg_dom⟩) hsol' hae_g⟩
  have hmax_iff : ∀ a b (g : jacobiHilbert a b),
      g ∈ (jacobiMaxOp a b).domain ↔ jacobiReflectLIE a b g ∈ (jacobiMaxOp b a).domain := by
    intro a b g
    refine ⟨fun hg ↦ (hfwd a b ⟨g, hg⟩).1, fun hg ↦ ?_⟩
    obtain ⟨hg', _⟩ := hfwd b a ⟨jacobiReflectLIE a b g, hg⟩
    rwa [← (coeFn_jacobiReflectLIE_and_symm a b g).2,
      LinearIsometryEquiv.symm_apply_apply] at hg'
  refine ⟨hmax_iff α β, fun g _ ↦ (hfwd α β g).2, ?_⟩
  have hmin_fwd : ∀ (a b : ℝ) {g : jacobiHilbert a b},
      g ∈ (jacobiMinOp a b).domain → jacobiReflectLIE a b g ∈ (jacobiMinOp b a).domain := by
    intro a b g hg
    have ha := jacobiHyp2_1 a b
    have hb := jacobiHyp2_1 b a
    have hg_adj : g ∈ (slMaxOp ha)†.domain := by
      rwa [adjoint_slMaxOp ha, ← jacobiMinOp_def]
    have hd_max : Dense ((slMaxOp ha).domain : Set (jacobiHilbert a b)) :=
      (dense_slMinOp_domain ha).mono (slMinOp_le_slMaxOp ha).1
    have hR_adj : jacobiReflectLIE a b g ∈ (slMaxOp hb)†.domain := by
      refine LinearPMap.mem_adjoint_domain_of_exists _
        ⟨jacobiReflectLIE a b ((slMaxOp ha)† ⟨g, hg_adj⟩), fun y ↦ ?_⟩
      let x_dom : (jacobiMaxOp a b).domain :=
        ⟨jacobiReflectLIE b a y.1, (hmax_iff b a y.1).mp y.2⟩
      have hy_eq : (y : jacobiHilbert b a) = jacobiReflectLIE a b x_dom.1 := by
        dsimp only [x_dom]
        rw [← (coeFn_jacobiReflectLIE_and_symm a b g).2,
          LinearIsometryEquiv.apply_symm_apply]
      have hTy : slMaxOp hb y = jacobiReflectLIE a b (jacobiMaxOp a b x_dom) := by
        have hx_dom : jacobiReflectLIE a b x_dom.1 ∈ (jacobiMaxOp b a).domain :=
          hy_eq ▸ y.2
        have heq := (hfwd a b x_dom).2
        have hsub : (⟨jacobiReflectLIE a b x_dom.1, hx_dom⟩ : (jacobiMaxOp b a).domain) = y :=
          Subtype.ext hy_eq.symm
        exact (congrArg (jacobiMaxOp b a) hsub).symm.trans heq
      rw [hy_eq, hTy, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
      exact LinearPMap.adjoint_isFormalAdjoint hd_max ⟨g, hg_adj⟩ x_dom
    rwa [adjoint_slMaxOp hb, ← jacobiMinOp_def] at hR_adj
  intro g
  refine ⟨hmin_fwd α β, fun hg ↦ ?_⟩
  have hg' := hmin_fwd β α hg
  rwa [← (coeFn_jacobiReflectLIE_and_symm α β g).2,
    LinearIsometryEquiv.symm_apply_apply] at hg'

/-! ### 3. Public Disproofs of Asymptotic Statement Discrepancies in `(6.5)` -/

/-- **Disproof of the `x ↓ -1` leading signs printed in `(6.5)` (`main.tex` lines 1040–1041)**:
because `jacobiZeroSol2 α β x < 0` on `(-1, 0)`,
1. at `β = 0`, `jacobiZeroSol2 α 0 x - (-2 ^ (-1 - α) * Real.log (1 + x))` is *not* `O(1)` as
   `x ↓ -1` (the actual leading term is `+2 ^ (-1 - α) * Real.log (1 + x)`, proved in
   `jacobiZeroSol2_asymptotics_left`);
2. for every `β ∈ (0, 1)` (more generally `0 < β`), there exists *no* `r = O(1 + x)` such that
   `jacobiZeroSol2 α β x - 2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x) = O(1)` as `x ↓ -1`
   (the actual leading term is `-2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β)`, proved in
   `jacobiZeroSol2_asymptotics_left`). -/
theorem jacobiZeroSol2_left_sign_disproof (α : ℝ) :
    (¬ ((fun x ↦ jacobiZeroSol2 α 0 x - (-2 ^ (-1 - α) * Real.log (1 + x)))
        =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun _ ↦ (1 : ℝ)))) ∧
    (∀ {β : ℝ}, 0 < β →
      ¬ ∃ r : ℝ → ℝ,
        r =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x ↦ 1 + x) ∧
        (fun x ↦ jacobiZeroSol2 α β x - 2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x))
          =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun _ ↦ (1 : ℝ))) := by
  have h1_add : Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin (-1) (Set.Ioi (-1)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    have hc : Continuous (fun x : ℝ ↦ 1 + x) := continuous_const.add continuous_id
    have h0 : Tendsto (fun x : ℝ ↦ 1 + x) (𝓝 (-1)) (𝓝 0) := by simpa using hc.tendsto (-1)
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (by linarith [mem_Ioi.mp hx]))
  have : (nhdsWithin (-1 : ℝ) (Set.Ioi (-1))).NeBot := nhdsWithin_Ioi_neBot le_rfl
  refine ⟨fun hbad ↦ ?_, fun {β} hβ_pos ⟨r, hr, hbad⟩ ↦ ?_⟩
  · have hgood := (jacobiZeroSol2_asymptotics_left α).1
    have hdiff : (fun x : ℝ ↦ 2 * (2 : ℝ) ^ (-1 - α) * Real.log (1 + x))
        =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun _ ↦ (1 : ℝ)) :=
      (hbad.sub hgood).congr'
        (Eventually.of_forall fun x ↦ by ring)
        (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨C, hC⟩ := hdiff.bound
    have hc_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (-1 - α) :=
      mul_pos two_pos (Real.rpow_pos_of_pos two_pos _)
    have htop : Tendsto (fun x : ℝ ↦ -(2 * (2 : ℝ) ^ (-1 - α) * Real.log (1 + x)))
        (nhdsWithin (-1) (Set.Ioi (-1))) atTop := by
      have h1 := Tendsto.const_mul_atTop hc_pos
        (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_add))
      exact h1.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
    obtain ⟨x, hxC, hx_gt⟩ := (hC.and (htop.eventually_gt_atTop (max C 0 + 1))).exists
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hxC
    linarith [le_abs_self (-(2 * (2 : ℝ) ^ (-1 - α) * Real.log (1 + x))), abs_neg
      (2 * (2 : ℝ) ^ (-1 - α) * Real.log (1 + x)), le_max_left C 0]
  · have hr0 : Tendsto r (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
      hr.trans_tendsto (h1_add.mono_right nhdsWithin_le_nhds)
    have hr_half : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), 1 / 2 ≤ 1 + r x := by
      filter_upwards [hr0.eventually (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2))] with x hx using by linarith [hx.1]
    have hev_neg : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), x ∈ Set.Ioo (-1 : ℝ) 0 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x h1 h2 using ⟨h1, h2⟩
    obtain ⟨C, hC⟩ := hbad.bound
    have hc_pos : 0 < (1 / 2) * 2 ^ (-1 - α) * β⁻¹ :=
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) (inv_pos.mpr hβ_pos)
    have hpow_top : Tendsto (fun x : ℝ ↦ ((1 / 2) * 2 ^ (-1 - α) * β⁻¹) * (1 + x) ^ (-β))
        (nhdsWithin (-1) (Set.Ioi (-1))) atTop := by
      refine Tendsto.const_mul_atTop hc_pos ?_
      have hinv := (tendsto_rpow_atTop hβ_pos).comp (tendsto_inv_nhdsGT_zero.comp h1_add)
      refine hinv.congr' ?_
      filter_upwards [hev_neg] with x hx
      dsimp only [Function.comp_apply]
      rw [Real.inv_rpow (by linarith [hx.1]), Real.rpow_neg (by linarith [hx.1])]
    obtain ⟨x, ⟨⟨hxC, hrx⟩, hx_oo⟩, hx_gt⟩ :=
      (((hC.and hr_half).and hev_neg).and (hpow_top.eventually_gt_atTop (max C 0 + 1))).exists
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hxC
    have hy_neg := (jacobiZeroSol2_pos_and_neg α β).2 x hx_oo
    have hterm_pos : 0 < 2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.mpr hβ_pos))
        (Real.rpow_pos_of_pos (by linarith [hx_oo.1]) _)
    have hge : ((1 / 2) * 2 ^ (-1 - α) * β⁻¹) * (1 + x) ^ (-β) ≤
        -(jacobiZeroSol2 α β x - 2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x)) := by
      nlinarith
    have habs := le_abs_self
      (-(jacobiZeroSol2 α β x - 2 ^ (-1 - α) * β⁻¹ * (1 + x) ^ (-β) * (1 + r x)))
    rw [abs_neg] at habs
    linarith [le_max_left C 0]

/-- **Disproof of the `O(1)` remainder at `α = 1` in `(6.5)` (`main.tex` line 1041)**:
at `α = 1, β = 0`, `y_{2,1,0}(x) = (1/2)((1 - x)⁻¹ - 1) - (1/4) ln(1 - x) + (1/4) ln(1 + x)` on
`(0, 1)`, so there exists *no* `r = O(1 - x)` such that
`jacobiZeroSol2 1 0 x - 2 ^ (-1 - 0) * 1⁻¹ * (1 - x) ^ (-1) * (1 + r x) = O(1)` as `x ↑ 1` (the
sharp remainder is `O(|ln(1 - x)| + 1)`, proved in `jacobiZeroSol2_asymptotics_right`). -/
theorem jacobiZeroSol2_alpha_one_remainder_disproof :
    ¬ ∃ r : ℝ → ℝ,
      r =O[nhdsWithin 1 (Set.Iio 1)] (fun x ↦ 1 - x) ∧
      (fun x ↦ jacobiZeroSol2 1 0 x - 2 ^ (-1 - (0 : ℝ)) * (1 : ℝ)⁻¹ * (1 - x) ^ (-(1 : ℝ)) *
        (1 + r x)) =O[nhdsWithin 1 (Set.Iio 1)] (fun _ ↦ (1 : ℝ)) := by
  rintro ⟨r, hr, hbad⟩
  have : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot := nhdsWithin_Iio_neBot le_rfl
  have hev_01 : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1), x ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with x h1 h2 using ⟨h1, h2⟩
  have hexact : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      jacobiZeroSol2 1 0 x =
        (1 / 2) * (1 - x)⁻¹ - 1 / 2 - (1 / 4) * Real.log (1 - x) + (1 / 4) * Real.log (1 + x) := by
    intro x hx
    let F : ℝ → ℝ := fun t ↦
      (1 / 2) * (1 - t)⁻¹ - (1 / 4) * Real.log (1 - t) + (1 / 4) * Real.log (1 + t)
    have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
      rw [Set.uIcc_of_le hx.1.le]; exact Icc_subset_Ioo (by norm_num) hx.2
    have hi : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-1 - (1 : ℝ)) * (1 + t) ^ (-1 - (0 : ℝ)))
        volume 0 x :=
      ((continuousOn_inv_jacobiP 1 0).mono hsub |>.congr fun t ht ↦ by
        rw [jacobiP_apply, mul_inv, ← Real.rpow_neg (sub_pos.mpr (hsub ht).2).le,
          ← Real.rpow_neg (by linarith [(hsub ht).1])]
        congr 2 <;> ring).intervalIntegrable (μ := volume)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt F ((1 - t) ^ (-1 - (1 : ℝ)) * (1 + t) ^ (-1 - (0 : ℝ))) t := fun t ht ↦ by
      have ht_oo := hsub ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht_oo.2
      have ht1 : 0 < 1 + t := by linarith [ht_oo.1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
        refine (((hasDerivAt_id t).const_sub 1).inv h1t.ne').congr_deriv ?_
        dsimp only [id]; field_simp [h1t.ne']
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
        refine ((Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
        ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
        refine ((Real.hasDerivAt_log ht1.ne').comp t ((hasDerivAt_id t).const_add 1)).congr_deriv ?_
        ring
      refine (((hd1.const_mul (1 / 2)).sub (hd2.const_mul (1 / 4))).add
        (hd3.const_mul (1 / 4))).congr_deriv ?_
      rw [show (-1 - (1 : ℝ)) = -2 by norm_num, show (-1 - (0 : ℝ)) = -1 by norm_num,
        Real.rpow_neg h1t.le, Real.rpow_two, Real.rpow_neg_one]
      field_simp [h1t.ne', ht1.ne']
      ring
    rw [jacobiZeroSol2_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    dsimp only [F]
    rw [sub_zero, add_zero, inv_one, Real.log_one]
    ring
  have hr_bdd : (fun x : ℝ ↦ (1 / 2) * (1 - x)⁻¹ * r x) =O[nhdsWithin 1 (Set.Iio 1)]
      (fun _ ↦ (1 : ℝ)) := by
    obtain ⟨C, hC⟩ := hr.bound
    refine IsBigO.of_bound ((1 / 2) * max C 0) ?_
    filter_upwards [hC, hev_01] with x hxC hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1x] at hxC
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (inv_pos.mpr h1x), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc (1 - x)⁻¹ * |r x| ≤ (1 - x)⁻¹ * (max C 0 * (1 - x)) :=
          mul_le_mul_of_nonneg_left (hxC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            h1x.le)) (inv_pos.mpr h1x).le
      _ = max C 0 := by field_simp [h1x.ne']
  have hlog_bdd : (fun x : ℝ ↦ -1 / 2 + (1 / 4) * Real.log (1 + x)) =O[nhdsWithin 1 (Set.Iio 1)]
      (fun _ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hev_01] with x hx
    have hx1 : 1 < 1 + x := by linarith [hx.1]
    have hx2 : 1 + x < 2 := by linarith [hx.2]
    have hl0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg hx1.le
    have hl1 : Real.log (1 + x) ≤ 1 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlog_sub : (fun x : ℝ ↦ -(1 / 4) * Real.log (1 - x)) =O[nhdsWithin 1 (Set.Iio 1)]
      (fun _ ↦ (1 : ℝ)) := by
    refine ((hbad.add hr_bdd).sub hlog_bdd).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev_01] with x hx
    rw [hexact x hx, show (-1 - (0 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
      inv_one]
    ring
  obtain ⟨C, hC⟩ := hlog_sub.bound
  have h1_sub : Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    have hc : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
    have h0 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 0) := by simpa using hc.tendsto 1
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr
            (sub_pos.mpr (mem_Iio.mp hx)))
  have htop : Tendsto (fun x : ℝ ↦ -(1 / 4) * Real.log (1 - x))
      (nhdsWithin 1 (Set.Iio 1)) atTop := by
    have h1 := Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1_sub))
    exact h1.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
  obtain ⟨x, hxC, hx_gt⟩ := (hC.and (htop.eventually_gt_atTop (max C 0 + 1))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hxC
  linarith [le_abs_self (-(1 / 4) * Real.log (1 - x)), le_max_left C 0]

end Papers.arxiv_2110_15913

end
