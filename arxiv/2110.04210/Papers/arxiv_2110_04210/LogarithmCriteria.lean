/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FrobeniusCommutator
public import PaperLib.Analysis.Matrix.UnitaryLog

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Papers.arxiv_2110_04210.LogarithmAppendix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal

/-!
# Special Unitary Logarithm Trace Bounds, Criterion, and Witnesses (`arXiv:2110.04210`)

Formalization of the Jensen–`\arccos` trace bounds, dimension threshold `d ≥ ⌈40 / r²⌉`, special
unitary logarithm criterion `log(U) ∈ su(d)`, threshold tightness witness (`U = exp(2πi/d) • 1`),
`Fin 40` non-diagonal witness, and Section 3 `centerBall` logarithm refutation in `SU(d)`
(`d ≥ 80`) from `Paper.tex` (Appendix 5.3 ``, lines
1580–1816, and Section 3, line 351), built over `PaperLib.Analysis.Matrix.UnitaryLog`,
`PaperLib.Analysis.Matrix.FrobeniusCommutator`, and
`Papers.arxiv_2110_04210.LogarithmAppendix`.

## Main declarations

- **Jensen–$\arccos$ trace bounds**:
  `Papers.arxiv_2110_04210.norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog`,
  `Papers.arxiv_2110_04210.norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog_fin`,
  `Papers.arxiv_2110_04210.norm_trace_log_div_two_pi_I_lt_arccos`,
  `Papers.arxiv_2110_04210.norm_trace_log_div_two_pi_I_lt_arccos_fin`.
- **Dimension threshold and special unitary criterion**:
  `Papers.arxiv_2110_04210.two_mul_sqrt_mul_sin_pi_div_lt_of_ceil_le`,
  `Papers.arxiv_2110_04210.one_lt_div_two_pi_mul_arccos_of_ceil_le`,
  `Papers.arxiv_2110_04210.norm_trace_log_div_two_pi_I_lt_one`,
  `Papers.arxiv_2110_04210.norm_trace_log_div_two_pi_I_lt_one_fin`,
  `Papers.arxiv_2110_04210.log_mem_su_of_frobenius_norm_lt`,
  `Papers.arxiv_2110_04210.specialUnitary_log_mem_su_fin`.
- **Tightness, Section 3 `centerBall` refutation, and positive `Fin 40` witness**:
  `Papers.arxiv_2110_04210.specialUnitaryGroup_log_threshold_tightness`,
  `Papers.arxiv_2110_04210.exists_mem_centerBall_specialUnitary_log_notMem_su`,
  `Papers.arxiv_2110_04210.not_forall_mem_centerBall_specialUnitary_log_mem_su`,
  `Papers.arxiv_2110_04210.centerBall_log_notMem_su_fin_80`,
  `Papers.arxiv_2110_04210.specialUnitaryGroup_log_witness_fin_40`.

## Source correspondence

- `Paper.tex`, Appendix 5.3 (``, lines 1580–1816):
  - First trace bound lemma (lines 1582–1665):
    `norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog`,
    `norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog_fin`.
  - Second trace bound lemma (lines 1667–1685):
    `norm_trace_log_div_two_pi_I_lt_arccos`, `norm_trace_log_div_two_pi_I_lt_arccos_fin`.
  - Third trace bound lemma (lines 1689–1773):
    `two_mul_sqrt_mul_sin_pi_div_lt_of_ceil_le`,
    `one_lt_div_two_pi_mul_arccos_of_ceil_le`,
    `norm_trace_log_div_two_pi_I_lt_one`, `norm_trace_log_div_two_pi_I_lt_one_fin`.
  - Final special unitary theorem (lines 1782–1793):
    `log_mem_su_of_frobenius_norm_lt`, `specialUnitary_log_mem_su_fin`.
  - Tightness remark (lines 1794–1815): `specialUnitaryGroup_log_threshold_tightness`.
  - Positive non-diagonal witness (`Fin 40`): `specialUnitaryGroup_log_witness_fin_40`.
- `Paper.tex`, Section 3 (line 351):
  `exists_mem_centerBall_specialUnitary_log_notMem_su`,
  `not_forall_mem_centerBall_specialUnitary_log_mem_su`,
  `centerBall_log_notMem_su_fin_80`.

## Formalization Notes

- `Paper.tex` lines 1582–1685 omit `d > 0` (`[Nonempty N]` / `[NeZero d]`), which guards
  `/ (2 * d)` and is required for the strict inequality on line 1678.
- `Paper.tex` line 351 notes `\log(U) \in \mathfrak{su}(d)` fails on
  `\mathcal{B}_{\mathrm{SU}(d)}`; `centerBall_log_notMem_su_fin_80` witnesses this in `SU(80)`
  (and all `d ≥ 80`).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2110_04210

/-! ### Private Norm, Diagonal, and Spectral Helpers -/

section FrobeniusNormNonnegHelper

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_nonneg {N : Type*} [Fintype N] (A : Matrix N N ℂ) : 0 ≤ ‖A‖ :=
  norm_nonneg A

private lemma frobenius_norm_sq_eq_sum {N : Type*} [Fintype N] (A : Matrix N N ℂ) :
    ‖A‖ ^ 2 = ∑ i : N, ∑ j : N, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.normSq_eq_norm_sq _

end FrobeniusNormNonnegHelper

section L2OpBridge

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_frobenius {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) :
    ‖A‖ ≤ @Norm.norm (Matrix N N ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let nF : ℝ := @Norm.norm (Matrix N N ℂ) Matrix.frobeniusNormedAddCommGroup.toNorm A
  have hnF_nonneg : 0 ≤ nF := frobenius_norm_nonneg A
  have hfrob : nF ^ 2 = ∑ i : N, ∑ j : N, ‖A i j‖ ^ 2 := frobenius_norm_sq_eq_sum A
  refine (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).opNorm_le_bound hnF_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnF_nonneg (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc
    ∑ i : N, ‖∑ j : N, A i j * x.ofLp j‖ ^ 2
        ≤ ∑ i : N, (∑ j : N, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsum : ‖∑ j : N, A i j * x.ofLp j‖ ≤ ∑ j : N, ‖A i j‖ * ‖x.ofLp j‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
          exact pow_le_pow_left₀ (norm_nonneg _) hsum 2
    _ ≤ ∑ i : N, (∑ j : N, ‖A i j‖ ^ 2) * (∑ j : N, ‖x.ofLp j‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
    _ = (∑ i : N, ∑ j : N, ‖A i j‖ ^ 2) * (∑ j : N, ‖x.ofLp j‖ ^ 2) := by
          rw [← Finset.sum_mul]
    _ = nF ^ 2 * ∑ j : N, ‖x.ofLp j‖ ^ 2 := by rw [hfrob]

end L2OpBridge

open scoped Matrix.Norms.Frobenius

section Helpers

open Matrix

private lemma frobenius_det_eq_exp_trace_log {N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℂ} (hM : ‖M - 1‖ < 1) :
    M.det = Complex.exp (NormedSpace.log M).trace := by
  have hM_op : @Norm.norm (Matrix N N ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm (M - 1) < 1 :=
    (l2_opNorm_le_frobenius (M - 1)).trans_lt hM
  exact Matrix.det_eq_exp_trace_log_of_l2_opNorm_sub_one_lt_one hM_op

private lemma frobenius_trace_log_exp_ofReal_mul_I_smul_one {N : Type*}
    [Fintype N] [DecidableEq N] {θ : ℝ} (hθ : |θ| < Real.pi / 3) :
    (NormedSpace.log (Complex.exp ((θ : ℂ) * Complex.I) • (1 : Matrix N N ℂ))).trace =
      (Fintype.card N : ℂ) * ((θ : ℂ) * Complex.I) :=
  Matrix.trace_log_exp_ofReal_mul_I_smul_one hθ

private lemma isStarNormal_of_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.u N) : IsStarNormal X :=
  ⟨by
    rw [Commute, SemiconjBy, star_eq_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX, neg_mul, mul_neg]⟩

private lemma coe_toUnits_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) :
    ((Unitary.toUnits V : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = (V : Matrix N N ℂ) := rfl

private lemma coe_toUnits_inv_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) :
    (((Unitary.toUnits V)⁻¹ : (Matrix N N ℂ)ˣ) : Matrix N N ℂ) = (V : Matrix N N ℂ)ᴴ := rfl

private lemma spectrum_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    spectrum ℂ ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) = spectrum ℂ A := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    spectrum.units_conjugate' (a := A) (u := Unitary.toUnits V)

private lemma exp_conj_unitary {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) (A : Matrix N N ℂ) :
    NormedSpace.exp ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) =
      (V : Matrix N N ℂ)ᴴ * NormedSpace.exp A * (V : Matrix N N ℂ) := by
  simpa only [coe_toUnits_unitary, coe_toUnits_inv_unitary] using
    Matrix.exp_units_conj' (Unitary.toUnits V) A

private lemma conj_unitary_mem_u {N : Type*} [Fintype N] [DecidableEq N]
    (V : unitaryGroup N ℂ) {X : Matrix N N ℂ} (hX : X ∈ LieAlgebra.Unitary.u N) :
    (V : Matrix N N ℂ)ᴴ * X * (V : Matrix N N ℂ) ∈ LieAlgebra.Unitary.u N := by
  rw [LieAlgebra.Unitary.mem_u, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_u hX]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma abs_le_pi_div_two_of_cos_nonneg {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hcos : 0 ≤ Real.cos θ) :
    |θ| ≤ Real.pi / 2 := by
  by_contra! hlt
  have hmem1 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hmem2 : |θ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg θ, abs_le.mpr ⟨hθ.1.le, hθ.2⟩⟩
  have hlt_cos := Real.strictAntiOn_cos hmem1 hmem2 hlt
  rw [Real.cos_pi_div_two, Real.cos_abs] at hlt_cos
  linarith

private lemma unitary_diagonalization_coe {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) [IsStarNormal A] :
    ∃ (V : unitaryGroup N ℂ) (d : N → ℂ),
      (V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ) = diagonal d ∧
      A = (V : Matrix N N ℂ) * diagonal d * (V : Matrix N N ℂ)ᴴ := by
  obtain ⟨Vmat, hVmem, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let V : unitaryGroup N ℂ := ⟨Vmat, hVmem⟩
  have hleft : (V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hVmem
  have hd' : (V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ) = diagonal d := by
    simpa only [V, star_eq_conjTranspose] using hd
  refine ⟨V, d, hd', ?_⟩
  calc
    A = ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) * A *
          ((V : Matrix N N ℂ) * (V : Matrix N N ℂ)ᴴ) := by
          rw [hleft, Matrix.one_mul, Matrix.mul_one]
    _ = (V : Matrix N N ℂ) * ((V : Matrix N N ℂ)ᴴ * A * (V : Matrix N N ℂ)) *
          (V : Matrix N N ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = (V : Matrix N N ℂ) * diagonal d * (V : Matrix N N ℂ)ᴴ := by rw [hd']

private lemma diag_of_mem_u_eq_ofReal_mul_I {N : Type*} [Fintype N] [DecidableEq N]
    {X : Matrix N N ℂ} (hXu : X ∈ LieAlgebra.Unitary.u N) :
    ∃ (W : unitaryGroup N ℂ) (α : N → ℝ),
      (W : Matrix N N ℂ)ᴴ * X * (W : Matrix N N ℂ) = diagonal (fun i ↦ (α i : ℂ) * Complex.I) ∧
      X = (W : Matrix N N ℂ) * diagonal (fun i ↦ (α i : ℂ) * Complex.I) *
        (W : Matrix N N ℂ)ᴴ := by
  have : IsStarNormal X := isStarNormal_of_mem_u hXu
  obtain ⟨W, eig, hWdiag, hX_eq⟩ := unitary_diagonalization_coe X
  have hD_u : diagonal eig ∈ LieAlgebra.Unitary.u N := by
    rw [← hWdiag]
    exact conj_unitary_mem_u W hXu
  let α : N → ℝ := fun i ↦ (eig i).im
  have heig_eq : eig = fun i ↦ (α i : ℂ) * Complex.I := funext fun i ↦ by
    have hre := LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u hD_u i
    rw [diagonal_apply_eq] at hre
    exact Complex.ext (by simp [hre]) (by simp [α])
  exact ⟨W, α, heig_eq ▸ hWdiag, heig_eq ▸ hX_eq⟩

private lemma norm_sq_exp_ofReal_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linarith

private lemma forty_le_of_ceil_le {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {d : ℕ}
    (hd : Nat.ceil (40 / r ^ 2) ≤ d) : 40 ≤ d := by
  have hr_pos : 0 < r := hr.1
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have h40_le_div : 40 ≤ 40 / r ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]
    nlinarith
  exact_mod_cast h40_le_div.trans (Nat.ceil_le.mp hd)

end Helpers

/-! ### 1. Jensen–`arccos` Trace Bounds -/

section JensenArccosBounds

open Matrix

/-- Jensen–`\arccos` trace bound for a skew-Hermitian principal logarithm `X` of `U` whose
eigenvalues satisfy `0 ≤ z.re`. -/
theorem norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog
    {N : Type*} [Fintype N] [DecidableEq N]
    {U : Matrix.unitaryGroup N ℂ} {X : Matrix N N ℂ} (hXu : X ∈ LieAlgebra.Unitary.u N)
    (hXlog : Matrix.IsPrincipalLog (U : Matrix N N ℂ) X)
    (hre : ∀ z ∈ spectrum ℂ (U : Matrix N N ℂ), 0 ≤ z.re) :
    ‖X.trace / ((2 * Real.pi : ℂ) * Complex.I)‖ ≤
      (Fintype.card N : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N)) ∧
    (Fintype.card N : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N)) ≤
      (Fintype.card N : ℝ) / 4 := by
  rcases isEmpty_or_nonempty N with hN | hN
  · simp [Matrix.trace_eq_zero_of_isEmpty]
  · obtain ⟨hXexp, hXspec⟩ := (isPrincipalLog_iff (U : Matrix N N ℂ) X).mp hXlog
    obtain ⟨V, θ, hVdiag, hX_eq⟩ := diag_of_mem_u_eq_ofReal_mul_I hXu
    have hV_mul : (V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp V.2
    have hθ_Ioc : ∀ i : N, θ i ∈ Set.Ioc (-Real.pi) Real.pi := fun i ↦ by
      have hmem : ((θ i : ℂ) * Complex.I) ∈ spectrum ℂ X := by
        rw [← spectrum_conj_unitary V, hVdiag, spectrum_diagonal]
        exact ⟨i, rfl⟩
      simpa using hXspec _ hmem
    have hU_conj : (V : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (V : Matrix N N ℂ) =
        diagonal (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)) := by
      rw [← hXexp, ← exp_conj_unitary V X, hVdiag, exp_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      simp [Complex.exp_eq_exp_ℂ]
    have hθ_half : ∀ i : N, θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun i ↦ by
      have hmem : Complex.exp ((θ i : ℂ) * Complex.I) ∈ spectrum ℂ (U : Matrix N N ℂ) := by
        rw [← spectrum_conj_unitary V, hU_conj, spectrum_diagonal]
        exact ⟨i, rfl⟩
      have hcos : 0 ≤ Real.cos (θ i) := by
        simpa [Complex.exp_ofReal_mul_I_re] using hre _ hmem
      exact abs_le.mp (abs_le_pi_div_two_of_cos_nonneg (hθ_Ioc i) hcos)
    let d : ℝ := (Fintype.card N : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have htr : X.trace = ((∑ i : N, θ i : ℝ) : ℂ) * Complex.I := by
      calc
        X.trace = ((V : Matrix N N ℂ) * diagonal (fun i ↦ (θ i : ℂ) * Complex.I) *
              (V : Matrix N N ℂ)ᴴ).trace := by rw [hX_eq]
        _ = ((V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) *
              diagonal (fun i ↦ (θ i : ℂ) * Complex.I)).trace := Matrix.trace_mul_cycle _ _ _
        _ = (diagonal (fun i ↦ (θ i : ℂ) * Complex.I)).trace := by rw [hV_mul, Matrix.one_mul]
        _ = ((∑ i : N, θ i : ℝ) : ℂ) * Complex.I := by
            simp only [trace_diagonal, Complex.ofReal_sum, Finset.sum_mul]
    have hnorm_tr : ‖X.trace / ((2 * Real.pi : ℂ) * Complex.I)‖ =
        d / (2 * Real.pi) * |((∑ i : N, θ i) / d)| := by
      have hdiv : X.trace / ((2 * Real.pi : ℂ) * Complex.I) =
          (((∑ i : N, θ i) / (2 * Real.pi) : ℝ) : ℂ) := by
        rw [htr, Complex.ofReal_div]
        push_cast
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast h2pi_pos.ne'
        field_simp
      rw [hdiv, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2pi_pos,
        abs_div, abs_of_pos hd_pos]
      field_simp
    have hdiag_sub : (V : Matrix N N ℂ)ᴴ * ((U : Matrix N N ℂ) - 1) * (V : Matrix N N ℂ) =
        diagonal (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I) - 1) := by
      calc
        (V : Matrix N N ℂ)ᴴ * ((U : Matrix N N ℂ) - 1) * (V : Matrix N N ℂ)
            = (V : Matrix N N ℂ)ᴴ * (U : Matrix N N ℂ) * (V : Matrix N N ℂ) -
              (V : Matrix N N ℂ)ᴴ * (V : Matrix N N ℂ) := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        _ = diagonal (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)) - 1 := by
              rw [hU_conj, hV_mul]
        _ = diagonal (fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I) - 1) := by
              rw [← diagonal_one, ← diagonal_sub]
    have hfrob_sq : ‖(U : Matrix N N ℂ) - 1‖ ^ 2 = 2 * d - 2 * ∑ i : N, Real.cos (θ i) := by
      have hconj : ‖(V : Matrix N N ℂ)ᴴ * ((U : Matrix N N ℂ) - 1) * (V : Matrix N N ℂ)‖ =
          ‖(U : Matrix N N ℂ) - 1‖ := by
        have h := frobenius_norm_unitary_conj V⁻¹ ((U : Matrix N N ℂ) - 1)
        simpa only [UnitaryGroup.inv_val, star_eq_conjTranspose,
          conjTranspose_conjTranspose] using h
      rw [← hconj, hdiag_sub, frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2]
      simp_rw [norm_sq_exp_ofReal_mul_I_sub_one, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have havg_cos : 1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d) =
        (∑ i : N, Real.cos (θ i)) / d := by
      rw [hfrob_sq]
      field_simp
      ring
    let θ_avg : ℝ := (∑ i : N, θ i) / d
    have hjensen : (∑ i : N, Real.cos (θ i)) / d ≤ Real.cos θ_avg := by
      have hw_sum : ∑ _i : N, d⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hd_pos.ne'
      have h := strictConcaveOn_cos_Icc.concaveOn.le_map_sum
        (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum (fun i _ ↦ hθ_half i)
      simpa only [θ_avg, smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div] using h
    have hθ_avg_le : |θ_avg| ≤ Real.pi / 2 := by
      calc
        |θ_avg| = |∑ i : N, θ i| / d := by rw [abs_div, abs_of_pos hd_pos]
        _ ≤ (∑ i : N, |θ i|) / d := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ (∑ _i : N, Real.pi / 2) / d := by
            gcongr with i _
            exact abs_le.mpr (hθ_half i)
        _ = Real.pi / 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change d * (Real.pi / 2) / d = Real.pi / 2
            field_simp
    have harccos_ge : |θ_avg| ≤ Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d)) := by
      have hle_cos : 1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d) ≤ Real.cos |θ_avg| := by
        rw [Real.cos_abs, havg_cos]
        exact hjensen
      have hle_one : Real.cos |θ_avg| ≤ 1 := Real.cos_le_one _
      have hge_neg_one : -1 ≤ 1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d) := by
        rw [havg_cos]
        have hnonneg : 0 ≤ (∑ i : N, Real.cos (θ i)) / d := div_nonneg
          (Finset.sum_nonneg fun i _ ↦ Real.cos_nonneg_of_mem_Icc (hθ_half i)) hd_pos.le
        linarith
      have harc := Real.arccos_le_arccos hle_cos
      have hcos_eq : Real.arccos (Real.cos |θ_avg|) = |θ_avg| :=
        Real.arccos_cos (abs_nonneg _) (hθ_avg_le.trans (by linarith [Real.pi_pos]))
      rwa [hcos_eq] at harc
    have harccos_le : Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d)) ≤ Real.pi / 2 := by
      rw [Real.arccos_le_pi_div_two, havg_cos]
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦
        Real.cos_nonneg_of_mem_Icc (hθ_half i)) hd_pos.le
    refine ⟨?_, ?_⟩
    · rw [hnorm_tr]
      exact mul_le_mul_of_nonneg_left harccos_ge (div_nonneg hd_pos.le h2pi_pos.le)
    · calc
        d / (2 * Real.pi) * Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * d))
            ≤ d / (2 * Real.pi) * (Real.pi / 2) :=
              mul_le_mul_of_nonneg_left harccos_le (div_nonneg hd_pos.le h2pi_pos.le)
        _ = d / 4 := by field_simp; ring

/-- Concrete `Fin d` specialization of the Jensen–`\arccos` trace bound. -/
theorem norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog_fin
    {d : ℕ} {U : Matrix.unitaryGroup (Fin d) ℂ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hXu : X ∈ LieAlgebra.Unitary.u (Fin d))
    (hXlog : Matrix.IsPrincipalLog (U : Matrix (Fin d) (Fin d) ℂ) X)
    (hre : ∀ z ∈ spectrum ℂ (U : Matrix (Fin d) (Fin d) ℂ), 0 ≤ z.re) :
    ‖X.trace / ((2 * Real.pi : ℂ) * Complex.I)‖ ≤
      (d : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ ^ 2 / (2 * d)) ∧
    (d : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ ^ 2 / (2 * d)) ≤ (d : ℝ) / 4 := by
  simpa only [Fintype.card_fin] using
    norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog hXu hXlog hre

/-- Strict `\arccos` trace bound for `NormedSpace.log U` on nonempty `N` when `r ∈ (0, 1]` and
`‖U - 1‖_F < r`. -/
theorem norm_trace_log_div_two_pi_I_lt_arccos
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.unitaryGroup N ℂ} (hUr : ‖(U : Matrix N N ℂ) - 1‖ < r) :
    ‖(NormedSpace.log (U : Matrix N N ℂ)).trace / ((2 * Real.pi : ℂ) * Complex.I)‖ ≤
      (Fintype.card N : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N)) ∧
    (Fintype.card N : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N)) <
      (Fintype.card N : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - r ^ 2 / (2 * Fintype.card N)) := by
  have hU1 : ‖(U : Matrix N N ℂ) - 1‖ < 1 := hUr.trans_le hr.2
  have hre : ∀ μ ∈ spectrum ℂ (U : Matrix N N ℂ), 0 ≤ μ.re := fun μ hμ ↦
    by linarith [Matrix.spectrum_re_pos_of_frobenius_norm_sub_one_lt_one hU1 μ hμ]
  refine ⟨(norm_trace_div_two_pi_I_le_arccos_of_isPrincipalLog
    (Matrix.log_mem_u_of_frobenius_norm_sub_one_lt_one hU1)
    (Matrix.isPrincipalLog_log_of_frobenius_norm_sub_one_lt_one hU1) hre).1, ?_⟩
  have hd_ge : (1 : ℝ) ≤ Fintype.card N := by exact_mod_cast Fintype.card_pos
  have hd_pos : 0 < (Fintype.card N : ℝ) := by linarith
  have hsq_lt : ‖(U : Matrix N N ℂ) - 1‖ ^ 2 < r ^ 2 :=
    pow_lt_pow_left₀ hUr (norm_nonneg _) (by norm_num)
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hx_ge : (-1 : ℝ) ≤ 1 - r ^ 2 / (2 * Fintype.card N) := by
    have hdiv : r ^ 2 / (2 * (Fintype.card N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hy_le : 1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N) ≤ 1 := by
    have hnonneg : 0 ≤ ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * (Fintype.card N : ℝ)) := by positivity
    linarith
  have hxy : 1 - r ^ 2 / (2 * (Fintype.card N : ℝ)) <
      1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * (Fintype.card N : ℝ)) := by
    gcongr
  exact mul_lt_mul_of_pos_left (Real.arccos_lt_arccos hx_ge hxy hy_le) (by positivity)

/-- Concrete `Fin d` specialization (`[NeZero d]`) of the strict `\arccos` trace bound. -/
theorem norm_trace_log_div_two_pi_I_lt_arccos_fin
    {d : ℕ} [NeZero d] {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.unitaryGroup (Fin d) ℂ} (hUr : ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ < r) :
    ‖(NormedSpace.log (U : Matrix (Fin d) (Fin d) ℂ)).trace / ((2 * Real.pi : ℂ) * Complex.I)‖ ≤
      (d : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ ^ 2 / (2 * d)) ∧
    (d : ℝ) / (2 * Real.pi) *
        Real.arccos (1 - ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ ^ 2 / (2 * d)) <
      (d : ℝ) / (2 * Real.pi) * Real.arccos (1 - r ^ 2 / (2 * d)) := by
  simpa only [Fintype.card_fin] using norm_trace_log_div_two_pi_I_lt_arccos hr hUr

end JensenArccosBounds

/-! ### 2. Dimension Threshold and Special Unitary Criterion -/

section SpecialUnitaryCriterion

/-- For `r ∈ (0, 1]` and `d ≥ Nat.ceil (40 / r ^ 2)`, `2√d sin(π/d) < r`. -/
theorem two_mul_sqrt_mul_sin_pi_div_lt_of_ceil_le
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {d : ℕ} (hd : Nat.ceil (40 / r ^ 2) ≤ d) :
    2 * Real.sqrt d * Real.sin (Real.pi / d) < r := by
  have hr_pos : 0 < r := hr.1
  have hdiv_le_d : 40 / r ^ 2 ≤ (d : ℝ) := Nat.ceil_le.mp hd
  have hd_ge40 : (40 : ℝ) ≤ d := by exact_mod_cast forty_le_of_ceil_le hr hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsin : Real.sin (Real.pi / d) < Real.pi / d := Real.sin_lt (div_pos Real.pi_pos hd_pos)
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsq_lt : (2 * Real.sqrt d * Real.sin (Real.pi / d)) ^ 2 < r ^ 2 := by
    have h1 : 2 * Real.sqrt d * Real.sin (Real.pi / d) < 2 * Real.sqrt d * (Real.pi / d) :=
      mul_lt_mul_of_pos_left hsin (by positivity)
    have hnonneg : 0 ≤ 2 * Real.sqrt d * Real.sin (Real.pi / d) := by
      refine mul_nonneg (by positivity) ?_
      exact Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hd_pos.le)
        (div_le_self Real.pi_pos.le (by linarith))
    have h2 : (2 * Real.sqrt d * Real.sin (Real.pi / d)) ^ 2 <
        (2 * Real.sqrt d * (Real.pi / d)) ^ 2 := pow_lt_pow_left₀ h1 hnonneg (by norm_num)
    have h3 : (2 * Real.sqrt d * (Real.pi / d)) ^ 2 = 4 * Real.pi ^ 2 / d := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, div_pow]
      field_simp
      norm_num
    have h4 : 4 * Real.pi ^ 2 / d < 40 / d := div_lt_div_of_pos_right (by linarith) hd_pos
    have h5 : 40 / (d : ℝ) ≤ r ^ 2 := by
      rw [div_le_iff₀ hd_pos]
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)] at hdiv_le_d
      linarith
    linarith
  nlinarith [hr_pos]

/-- For `r ∈ (0, 1]` and `d ≥ Nat.ceil (40 / r ^ 2)`, the outer `\arccos` bound exceeds `1`. -/
theorem one_lt_div_two_pi_mul_arccos_of_ceil_le
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {d : ℕ} (hd : Nat.ceil (40 / r ^ 2) ≤ d) :
    1 < (d : ℝ) / (2 * Real.pi) * Real.arccos (1 - r ^ 2 / (2 * d)) := by
  have hr_pos : 0 < r := hr.1
  have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hdiv_le_d : 40 / r ^ 2 ≤ (d : ℝ) := Nat.ceil_le.mp hd
  have hd_ge40 : (40 : ℝ) ≤ d := by exact_mod_cast forty_le_of_ceil_le hr hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsq_lt : (2 * Real.pi / d) ^ 2 < r ^ 2 / d := by
    have h1 : (2 * Real.pi / d) ^ 2 = 4 * Real.pi ^ 2 / d ^ 2 := by ring
    have h2 : 4 * Real.pi ^ 2 / (d : ℝ) ^ 2 < 40 / (d : ℝ) ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hd_pos)
    have h3 : (40 : ℝ) / (d : ℝ) ^ 2 ≤ r ^ 2 / (d : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)] at hdiv_le_d
      nlinarith
    linarith
  have hcos_gt : 1 - r ^ 2 / (2 * d) < Real.cos (2 * Real.pi / d) := by
    have hcos_lb := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / d)
    have hdiv2 : (2 * Real.pi / d) ^ 2 / 2 < r ^ 2 / (2 * d) := by
      have h : (2 * Real.pi / (d : ℝ)) ^ 2 / 2 < (r ^ 2 / (d : ℝ)) / 2 :=
        div_lt_div_of_pos_right hsq_lt zero_lt_two
      simpa [div_div, mul_comm] using h
    linarith
  have hge_neg_one : (-1 : ℝ) ≤ 1 - r ^ 2 / (2 * d) := by
    have hle : r ^ 2 / (2 * (d : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have harc_lt : Real.arccos (Real.cos (2 * Real.pi / d)) < Real.arccos (1 - r ^ 2 / (2 * d)) :=
    Real.arccos_lt_arccos hge_neg_one hcos_gt (Real.cos_le_one _)
  have h2pid_le : 2 * Real.pi / d ≤ Real.pi := by
    rw [div_le_iff₀ hd_pos]
    nlinarith [Real.pi_pos]
  rw [Real.arccos_cos (by positivity) h2pid_le] at harc_lt
  have hmul := mul_lt_mul_of_pos_left harc_lt (show (0 : ℝ) < d / (2 * Real.pi) by positivity)
  have hid : (d : ℝ) / (2 * Real.pi) * (2 * Real.pi / d) = 1 := by
    field_simp [Real.pi_ne_zero]
  rwa [hid] at hmul

/-- Strict unit trace bound for `NormedSpace.log U` under `‖U - 1‖_F < r`,
`Nat.ceil (40 / r ^ 2) ≤ Fintype.card N`, and `‖U - 1‖_F < 2√|N| sin(π/|N|)`. -/
theorem norm_trace_log_div_two_pi_I_lt_one
    {N : Type*} [Fintype N] [DecidableEq N] {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.unitaryGroup N ℂ} (hUr : ‖(U : Matrix N N ℂ) - 1‖ < r)
    (hd : Nat.ceil (40 / r ^ 2) ≤ Fintype.card N)
    (hUsin : ‖(U : Matrix N N ℂ) - 1‖ <
      2 * Real.sqrt (Fintype.card N) * Real.sin (Real.pi / Fintype.card N)) :
    ‖(NormedSpace.log (U : Matrix N N ℂ)).trace / ((2 * Real.pi : ℂ) * Complex.I)‖ < 1 := by
  have h40_le : 40 ≤ Fintype.card N := forty_le_of_ceil_le hr hd
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  have hd_pos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
  have hle_arc := (norm_trace_log_div_two_pi_I_lt_arccos hr hUr).1
  have hsin_sq : ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N) <
      1 - Real.cos (2 * Real.pi / Fintype.card N) := by
    have hsq : ‖(U : Matrix N N ℂ) - 1‖ ^ 2 <
        (2 * Real.sqrt (Fintype.card N) * Real.sin (Real.pi / Fintype.card N)) ^ 2 :=
      pow_lt_pow_left₀ hUsin (norm_nonneg _) (by norm_num)
    have hdiv : ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N) <
        (2 * Real.sqrt (Fintype.card N) * Real.sin (Real.pi / Fintype.card N)) ^ 2 /
          (2 * Fintype.card N) :=
      div_lt_div_of_pos_right hsq (by positivity)
    have hid1 : (2 * Real.sqrt (Fintype.card N) * Real.sin (Real.pi / Fintype.card N)) ^ 2 /
        (2 * (Fintype.card N : ℝ)) = 2 * Real.sin (Real.pi / Fintype.card N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
      field_simp
    have hid2 : 1 - Real.cos (2 * Real.pi / (Fintype.card N : ℝ)) =
        2 * Real.sin (Real.pi / Fintype.card N) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (Real.pi / Fintype.card N)
      rw [show 2 * (Real.pi / (Fintype.card N : ℝ)) = 2 * Real.pi / Fintype.card N by ring] at h
      linarith
    linarith
  have hcos_lt : Real.cos (2 * Real.pi / Fintype.card N) <
      1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N) := by linarith
  have hy_le : 1 - ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * Fintype.card N) ≤ 1 := by
    have hnonneg : 0 ≤ ‖(U : Matrix N N ℂ) - 1‖ ^ 2 / (2 * (Fintype.card N : ℝ)) := by positivity
    linarith
  have harc_lt := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt hy_le
  have h2pid_le : 2 * Real.pi / Fintype.card N ≤ Real.pi := by
    rw [div_le_iff₀ hd_pos]
    have hd2 : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast (by omega : 2 ≤ Fintype.card N)
    nlinarith [Real.pi_pos]
  rw [Real.arccos_cos (by positivity) h2pid_le] at harc_lt
  have hmul := mul_lt_mul_of_pos_left harc_lt
    (show (0 : ℝ) < (Fintype.card N : ℝ) / (2 * Real.pi) by positivity)
  have hid : (Fintype.card N : ℝ) / (2 * Real.pi) * (2 * Real.pi / Fintype.card N) = 1 := by
    field_simp [Real.pi_ne_zero]
  rw [hid] at hmul
  exact hle_arc.trans_lt hmul

/-- Concrete `Fin d` specialization of `norm_trace_log_div_two_pi_I_lt_one`. -/
theorem norm_trace_log_div_two_pi_I_lt_one_fin
    {d : ℕ} {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.unitaryGroup (Fin d) ℂ} (hUr : ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ < r)
    (hd : Nat.ceil (40 / r ^ 2) ≤ d)
    (hUsin : ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ < 2 * Real.sqrt d * Real.sin (Real.pi / d)) :
    ‖(NormedSpace.log (U : Matrix (Fin d) (Fin d) ℂ)).trace /
      ((2 * Real.pi : ℂ) * Complex.I)‖ < 1 := by
  refine norm_trace_log_div_two_pi_I_lt_one hr hUr ?_ ?_ <;> simpa only [Fintype.card_fin]

/-- Special unitary logarithm criterion: for `U : Matrix.specialUnitaryGroup N ℂ`, `r ∈ (0, 1]`,
`‖U - 1‖_F < r`, `Nat.ceil (40 / r ^ 2) ≤ Fintype.card N`, and
`‖U - 1‖_F < 2√|N| sin(π/|N|)`, we have `NormedSpace.log U ∈ LieAlgebra.Unitary.su N`. -/
theorem log_mem_su_of_frobenius_norm_lt
    {N : Type*} [Fintype N] [DecidableEq N] {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.specialUnitaryGroup N ℂ} (hUr : ‖(U : Matrix N N ℂ) - 1‖ < r)
    (hd : Nat.ceil (40 / r ^ 2) ≤ Fintype.card N)
    (hUsin : ‖(U : Matrix N N ℂ) - 1‖ <
      2 * Real.sqrt (Fintype.card N) * Real.sin (Real.pi / Fintype.card N)) :
    NormedSpace.log (U : Matrix N N ℂ) ∈ LieAlgebra.Unitary.su N := by
  let U₀ : Matrix.unitaryGroup N ℂ :=
    ⟨(U : Matrix N N ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup U.2⟩
  have hU1 : ‖(U₀ : Matrix N N ℂ) - 1‖ < 1 := hUr.trans_le hr.2
  have hu : NormedSpace.log (U : Matrix N N ℂ) ∈ LieAlgebra.Unitary.u N :=
    Matrix.log_mem_u_of_frobenius_norm_sub_one_lt_one (U := U₀) hU1
  have hdet : (U : Matrix N N ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hexp_tr : Complex.exp (NormedSpace.log (U : Matrix N N ℂ)).trace = 1 := by
    rw [← frobenius_det_eq_exp_trace_log hU1, hdet]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_tr
  have hdiv : (NormedSpace.log (U : Matrix N N ℂ)).trace / ((2 * Real.pi : ℂ) * Complex.I) =
      (k : ℂ) := by
    rw [hk]
    have hne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [hne]
  have hk_lt : |(k : ℝ)| < 1 := by
    have hnorm := norm_trace_log_div_two_pi_I_lt_one hr (U := U₀) hUr hd hUsin
    rw [hdiv] at hnorm
    simpa [Complex.norm_intCast, Real.norm_eq_abs] using hnorm
  have hk_zero : k = 0 := by
    have h_int : |k| < 1 := by exact_mod_cast hk_lt
    rw [abs_lt] at h_int
    omega
  have htr : (NormedSpace.log (U : Matrix N N ℂ)).trace = 0 := by
    simp [hk, hk_zero]
  exact LieAlgebra.Unitary.mem_su_iff_mem_u_and_trace_eq_zero.mpr ⟨hu, htr⟩

/-- Concrete `Fin d` specialization of `log_mem_su_of_frobenius_norm_lt`. -/
theorem specialUnitary_log_mem_su_fin
    {d : ℕ} {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    {U : Matrix.specialUnitaryGroup (Fin d) ℂ} (hUr : ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ < r)
    (hd : Nat.ceil (40 / r ^ 2) ≤ d)
    (hUsin : ‖(U : Matrix (Fin d) (Fin d) ℂ) - 1‖ < 2 * Real.sqrt d * Real.sin (Real.pi / d)) :
    NormedSpace.log (U : Matrix (Fin d) (Fin d) ℂ) ∈ LieAlgebra.Unitary.su (Fin d) := by
  refine log_mem_su_of_frobenius_norm_lt hr hUr ?_ ?_ <;> simpa only [Fintype.card_fin]

end SpecialUnitaryCriterion

/-! ### 3. Tightness, Section 3 `centerBall` Refutation, and Positive `Fin 40` Witness -/

section TightnessAndWitnesses

open Matrix

/-- Threshold tightness: for `r ∈ (0, 1]` and `d ≥ Nat.ceil (40 / r ^ 2)`,
`U = exp(2πi / d) • 1` belongs to `SU(d)`, attains `‖U - 1‖_F = 2√d sin(π/d) < r`, and
satisfies `NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin d)`. -/
theorem specialUnitaryGroup_log_threshold_tightness
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) {d : ℕ} (hd : Nat.ceil (40 / r ^ 2) ≤ d) :
    let U : Matrix (Fin d) (Fin d) ℂ :=
      Complex.exp ((2 * Real.pi / d : ℝ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)
    U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ ∧
      ‖U - 1‖ = 2 * Real.sqrt d * Real.sin (Real.pi / d) ∧ ‖U - 1‖ < r ∧
      NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin d) := by
  intro U
  have hd_ge40 : 40 ≤ d := forty_le_of_ceil_le hr hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let θ : ℝ := 2 * Real.pi / d
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hU_eq : U = z • (1 : Matrix (Fin d) (Fin d) ℂ) := rfl
  have hz_mem : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff, Complex.star_def]
    have hconj : (starRingEnd ℂ) z * z = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    exact ⟨hconj, by rwa [mul_comm]⟩
  have hU_unit : U ∈ unitaryGroup (Fin d) ℂ := by
    rw [hU_eq, smul_one_eq_diagonal, diagonal_mem_unitary]
    exact Pi.const_mem_unitary_iff.mpr hz_mem
  have hU_det : U.det = 1 := by
    rw [hU_eq, det_smul, det_one, mul_one, Fintype.card_fin]
    change (Complex.exp ((θ : ℂ) * Complex.I)) ^ d = 1
    rw [← Complex.exp_nat_mul]
    have harg : (d : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      simp only [θ]
      push_cast
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hd_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hU_su : U ∈ specialUnitaryGroup (Fin d) ℂ :=
    mem_specialUnitaryGroup_iff.mpr ⟨hU_unit, hU_det⟩
  have hnorm_eq : ‖U - 1‖ = 2 * Real.sqrt d * Real.sin (Real.pi / d) := by
    have hsub : U - 1 = (z - 1) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hU_eq, sub_smul, one_smul]
    rw [hsub, frobenius_norm_smul_one, Fintype.card_fin]
    have hnorm_z : ‖z - 1‖ = 2 * Real.sin (Real.pi / d) := by
      have hz' : z = Complex.exp (Complex.I * (θ : ℂ)) := by simp [z, mul_comm]
      rw [hz', Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
      have hsin_pos : 0 < Real.sin (Real.pi / d) :=
        Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hd_pos)
          (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < d)))
      have hhalf : θ / 2 = Real.pi / d := by simp [θ]; ring
      rw [hhalf, abs_of_pos (mul_pos zero_lt_two hsin_pos)]
    rw [hnorm_z]
    ring
  have hnorm_lt : ‖U - 1‖ < r := by
    rw [hnorm_eq]
    exact two_mul_sqrt_mul_sin_pi_div_lt_of_ceil_le hr hd
  have hnot_su : NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin d) := by
    intro hmem
    have hθ_abs : |θ| < Real.pi / 3 := by
      have hθ_pos : 0 < θ := by dsimp [θ]; positivity
      rw [abs_of_pos hθ_pos]
      have hd6 : (6 : ℝ) < d := by exact_mod_cast (by omega : 6 < d)
      rw [show θ = 2 * Real.pi / d from rfl, div_lt_div_iff₀ hd_pos zero_lt_three]
      nlinarith [Real.pi_pos]
    have htr_eq := frobenius_trace_log_exp_ofReal_mul_I_smul_one (N := Fin d) hθ_abs
    have htr_zero : (NormedSpace.log U).trace = 0 :=
      LieAlgebra.Unitary.trace_eq_zero_of_mem_su hmem
    rw [Fintype.card_fin] at htr_eq
    change (NormedSpace.log U).trace = (d : ℂ) * ((θ : ℂ) * Complex.I) at htr_eq
    rw [htr_zero] at htr_eq
    have h2pi : (d : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      simp only [θ]
      push_cast
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hd_ne]
    rw [h2pi] at htr_eq
    have hne : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact hne htr_eq.symm
  exact ⟨hU_su, hnorm_eq, hnorm_lt, hnot_su⟩

private lemma inv_sqrt_two_mem_Ioc : (1 / Real.sqrt 2 : ℝ) ∈ Set.Ioc 0 1 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hs.le⟩

private lemma ceil_forty_div_inv_sqrt_two_sq :
    Nat.ceil (40 / (1 / Real.sqrt 2 : ℝ) ^ 2) = 80 := by
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [hsq, show (40 : ℝ) / (1 / 2) = (80 : ℕ) by norm_num, Nat.ceil_natCast]

/-- Explicit counterexample in every dimension `d ≥ 80`: `U = exp(2πi / d) • 1` lies in `SU(d)`
and `Matrix.UnitaryGroup.centerBall SU(d)` (`‖U - 1‖_F < 1 / √2`), yet
`NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin d)`. -/
theorem exists_mem_centerBall_specialUnitary_log_notMem_su {d : ℕ} (hd : 80 ≤ d) :
    let K : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup).range
    let U : Matrix (Fin d) (Fin d) ℂ :=
      Complex.exp ((2 * Real.pi / d : ℝ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)
    ∃ (hU : U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ)
      (hUK : (⟨U, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩ :
        Matrix.unitaryGroup (Fin d) ℂ) ∈ K),
      ‖U - 1‖ < 1 / Real.sqrt 2 ∧
      (⟨⟨U, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩, hUK⟩ : K) ∈
        Matrix.UnitaryGroup.centerBall K ∧
      NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin d) := by
  intro K U
  have hceil : Nat.ceil (40 / (1 / Real.sqrt 2 : ℝ) ^ 2) ≤ d := by
    rw [ceil_forty_div_inv_sqrt_two_sq]; exact hd
  obtain ⟨hU, _, hlt, hnot⟩ :=
    specialUnitaryGroup_log_threshold_tightness inv_sqrt_two_mem_Ioc hceil
  have hUK : (⟨U, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩ :
      Matrix.unitaryGroup (Fin d) ℂ) ∈ K := ⟨⟨U, hU⟩, rfl⟩
  refine ⟨hU, hUK, hlt, ?_, hnot⟩
  exact Matrix.UnitaryGroup.mem_centerBall_iff.mpr ⟨1, Subgroup.one_mem _, hlt⟩

/-- Refutation of the universal `centerBall` logarithm claim for `SU(d)` in every `d ≥ 80`. -/
theorem not_forall_mem_centerBall_specialUnitary_log_mem_su {d : ℕ} (hd : 80 ≤ d) :
    let K : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) :=
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup).range
    ¬ ∀ g : K, g ∈ Matrix.UnitaryGroup.centerBall K →
      NormedSpace.log ((g : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) ∈
        LieAlgebra.Unitary.su (Fin d) := by
  intro K hforall
  obtain ⟨hU, hUK, _, hg_ball, hnot⟩ := exists_mem_centerBall_specialUnitary_log_notMem_su hd
  exact hnot (hforall ⟨⟨_, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩, hUK⟩ hg_ball)

/-- Explicit `Fin 80` refutation (`80 = Nat.ceil (40 / (1 / √2) ^ 2)`) exhibiting `U ∈ SU(80)`
inside the `1 / √2` identity neighborhood (hence in `centerBall SU(80)`) with
`NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin 80)`. -/
theorem centerBall_log_notMem_su_fin_80 :
    let K : Subgroup (Matrix.unitaryGroup (Fin 80) ℂ) :=
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup).range
    let U : Matrix (Fin 80) (Fin 80) ℂ :=
      Complex.exp ((2 * Real.pi / 80 : ℝ) * Complex.I) • (1 : Matrix (Fin 80) (Fin 80) ℂ)
    Nat.ceil (40 / (1 / Real.sqrt 2 : ℝ) ^ 2) = 80 ∧
      ∃ (hU : U ∈ Matrix.specialUnitaryGroup (Fin 80) ℂ)
        (hUK : (⟨U, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩ :
          Matrix.unitaryGroup (Fin 80) ℂ) ∈ K),
        ‖U - 1‖ < 1 / Real.sqrt 2 ∧
        (⟨⟨U, Matrix.specialUnitaryGroup_le_unitaryGroup hU⟩, hUK⟩ : K) ∈
          Matrix.UnitaryGroup.centerBall K ∧
        NormedSpace.log U ∉ LieAlgebra.Unitary.su (Fin 80) :=
  ⟨ceil_forty_div_inv_sqrt_two_sq,
    exists_mem_centerBall_specialUnitary_log_notMem_su (d := 80) le_rfl⟩

private def planarRot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then (Real.cos θ : ℂ)
    else if i = 0 ∧ j = 1 then (-(Real.sin θ : ℝ) : ℂ)
    else if i = 1 ∧ j = 0 then (Real.sin θ : ℂ)
    else (Real.cos θ : ℂ)

private lemma planarRot2_mem_unitaryGroup (θ : ℝ) : planarRot2 θ ∈ unitaryGroup (Fin 2) ℂ := by
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarRot2, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose,
      conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

private lemma planarRot2_det (θ : ℝ) : (planarRot2 θ).det = 1 := by
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  rw [det_fin_two]
  simp [planarRot2, -Complex.ofReal_cos, -Complex.ofReal_sin]
  linear_combination hsc

private lemma planarRot2_sub_one_sum_normSq (θ : ℝ) :
    ∑ x : Fin 2, ∑ y : Fin 2, Complex.normSq ((planarRot2 θ - 1) x y) =
      2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 := by
  rw [norm_sq_exp_ofReal_mul_I_sub_one]
  simp_rw [Fin.sum_univ_two]
  have h00 : (planarRot2 θ - 1) 0 0 = (Real.cos θ : ℂ) - 1 := by
    rw [Matrix.sub_apply, one_apply_eq]; simp [planarRot2, -Complex.ofReal_cos]
  have h01 : (planarRot2 θ - 1) 0 1 = -(Real.sin θ : ℂ) := by
    rw [Matrix.sub_apply, one_apply_ne (by decide)]; simp [planarRot2, -Complex.ofReal_sin]
  have h10 : (planarRot2 θ - 1) 1 0 = (Real.sin θ : ℂ) := by
    rw [Matrix.sub_apply, one_apply_ne (by decide)]; simp [planarRot2, -Complex.ofReal_sin]
  have h11 : (planarRot2 θ - 1) 1 1 = (Real.cos θ : ℂ) - 1 := by
    rw [Matrix.sub_apply, one_apply_eq]; simp [planarRot2, -Complex.ofReal_cos]
  rw [h00, h01, h10, h11]
  have hre_sub : Complex.normSq ((Real.cos θ : ℂ) - 1) = (Real.cos θ - 1) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have him_pos : Complex.normSq (Real.sin θ : ℂ) = Real.sin θ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have him_neg : Complex.normSq (-(Real.sin θ : ℂ)) = Real.sin θ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hre_sub, him_pos, him_neg]
  have hsc_r : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linarith

/-- Non-diagonal positive witness on `Fin 40`: at `r = 1`, `d = 40 = Nat.ceil (40 / 1 ^ 2)`,
the planar rotation of angle `1 / 10` on `(0, 1)` belongs to `SU(40)`, is distinct from `1`,
satisfies `‖U - 1‖_F < 1` and `‖U - 1‖_F < 2√40 sin(π/40)`, and has
`NormedSpace.log U ∈ LieAlgebra.Unitary.su (Fin 40)`. -/
theorem specialUnitaryGroup_log_witness_fin_40 :
    let θ : ℝ := 1 / 10
    let U : Matrix (Fin 40) (Fin 40) ℂ := Matrix.of fun i j : Fin 40 ↦
      if i = 0 ∧ j = 0 then (Real.cos θ : ℂ)
      else if i = 0 ∧ j = 1 then (-(Real.sin θ : ℝ) : ℂ)
      else if i = 1 ∧ j = 0 then (Real.sin θ : ℂ)
      else if i = 1 ∧ j = 1 then (Real.cos θ : ℂ)
      else if i = j then 1 else 0
    U ∈ Matrix.specialUnitaryGroup (Fin 40) ℂ ∧ U ≠ 1 ∧ ‖U - 1‖ < 1 ∧
      Nat.ceil (40 / (1 : ℝ) ^ 2) ≤ Fintype.card (Fin 40) ∧
      ‖U - 1‖ < 2 * Real.sqrt (Fintype.card (Fin 40)) *
        Real.sin (Real.pi / Fintype.card (Fin 40)) ∧
      NormedSpace.log U ∈ LieAlgebra.Unitary.su (Fin 40) := by
  intro θ U
  let R : Matrix (Fin 2) (Fin 2) ℂ := planarRot2 θ
  let e : Fin 2 ⊕ Fin 38 ≃ Fin 40 := finSumFinEquiv.trans (finCongr (by norm_num))
  have he0 : e (Sum.inl 0) = 0 := rfl
  have he1 : e (Sum.inl 1) = 1 := rfl
  have he_inr : ∀ k : Fin 38, e (Sum.inr k) ≠ 0 ∧ e (Sum.inr k) ≠ 1 := fun k ↦ by
    have h2 : 2 ≤ (e (Sum.inr k) : ℕ) := by dsimp [e, finSumFinEquiv]; omega
    constructor <;> intro h <;> have hval := congrArg Fin.val h <;> simp at hval <;> omega
  have hU_block : U = reindex e e (fromBlocks R 0 0 (1 : Matrix (Fin 38) (Fin 38) ℂ)) := by
    ext i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with i2 | i38 <;> rcases y with j2 | j38
    · fin_cases i2 <;> fin_cases j2 <;> simp [U, R, planarRot2, he0, he1]
    · fin_cases i2 <;>
        simp [U, he0, he1, (he_inr j38).1, (he_inr j38).2,
          (he_inr j38).1.symm, (he_inr j38).2.symm]
    · fin_cases j2 <;> simp [U, he0, he1, (he_inr i38).1, (he_inr i38).2]
    · by_cases h : i38 = j38
      · subst h; simp [U, (he_inr i38).1, (he_inr i38).2]
      · simp [U, (he_inr i38).1, (he_inr i38).2, e.injective.eq_iff, h]
  have hU_unit : U ∈ unitaryGroup (Fin 40) ℂ := by
    rw [hU_block, reindex_apply, submatrix_equiv_mem_unitary, mem_unitaryGroup_iff',
      star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_multiply]
    have hR' : Rᴴ * R = 1 := by
      simpa only [star_eq_conjTranspose] using
        mem_unitaryGroup_iff'.mp (planarRot2_mem_unitaryGroup θ)
    simp [hR', fromBlocks_one]
  have hU_det : U.det = 1 := by
    rw [hU_block, det_reindex_self, det_fromBlocks_zero₂₁, planarRot2_det θ, det_one, mul_one]
  have hU_su : U ∈ specialUnitaryGroup (Fin 40) ℂ :=
    mem_specialUnitaryGroup_iff.mpr ⟨hU_unit, hU_det⟩
  have hU_ne : U ≠ 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have hU01 : U 0 1 = -(Real.sin θ : ℂ) := by simp [U]
    rw [hU01, one_apply_ne (by decide)] at h01
    have hθ_lt_pi : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_gt_three]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by norm_num [θ]) hθ_lt_pi
    exact (Complex.ofReal_ne_zero.mpr hsin_pos.ne') (by simpa using neg_eq_zero.mp h01)
  have hnorm_sq : ‖U - 1‖ ^ 2 ≤ 2 / 100 := by
    have hsub_block : U - 1 =
        reindex e e (fromBlocks (R - 1) 0 0 (0 : Matrix (Fin 38) (Fin 38) ℂ)) := by
      rw [hU_block]
      ext i j
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rcases x with i2 | i38 <;> rcases y with j2 | j38 <;>
        simp [reindex_apply, e.injective.eq_iff, Matrix.one_apply]
    rw [hsub_block, frobenius_norm_sq_eq_sum_normSq]
    rw [← Equiv.sum_comp e fun i ↦ ∑ j : Fin 40, Complex.normSq
      (reindex e e (fromBlocks (R - 1) 0 0 (0 : Matrix (Fin 38) (Fin 38) ℂ)) i j)]
    have hinner : ∀ x : Fin 2 ⊕ Fin 38,
        (∑ j : Fin 40, Complex.normSq
          (reindex e e (fromBlocks (R - 1) 0 0 (0 : Matrix (Fin 38) (Fin 38) ℂ)) (e x) j)) =
        ∑ y : Fin 2 ⊕ Fin 38, Complex.normSq
          ((fromBlocks (R - 1) 0 0 (0 : Matrix (Fin 38) (Fin 38) ℂ)) x y) := fun x ↦ by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [reindex_apply]
    simp only [hinner, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Complex.normSq_zero,
      Finset.sum_const_zero, add_zero]
    rw [planarRot2_sub_one_sum_normSq θ]
    have hbd := Complex.norm_exp_ofReal_mul_I_sub_one_le θ
    have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
      have h : |θ| = θ := abs_of_pos (by norm_num [θ])
      rw [h] at hbd
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hθ_sq : θ ^ 2 = 1 / 100 := by norm_num [θ]
    calc
      2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 2 * θ ^ 2 := by gcongr
      _ = 2 / 100 := by rw [hθ_sq]; norm_num
  have hnorm_lt_one : ‖U - 1‖ < 1 := by nlinarith [norm_nonneg (U - 1)]
  have hceil_le : Nat.ceil (40 / (1 : ℝ) ^ 2) ≤ Fintype.card (Fin 40) := by
    rw [Fintype.card_fin]
    norm_num
  have hnorm_lt_sin : ‖U - 1‖ < 2 * Real.sqrt (Fintype.card (Fin 40)) *
      Real.sin (Real.pi / Fintype.card (Fin 40)) := by
    rw [Fintype.card_fin]
    have hjordan : (1 / 20 : ℝ) ≤ Real.sin (Real.pi / 40) := by
      have h := Real.mul_le_sin (x := Real.pi / 40) (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by norm_num))
      have hid : 2 / Real.pi * (Real.pi / 40) = 1 / 20 := by
        field_simp [Real.pi_ne_zero]
        norm_num
      linarith
    have hlow : (2 * Real.sqrt 40 * (1 / 20)) ^ 2 = 40 / 100 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hcmp : ‖U - 1‖ ^ 2 < (2 * Real.sqrt 40 * Real.sin (Real.pi / 40)) ^ 2 := by
      have hle_sq : (2 * Real.sqrt 40 * (1 / 20)) ^ 2 ≤
          (2 * Real.sqrt 40 * Real.sin (Real.pi / 40)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_left hjordan (by positivity)
      linarith
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / (40 : ℕ)) := by
      simpa using show (0 : ℝ) ≤ Real.sin (Real.pi / 40) by linarith
    have hcmp' : ‖U - 1‖ ^ 2 <
        (2 * Real.sqrt (40 : ℕ) * Real.sin (Real.pi / (40 : ℕ))) ^ 2 := by
      simpa using hcmp
    exact (sq_lt_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hsin_nonneg)).mp hcmp'
  have hr1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hlog_su : NormedSpace.log U ∈ LieAlgebra.Unitary.su (Fin 40) :=
    log_mem_su_of_frobenius_norm_lt hr1 (U := ⟨U, hU_su⟩) hnorm_lt_one hceil_le hnorm_lt_sin
  exact ⟨hU_su, hU_ne, hnorm_lt_one, hceil_le, hnorm_lt_sin, hlog_su⟩

end TightnessAndWitnesses

end Papers.arxiv_2110_04210

end
