module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.VCycleConvergence

import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Lemma 2.2 (`\label{lem:V}`): Smoother-Energy Projector Bound for Damped Richardson

Formalization of Lemma 2.2 (`\label{lem:V}`, `\label{eqn:vcycle_norm_f}`, `\label{eq:boundPi}`)
and the end-to-end `Fin 2` V-cycle non-vacuity witness from Section 2.2 (lines 248–289) of Bolten,
Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `posDef_mul_inv_one_sub_richardson_pow`: positive definiteness of the smoother energy matrix
  $A (I - (I - \omega A)^{2\nu})^{-1}$ for $0 < \omega < 2 / C$, $\|A\|_2 \le C$, and $\nu \ge 1$.
* `mul_inv_one_sub_richardson_sq_eq`: algebraic identity
  $A (I - (I - \omega A)^2)^{-1} = (2\omega I - \omega^2 A)^{-1}$ from lines 270–271.
* `hermitianOpNorm_galerkinProjector_richardson_sq_le`: Lemma 2.2 (`\label{lem:V}`,
  `\label{eq:boundPi}`) for $\nu = 1$:
  $\|\pi_A\|_{A(I - (I - \omega A)^2)^{-1}}^2 \le \frac{2}{2 - \omega C} \|\pi_A\|_2^2$.
* `hermitianOpNorm_galerkinProjector_richardson_nu_sq_le`: Lemma 2.2 (`\label{lem:V}`) for general
  $\nu \ge 1$:
  $\|\pi_A\|_{A(I - (I - \omega A)^{2\nu})^{-1}}^2 \le \frac{2\nu}{2 - \omega C} \|\pi_A\|_2^2$.
* `vCycleTwoLevelGrid`, `exists_vCycle_nonvacuity_fin_two`: end-to-end `Fin 2` non-vacuity check
  instantiating both Lemma 2.2 and Napov–Notay Corollary 3.1.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 2.2 (lines 248–289):
* `\label{lem:V}`, `\label{eqn:vcycle_norm_f}`, `\label{eq:boundPi}`:
  `posDef_mul_inv_one_sub_richardson_pow`, `mul_inv_one_sub_richardson_sq_eq`,
  `hermitianOpNorm_galerkinProjector_richardson_sq_le`,
  `hermitianOpNorm_galerkinProjector_richardson_nu_sq_le`, `exists_vCycle_nonvacuity_fin_two`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Lemma 2.2 (`\label{lem:V}`, `\label{eqn:vcycle_norm_f}`, `\label{eq:boundPi}`) -/

section LemmaTwoTwo
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

private lemma richardson_eig_pos {A : Matrix I I 𝕜} (hA : A.PosDef) {C ω : ℝ}
    (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) (i : I) :
    0 < hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ C ∧
      0 < C ∧ ω * C < 2 ∧ 0 < 2 - ω * C := by
  have hC_pos : 0 < C := lt_of_le_of_ne ((norm_nonneg A).trans hAC)
    (fun h0 ↦ by rw [← h0, div_zero] at hωC; linarith)
  have ht_pos : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  have ht_le : hA.isHermitian.eigenvalues i ≤ C := (le_abs_self _).trans <|
    ((Real.norm_eq_abs _ ▸ norm_le_pi_norm hA.isHermitian.eigenvalues i).trans_eq
      hA.isHermitian.l2_opNorm_eq_norm_eigenvalues.symm).trans hAC
  have hωC_lt : ω * C < 2 := (lt_div_iff₀ hC_pos).mp hωC
  exact ⟨ht_pos, ht_le, hC_pos, hωC_lt, sub_pos.mpr hωC_lt⟩

private lemma posDef_richardson_denom {A : Matrix I I 𝕜} (hA : A.PosDef) {C ω : ℝ}
    (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) :
    (((2 * ω : ℝ) : 𝕜) • (1 : Matrix I I 𝕜) - ((ω ^ 2 : ℝ) : 𝕜) • A).PosDef := by
  have hD_eq : (((2 * ω : ℝ) : 𝕜) • (1 : Matrix I I 𝕜) - ((ω ^ 2 : ℝ) : 𝕜) • A) =
      (2 * ω : ℝ) • (1 - (ω / 2 : ℝ) • A) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (2 * ω),
      RCLike.real_smul_eq_coe_smul (K := 𝕜) (ω / 2), smul_sub, smul_smul]
    congr 1; congr 1
    norm_cast; ring
  rw [hD_eq]
  refine PosDef.smul ?_ (by positivity)
  rw [hA.isHermitian.posDef_one_sub_smul_iff]
  intro j; rcases richardson_eig_pos hA hAC hω0 hωC j with ⟨_, htC, _, hωC_lt, _⟩
  nlinarith [mul_le_mul_of_nonneg_left htC hω0.le]

/-- For positive-definite `A`, `‖A‖ ≤ C`, and `0 < ω < 2 / C`, `V = 1 - (ω : 𝕜) • A` has
`A`-self-adjointness and `hermitianOpNorm A (V ^ ν) < 1` for `1 ≤ ν`, so
`A * (1 - (1 - (ω : 𝕜) • A) ^ (2 * ν))⁻¹` is positive definite. -/
theorem posDef_mul_inv_one_sub_richardson_pow {A : Matrix I I 𝕜} (hA : A.PosDef) {C ω : ℝ}
    (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) {ν : ℕ} (hν : 1 ≤ ν) :
    (A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν))⁻¹).PosDef := by
  set V : Matrix I I 𝕜 := 1 - ((ω : ℝ) : 𝕜) • A
  have hSA : A * V = Vᴴ * A := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, hA.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hV_herm : V.IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, hA.isHermitian.eq]
  have hV_lt : hermitianOpNorm A (V ^ ν) < 1 := by
    by_cases hI : Nonempty I
    · have hS_det := (CFC.sqrt A).isUnit_iff_isUnit_det.mp hA.isStrictlyPositive.isUnit_cfcSqrt
      have hcomm : CFC.sqrt A * (V ^ ν) * (CFC.sqrt A)⁻¹ = V ^ ν := by
        have hV_pow : CFC.sqrt A * V * (CFC.sqrt A)⁻¹ = V := by
          rw [show V = 1 - ((ω : ℝ) : 𝕜) • A from rfl, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, mul_nonsing_inv _ hS_det, Matrix.mul_smul, Matrix.smul_mul]
          congr 1; congr 1
          calc CFC.sqrt A * A * (CFC.sqrt A)⁻¹
              = CFC.sqrt A * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
                rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
            _ = A := by
                simp only [Matrix.mul_assoc, mul_nonsing_inv _ hS_det, Matrix.mul_one]
                exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
        rw [← sqrt_conj_pow hA, hV_pow]
      rw [hermitianOpNorm_def, hcomm]
      have hV_norm : ‖V‖ < 1 := by
        have : Nonempty I := hI
        rw [hV_herm.l2_opNorm_eq_norm_eigenvalues]
        let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖hV_herm.eigenvalues i‖)
        have hM0 : 0 ≤ M := (norm_nonneg (hV_herm.eigenvalues hI.some)).trans
          (Finset.le_sup' (fun i ↦ ‖hV_herm.eigenvalues i‖) (Finset.mem_univ hI.some))
        have hleM : ‖hV_herm.eigenvalues‖ ≤ M :=
          (pi_norm_le_iff_of_nonneg hM0).mpr fun i ↦
            Finset.le_sup' (fun j ↦ ‖hV_herm.eigenvalues j‖) (Finset.mem_univ i)
        have hM_lt : M < 1 := by
          rw [Finset.sup'_lt_iff]
          intro i _
          have hV_spec : V = Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
              (diagonal (RCLike.ofReal ∘ fun j ↦ 1 - ω * hA.isHermitian.eigenvalues j)) := by
            have h1 := hA.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal ((ω : ℝ) : 𝕜)
            dsimp only [V]
            rw [h1]
            congr 1; ext j k; by_cases hj : j = k <;> simp [hj, Function.comp_def]
          have hmem : ((hV_herm.eigenvalues i : ℝ) : 𝕜) ∈ spectrum 𝕜 V :=
            spectrum.algebraMap_mem 𝕜 (hV_herm.eigenvalues_mem_spectrum_real i)
          have hspec_eq : spectrum 𝕜 V = spectrum 𝕜
              ((Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary).toAlgEquiv
                (diagonal (RCLike.ofReal ∘ fun j ↦ 1 - ω * hA.isHermitian.eigenvalues j))) := by
            change spectrum 𝕜 V = spectrum 𝕜 (Unitary.conjStarAlgAut 𝕜 _
              hA.isHermitian.eigenvectorUnitary _)
            rw [hV_spec]
          rw [hspec_eq, AlgEquiv.spectrum_eq, spectrum_diagonal] at hmem
          rcases Set.mem_range.mp hmem with ⟨j, hj⟩
          rw [Function.comp_apply] at hj
          have hjr : hV_herm.eigenvalues i = 1 - ω * hA.isHermitian.eigenvalues j := by
            exact_mod_cast hj.symm
          rcases richardson_eig_pos hA hAC hω0 hωC j with ⟨ht0, htC, _, hωC_lt, _⟩
          rw [hjr, Real.norm_eq_abs, abs_lt]
          refine ⟨?_, ?_⟩
          · nlinarith [mul_le_mul_of_nonneg_left htC hω0.le]
          · nlinarith [mul_pos hω0 ht0]
        exact hleM.trans_lt hM_lt
      have hpow_le : ‖V ^ ν‖ ≤ ‖V‖ ^ ν := by
        have hpow_all : ∀ m : ℕ, 1 ≤ m → ‖V ^ m‖ ≤ ‖V‖ ^ m := fun m hm ↦ by
          induction m with
          | zero => omega
          | succ k ih =>
              rcases eq_or_lt_of_le (Nat.zero_le k) with hk | hk
              · simp [← hk]
              · calc ‖V ^ (k + 1)‖ = ‖V ^ k * V‖ := by rw [pow_succ]
                  _ ≤ ‖V ^ k‖ * ‖V‖ := l2_opNorm_mul _ _
                  _ ≤ ‖V‖ ^ k * ‖V‖ := mul_le_mul_of_nonneg_right (ih hk) (norm_nonneg V)
                  _ = ‖V‖ ^ (k + 1) := by rw [pow_succ]
        exact hpow_all ν hν
      exact hpow_le.trans_lt (pow_lt_one₀ (norm_nonneg V) hV_norm (by omega))
    · have : IsEmpty I := not_nonempty_iff.mp hI
      rw [hermitianOpNorm_def, Subsingleton.elim (CFC.sqrt A * V ^ ν * (CFC.sqrt A)⁻¹) 0,
        norm_zero]
      exact zero_lt_one
  exact posDef_smootherEnergyMatrix hA hSA hV_lt

/-- Exact algebraic identity from lines 270–271 of `file.tex`:
`A * (1 - (1 - (ω : 𝕜) • A) ^ 2)⁻¹ = ((2 * ω : ℝ) • 1 - ((ω ^ 2 : ℝ) : 𝕜) • A)⁻¹`. -/
theorem mul_inv_one_sub_richardson_sq_eq {A : Matrix I I 𝕜} (hA : A.PosDef) {C ω : ℝ}
    (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) :
    A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ 2)⁻¹ =
      (((2 * ω : ℝ) : 𝕜) • (1 : Matrix I I 𝕜) - ((ω ^ 2 : ℝ) : 𝕜) • A)⁻¹ := by
  have hA_det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  set D : Matrix I I 𝕜 := ((2 * ω : ℝ) : 𝕜) • (1 : Matrix I I 𝕜) - ((ω ^ 2 : ℝ) : 𝕜) • A
  have hfac : 1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ 2 = D * A := by
    have h1 : (1 - ((ω : ℝ) : 𝕜) • A) ^ 2 =
        1 - ((ω : ℝ) : 𝕜) • A - ((ω : ℝ) : 𝕜) • A + (((ω ^ 2 : ℝ) : 𝕜) • A) * A := by
      rw [sq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.ofReal_pow, sq, ← Matrix.smul_mul]
      abel
    have h2 : D * A = ((ω : ℝ) : 𝕜) • A + ((ω : ℝ) : 𝕜) • A - (((ω ^ 2 : ℝ) : 𝕜) • A) * A := by
      dsimp only [D]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, show (2 : ℝ) * ω = ω + ω by ring,
        RCLike.ofReal_add, add_smul]
    rw [h1, h2]; abel
  have hD_pd : D.PosDef := posDef_richardson_denom hA hAC hω0 hωC
  have hD_det := D.isUnit_iff_isUnit_det.mp hD_pd.isUnit
  have hinv : (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ 2)⁻¹ = A⁻¹ * D⁻¹ := by
    rw [hfac]; refine Matrix.inv_eq_right_inv ?_
    calc (D * A) * (A⁻¹ * D⁻¹) = D * (A * A⁻¹) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv A hA_det, Matrix.mul_one, mul_nonsing_inv D hD_det]
  rw [hinv, ← Matrix.mul_assoc, mul_nonsing_inv A hA_det, Matrix.one_mul]

/-- **Lemma 2.2 (`\label{lem:V}`, general $\nu \ge 1$)**:
for any `1 ≤ ν`, `(A * (1 - (1 - (ω : 𝕜) • A) ^ (2 * ν))⁻¹).PosDef` and
`‖π_A‖²_{A(I - (I - ω A)^{2ν})⁻¹} ≤ ((2 * ν : ℝ) / (2 - ω * C)) * ‖π_A‖₂²`. -/
theorem hermitianOpNorm_galerkinProjector_richardson_nu_sq_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    {C ω : ℝ} (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) {ν : ℕ} (hν : 1 ≤ ν)
    (P : Matrix I J 𝕜) :
    hermitianOpNorm (A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν))⁻¹)
        (galerkinProjector A P) ^ 2 ≤
      ((2 * ν : ℝ) / (2 - ω * C)) * ‖galerkinProjector A P‖ ^ 2 := by
  have hB_pd := posDef_mul_inv_one_sub_richardson_pow hA hAC hω0 hωC hν
  set D : Matrix I I 𝕜 := ((1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν)) * A⁻¹)
  have hA_det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hC_pos : 0 < C := lt_of_le_of_ne ((norm_nonneg A).trans hAC)
    (fun h0 ↦ by rw [← h0, div_zero] at hωC; linarith)
  have hden_pos : 0 < ω * (2 - ω * C) := mul_pos hω0 (sub_pos.mpr ((lt_div_iff₀ hC_pos).mp hωC))
  let f : I → ℝ := fun j ↦
    (1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν)) / hA.isHermitian.eigenvalues j
  have hf_bounds : ∀ j, ω * (2 - ω * C) ≤ f j ∧ f j ≤ 2 * ν * ω := fun j ↦ by
    rcases richardson_eig_pos hA hAC hω0 hωC j with ⟨ht0, htC, _, hωC_lt, _⟩
    set r : ℝ := 1 - ω * hA.isHermitian.eigenvalues j
    have hr_abs : |r| < 1 := abs_lt.mpr
      ⟨by nlinarith [mul_le_mul_of_nonneg_left htC hω0.le], by nlinarith [mul_pos hω0 ht0]⟩
    have hr2_le : r ^ 2 ≤ 1 := by
      have : |r| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr_abs.le 2
      rw [sq_abs] at this; linarith
    have h1_r_pow : 1 - r ^ 2 ≤ 1 - r ^ (2 * ν) := by
      have : r ^ (2 * ν) ≤ r ^ 2 := by
        rw [pow_mul r 2 ν]
        simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg r) hr2_le hν
      linarith
    have hupper : 1 - r ^ (2 * ν) ≤ (2 * ν : ℝ) * (ω * hA.isHermitian.eigenvalues j) := by
      have hgeom : ∀ m : ℕ, 1 - r ^ m ≤ (m : ℝ) * |1 - r| := fun m ↦ by
        induction m with
        | zero => simp
        | succ k ih =>
            have : 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * (1 - r) := by ring
            have hrk : |r ^ k| ≤ 1 := by
              rw [abs_pow]
              simpa using pow_le_pow_left₀ (abs_nonneg r) hr_abs.le k
            have hstep : r ^ k * (1 - r) ≤ |1 - r| :=
              (le_abs_self _).trans
                (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hrk)
            push_cast; linarith
      have h1r : |1 - r| = ω * hA.isHermitian.eigenvalues j := by
        rw [show 1 - r = ω * hA.isHermitian.eigenvalues j by simp only [r]; ring,
          abs_of_pos (mul_pos hω0 ht0)]
      simpa only [h1r, Nat.cast_mul, Nat.cast_ofNat] using hgeom (2 * ν)
    dsimp only [f]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ ht0]
      have h1 : ω * (2 - ω * C) * hA.isHermitian.eigenvalues j ≤ 1 - r ^ 2 := by
        rw [show 1 - r ^ 2 = (2 * ω - ω ^ 2 * hA.isHermitian.eigenvalues j) *
          hA.isHermitian.eigenvalues j by simp only [r]; ring]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [mul_le_mul_of_nonneg_left htC (sq_nonneg ω)]) ht0.le
      exact h1.trans h1_r_pow
    · rw [div_le_iff₀ ht0]; linarith
  have h1V : 1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν) =
      Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦
          ((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν) : ℝ) : 𝕜)) := by
    have h1 := hA.isHermitian.one_sub_smul_eq_conjStarAlgAut_diagonal ((ω : ℝ) : 𝕜)
    rw [h1, ← map_pow, ← map_one (Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary),
      ← map_sub]
    congr 1; ext j k; by_cases hj : j = k <;> simp [hj, diagonal_pow]
  have hD_diag : D = Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ f)) := by
    have hAinv_diag : A⁻¹ = Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (((hA.isHermitian.eigenvalues j)⁻¹ : ℝ) : 𝕜)) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show A * Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
          (diagonal fun j ↦ (((hA.isHermitian.eigenvalues j)⁻¹ : ℝ) : 𝕜)) =
          Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) *
          Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
            (diagonal fun j ↦ (((hA.isHermitian.eigenvalues j)⁻¹ : ℝ) : 𝕜)) by
        congr 1; exact hA.isHermitian.spectral_theorem]
      rw [← map_mul]
      have hprod : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *
          diagonal (fun j ↦ (((hA.isHermitian.eigenvalues j)⁻¹ : ℝ) : 𝕜)) = 1 := by
        ext j k; by_cases hj : j = k
        · subst hj
          rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, Function.comp_apply,
            ← RCLike.ofReal_mul, mul_inv_cancel₀ (hA.eigenvalues_pos j).ne', RCLike.ofReal_one]
        · simp [hj]
      rw [hprod, map_one]
    dsimp only [D, f]; rw [h1V, hAinv_diag, ← map_mul]; congr 1
    ext j k; by_cases hj : j = k
    · subst hj; simp [Function.comp_def, div_eq_mul_inv]
    · simp [hj]
  have hV_unit : IsUnit (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν)) := by
    let Winv : Matrix I I 𝕜 := Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
      (diagonal fun j ↦ (((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν))⁻¹ : ℝ) : 𝕜))
    have hmul : (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν)) * Winv = 1 := by
      rw [h1V, ← map_mul]
      have hprod : (diagonal fun j ↦
            ((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν) : ℝ) : 𝕜)) *
          (diagonal fun j ↦
            (((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν))⁻¹ : ℝ) : 𝕜)) = 1 := by
        ext j k; by_cases hj : j = k
        · subst hj
          have hf_pos : 0 < f j := lt_of_lt_of_le hden_pos (hf_bounds j).1
          have hnum_pos : 0 < 1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν) :=
            (div_pos_iff_of_pos_right (hA.eigenvalues_pos j)).mp hf_pos
          rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ hnum_pos.ne', RCLike.ofReal_one]
        · simp [hj]
      rw [hprod, map_one]
    exact ⟨⟨1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν), Winv, hmul, by
      rw [h1V, ← map_mul]
      have hprod' : (diagonal fun j ↦
            (((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν))⁻¹ : ℝ) : 𝕜)) *
          (diagonal fun j ↦
            ((1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν) : ℝ) : 𝕜)) = 1 := by
        ext j k; by_cases hj : j = k
        · subst hj
          have hf_pos : 0 < f j := lt_of_lt_of_le hden_pos (hf_bounds j).1
          have hnum_pos : 0 < 1 - (1 - ω * hA.isHermitian.eigenvalues j) ^ (2 * ν) :=
            (div_pos_iff_of_pos_right (hA.eigenvalues_pos j)).mp hf_pos
          rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, ← RCLike.ofReal_mul,
            inv_mul_cancel₀ hnum_pos.ne', RCLike.ofReal_one]
        · simp [hj]
      rw [hprod', map_one]⟩, rfl⟩
  have hV_det := (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν)).isUnit_iff_isUnit_det.mp hV_unit
  have hB_eq : A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν))⁻¹ = D⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc D * (A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν))⁻¹)
        = (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν)) * (A⁻¹ * A) *
            (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ (2 * ν))⁻¹ := by
            dsimp only [D]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [nonsing_inv_mul A hA_det, Matrix.mul_one, mul_nonsing_inv _ hV_det]
  have hD_pd : D.PosDef := by
    rw [hD_diag]
    let U := hA.isHermitian.eigenvectorUnitary
    have hdiag_pd : (diagonal (RCLike.ofReal (K := 𝕜) ∘ f)).PosDef := by
      refine PosDef.diagonal fun j ↦ ?_
      simp only [Function.comp_def, RCLike.ofReal_pos]
      exact lt_of_lt_of_le hden_pos (hf_bounds j).1
    have hconj : Unitary.conjStarAlgAut 𝕜 _ U (diagonal (RCLike.ofReal (K := 𝕜) ∘ f)) =
        (U.valᴴ)ᴴ * diagonal (RCLike.ofReal (K := 𝕜) ∘ f) * U.valᴴ := by
      simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [hconj]
    have hU_inj : Function.Injective (U.valᴴ).mulVec := fun x y hxy ↦ by
      have h1 := congrArg U.val.mulVec hxy
      have hmul : U.val * U.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      simpa [mulVec_mulVec, hmul] using h1
    exact hdiag_pd.conjTranspose_mul_mul_same hU_inj
  have hSD_herm : (CFC.sqrt D⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D⁻¹)).isHermitian
  have hSD_det :=
    (CFC.sqrt D⁻¹).isUnit_iff_isUnit_det.mp hD_pd.inv.isStrictlyPositive.isUnit_cfcSqrt
  have hS_inv_sq : (CFC.sqrt D⁻¹)⁻¹ * (CFC.sqrt D⁻¹)⁻¹ = D := by
    set S := CFC.sqrt D⁻¹
    have hsq : S * S = D⁻¹ := CFC.sqrt_mul_sqrt_self D⁻¹ hD_pd.inv.posSemidef.nonneg
    have hinv_cancel : (S⁻¹ * S⁻¹) * D⁻¹ = 1 := by
      calc (S⁻¹ * S⁻¹) * D⁻¹ = S⁻¹ * (S⁻¹ * S) * S := by rw [← hsq]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [nonsing_inv_mul S hSD_det, Matrix.mul_one, nonsing_inv_mul S hSD_det]
    have hD_det := D.isUnit_iff_isUnit_det.mp hD_pd.isUnit
    calc S⁻¹ * S⁻¹
        = (S⁻¹ * S⁻¹) * (D⁻¹ * D) := by rw [nonsing_inv_mul D hD_det, Matrix.mul_one]
      _ = ((S⁻¹ * S⁻¹) * D⁻¹) * D := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hinv_cancel, Matrix.one_mul]
  have hnorm_inv : ‖CFC.sqrt D⁻¹‖ ^ 2 ≤ 1 / (ω * (2 - ω * C)) := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hSD_herm.eq,
      CFC.sqrt_mul_sqrt_self D⁻¹ hD_pd.inv.posSemidef.nonneg,
      hD_pd.inv.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hden_pos.le)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hD_pd.inv.posSemidef.eigenvalues_nonneg i)]
    have hmemC : ((hD_pd.inv.isHermitian.eigenvalues i : ℝ) : 𝕜) ∈ spectrum 𝕜 D⁻¹ :=
      spectrum.algebraMap_mem 𝕜 (hD_pd.inv.isHermitian.eigenvalues_mem_spectrum_real i)
    have hinv_diag : D⁻¹ = Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
        (diagonal fun j ↦ (((f j)⁻¹ : ℝ) : 𝕜)) := by
      refine Matrix.inv_eq_right_inv ?_; rw [hD_diag, ← map_mul]
      have hprod : diagonal (RCLike.ofReal ∘ f) * diagonal (fun j ↦ (((f j)⁻¹ : ℝ) : 𝕜)) = 1 := by
        ext j k; by_cases hj : j = k
        · subst hj; have hf_pos : 0 < f j := lt_of_lt_of_le hden_pos (hf_bounds j).1
          rw [diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq, Function.comp_apply,
            ← RCLike.ofReal_mul, mul_inv_cancel₀ hf_pos.ne', RCLike.ofReal_one]
        · simp [hj]
      rw [hprod, map_one]
    have hspec_eq : spectrum 𝕜 D⁻¹ = spectrum 𝕜
        ((Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary).toAlgEquiv
          (diagonal fun j ↦ (((f j)⁻¹ : ℝ) : 𝕜))) := by
      change spectrum 𝕜 D⁻¹ = spectrum 𝕜 (Unitary.conjStarAlgAut 𝕜 _
        hA.isHermitian.eigenvectorUnitary _)
      rw [hinv_diag]
    rw [hspec_eq, AlgEquiv.spectrum_eq, spectrum_diagonal] at hmemC
    rcases (Set.mem_range.mp (by simpa using hmemC)) with ⟨j, hj⟩
    have hjr : hD_pd.inv.isHermitian.eigenvalues i = (f j)⁻¹ := by exact_mod_cast hj.symm
    rw [hjr, one_div]; exact inv_anti₀ hden_pos (hf_bounds j).1
  have hnorm_D : ‖(CFC.sqrt D⁻¹)⁻¹‖ ^ 2 ≤ 2 * ν * ω := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]
    have hSH_inv_herm : ((CFC.sqrt D⁻¹)⁻¹).IsHermitian := by
      rw [IsHermitian, conjTranspose_nonsing_inv, hSD_herm.eq]
    rw [hSH_inv_herm.eq, hS_inv_sq, hD_pd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hD_pd.posSemidef.eigenvalues_nonneg i)]
    have hmemC : ((hD_pd.isHermitian.eigenvalues i : ℝ) : 𝕜) ∈ spectrum 𝕜 D :=
      spectrum.algebraMap_mem 𝕜 (hD_pd.isHermitian.eigenvalues_mem_spectrum_real i)
    have hspec_eq : spectrum 𝕜 D = spectrum 𝕜
        ((Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary).toAlgEquiv
          (diagonal (RCLike.ofReal ∘ f))) := by
      change spectrum 𝕜 D = spectrum 𝕜 (Unitary.conjStarAlgAut 𝕜 _
        hA.isHermitian.eigenvectorUnitary _)
      rw [hD_diag]
    rw [hspec_eq, AlgEquiv.spectrum_eq, spectrum_diagonal] at hmemC
    rcases (Set.mem_range.mp (by simpa using hmemC)) with ⟨j, hj⟩
    have hjr : hD_pd.isHermitian.eigenvalues i = f j := by exact_mod_cast hj.symm
    rw [hjr]; exact (hf_bounds j).2
  rw [hermitianOpNorm_def, hB_eq]
  calc ‖CFC.sqrt D⁻¹ * galerkinProjector A P * (CFC.sqrt D⁻¹)⁻¹‖ ^ 2
      ≤ (‖CFC.sqrt D⁻¹‖ * ‖galerkinProjector A P‖ * ‖(CFC.sqrt D⁻¹)⁻¹‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
          (norm_nonneg _))
    _ = (‖CFC.sqrt D⁻¹‖ ^ 2 * ‖(CFC.sqrt D⁻¹)⁻¹‖ ^ 2) * ‖galerkinProjector A P‖ ^ 2 := by ring
    _ ≤ ((1 / (ω * (2 - ω * C))) * (2 * ν * ω)) * ‖galerkinProjector A P‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hnorm_inv hnorm_D (sq_nonneg _) (by positivity))
          (sq_nonneg _)
    _ = ((2 * ν : ℝ) / (2 - ω * C)) * ‖galerkinProjector A P‖ ^ 2 := by
        congr 1; field_simp [hω0.ne']

/-- **Lemma 2.2 (`\label{lem:V}`, `\label{eq:boundPi}`, $\nu = 1$)**:
under `\eqref{eqn:vcycle_norm_f}` (`‖A‖ ≤ C`) and `0 < ω < 2 / C`,
`‖π_A‖²_{A(I - (I - ω A)^2)⁻¹} ≤ (2 / (2 - ω C)) * ‖π_A‖₂²`. -/
theorem hermitianOpNorm_galerkinProjector_richardson_sq_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    {C ω : ℝ} (hAC : ‖A‖ ≤ C) (hω0 : 0 < ω) (hωC : ω < 2 / C) (P : Matrix I J 𝕜) :
    hermitianOpNorm (A * (1 - (1 - ((ω : ℝ) : 𝕜) • A) ^ 2)⁻¹) (galerkinProjector A P) ^ 2 ≤
      (2 / (2 - ω * C)) * ‖galerkinProjector A P‖ ^ 2 := by
  simpa using hermitianOpNorm_galerkinProjector_richardson_nu_sq_le hA hAC hω0 hωC le_rfl P

end LemmaTwoTwo

/-! ### 2. End-to-End `Fin 2` Non-Vacuity Check -/

section NonVacuity

/-- Two-level grid index hierarchy `Fin 2 → Fin 1` for the V-cycle non-vacuity witness. -/
abbrev vCycleTwoLevelGrid : ℕ → Type
  | 0 => Fin 2
  | _ + 1 => Fin 1

/-- `Fintype` instance at each level of `vCycleTwoLevelGrid`. -/
abbrev instFintypeVCycleTwoLevelGrid : ∀ ℓ, Fintype (vCycleTwoLevelGrid ℓ)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | _ + 1 => inferInstanceAs (Fintype (Fin 1))
attribute [local instance] instFintypeVCycleTwoLevelGrid

/-- `DecidableEq` instance at each level of `vCycleTwoLevelGrid`. -/
abbrev instDecidableEqVCycleTwoLevelGrid : ∀ ℓ, DecidableEq (vCycleTwoLevelGrid ℓ)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | _ + 1 => inferInstanceAs (DecidableEq (Fin 1))
attribute [local instance] instDecidableEqVCycleTwoLevelGrid

/-- Prolongation hierarchy `Fin 2 → Fin 1` for the two-level V-cycle non-vacuity witness. -/
abbrev vCycleTwoLevelProlong :
    ∀ ℓ, Matrix (vCycleTwoLevelGrid ℓ) (vCycleTwoLevelGrid (ℓ + 1)) ℂ
  | 0 => of fun i _ ↦ if i = 0 then 1 else 0
  | _ + 1 => 1

/-- End-to-end `Fin 2` non-vacuity check instantiating both Lemma 2.2 (`\label{lem:V}`) and
Napov–Notay Corollary 3.1 (`\label{eq:bound_notay_pi}`): with `A 0 = diagonal ![1, 2]`,
`P 0 = [1; 0]`, `V 0 = 1 - (1 / 2) • A 0`, we verify the Lemma 2.2 `π_A` bound and obtain
`hermitianOpNorm (A 0) (mgmIterMatrix 1 A V 1 P 0) ≤ 3 / 4` and spectral radius `≤ 3 / 4`. -/
theorem exists_vCycle_nonvacuity_fin_two :
    let P := vCycleTwoLevelProlong
    let A := vCycleCoarseMatrix (n := vCycleTwoLevelGrid) (diagonal ![(1 : ℂ), 2]) P
    let V : ∀ ℓ, Matrix (vCycleTwoLevelGrid ℓ) (vCycleTwoLevelGrid ℓ) ℂ :=
      fun ℓ ↦ 1 - ((1 / 2 : ℝ) : ℂ) • A ℓ
    hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ^ 2 ≤
      (2 / (2 - (1 / 2) * 2)) * ‖galerkinProjector (A 0) (P 0)‖ ^ 2 ∧
    hermitianOpNorm (A 0) (mgmIterMatrix 1 A V 1 P 0) ≤ 3 / 4 ∧
    (spectralRadius ℂ (mgmIterMatrix 1 A V 1 P 0)).toReal ≤ 3 / 4 := by
  dsimp only
  let P := vCycleTwoLevelProlong
  let A := vCycleCoarseMatrix (n := vCycleTwoLevelGrid) (diagonal ![(1 : ℂ), 2]) P
  let V : ∀ ℓ, Matrix (vCycleTwoLevelGrid ℓ) (vCycleTwoLevelGrid ℓ) ℂ :=
    fun ℓ ↦ 1 - ((1 / 2 : ℝ) : ℂ) • A ℓ
  have hA0 : A 0 = diagonal ![(1 : ℂ), 2] := rfl
  have hA0_pd : (A 0).PosDef := by
    rw [hA0]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have hA0_norm : ‖A 0‖ ≤ 2 := by
    rw [hA0, l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num
  have hlem22 := hermitianOpNorm_galerkinProjector_richardson_sq_le hA0_pd hA0_norm
    (ω := 1 / 2) (by norm_num) (by norm_num) (P 0)
  have hP0_inj : Function.Injective (P 0).mulVec := fun x y h ↦ by
    ext j; fin_cases j; simpa [P, vCycleTwoLevelProlong, mulVec, dotProduct] using congr_fun h 0
  have hP0_ne : P 0 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 0; simp [P] at this
  have hSA0 : A 0 * V 0 = (V 0)ᴴ * A 0 := by
    have hV0_def : V 0 = 1 - ((1 / 2 : ℝ) : ℂ) • A 0 := rfl
    rw [hV0_def, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hA0_pd.isHermitian.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hV0_diag : V 0 = diagonal ![(1 / 2 : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [V, hA0, diagonal_apply]
  have hV0_lt : hermitianOpNorm (A 0) (V 0 ^ 1) < 1 := by
    have hcomm : CFC.sqrt (A 0) * V 0 * (CFC.sqrt (A 0))⁻¹ = V 0 := by
      have hS0_det := (CFC.sqrt (A 0)).isUnit_iff_isUnit_det.mp
        hA0_pd.isStrictlyPositive.isUnit_cfcSqrt
      rw [show V 0 = 1 - ((1 / 2 : ℝ) : ℂ) • A 0 from rfl, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, mul_nonsing_inv _ hS0_det, Matrix.mul_smul, Matrix.smul_mul]
      congr 1; congr 1
      calc CFC.sqrt (A 0) * A 0 * (CFC.sqrt (A 0))⁻¹
          = CFC.sqrt (A 0) * (CFC.sqrt (A 0) * CFC.sqrt (A 0)) * (CFC.sqrt (A 0))⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self _ hA0_pd.posSemidef.nonneg]
        _ = A 0 := by
            simp only [Matrix.mul_assoc, mul_nonsing_inv _ hS0_det, Matrix.mul_one]
            exact CFC.sqrt_mul_sqrt_self _ hA0_pd.posSemidef.nonneg
    rw [pow_one, hermitianOpNorm_def, hcomm, hV0_diag, l2_opNorm_diagonal]
    have hle : ‖(fun i : Fin 2 ↦ (![(1 / 2 : ℂ), 0] i))‖ ≤ 1 / 2 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num
    linarith
  have hAc : amgCoarseMatrix (P 0)ᴴ (A 0) (P 0) = 1 := by
    rw [amgCoarseMatrix_def]; ext i j; fin_cases i; fin_cases j
    simp [P, vCycleTwoLevelProlong, hA0, Matrix.mul_apply]
  have hpi : galerkinProjector (A 0) (P 0) = diagonal ![(1 : ℂ), 0] := by
    rw [galerkinProjector_def, amgCoarseCorrection_def, hAc, inv_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, vCycleTwoLevelProlong, hA0, Matrix.mul_apply]
  have hPi0_eq :
      hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ^ 2 ≤ 2 := by
    have hpi_norm : ‖galerkinProjector (A 0) (P 0)‖ ≤ 1 := by
      rw [hpi, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    calc hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ^ 2
        ≤ (2 / (2 - (1 / 2) * 2)) * ‖galerkinProjector (A 0) (P 0)‖ ^ 2 := by
          simpa [V] using hlem22
      _ ≤ (2 / (2 - (1 / 2) * 2)) * 1 ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpi_norm 2)
            (by norm_num)
      _ = 2 := by norm_num
  have hTGM0 : hermitianOpNorm (A 0) (tgmIterMatrix (A 0) (V 0) 1 (V 0) 1 (P 0)) ≤ 1 / 2 := by
    have hT0 : tgmIterMatrix (A 0) (V 0) 1 (V 0) 1 (P 0) = 0 := by
      rw [tgmIterMatrix_one_one, ← one_sub_galerkinProjector, hpi, hV0_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hT0, hermitianOpNorm_zero_right]; norm_num
  have hNN_op := hermitianOpNorm_mgmIterMatrix_le (L := 1) zero_lt_one A V 1 P
    (fun _ _ ↦ rfl) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hA0_pd)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hP0_inj)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hP0_ne)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hSA0)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hV0_lt)
    (σ := fun _ ↦ 1 / 2) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hTGM0) (fun _ _ ↦ by norm_num)
    (τ := fun _ ↦ 2) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hPi0_eq)
    (fun _ _ ↦ by norm_num) (δ := 1 / 4) (by norm_num) (fun _ _ ↦ by norm_num)
  have hNN_sp := spectralRadius_mgmIterMatrix_le (L := 1) zero_lt_one A V 1 P
    (fun _ _ ↦ rfl) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hA0_pd)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hP0_inj)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hP0_ne)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hSA0)
    (fun ℓ hℓ ↦ by interval_cases ℓ; exact hV0_lt)
    (σ := fun _ ↦ 1 / 2) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hTGM0) (fun _ _ ↦ by norm_num)
    (τ := fun _ ↦ 2) (fun ℓ hℓ ↦ by interval_cases ℓ; exact hPi0_eq)
    (fun _ _ ↦ by norm_num) (δ := 1 / 4) (by norm_num) (fun _ _ ↦ by norm_num)
  refine ⟨hlem22, ?_, ?_⟩
  · have h := hNN_op.1; norm_num at h; exact h
  · have h := hNN_sp.1; norm_num at h; exact h

end NonVacuity

end Papers.arxiv_2101_06434
